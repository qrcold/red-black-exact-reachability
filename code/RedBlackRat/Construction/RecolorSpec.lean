import RedBlackRat.Construction.DeleteAuxSpec

namespace RedBlackRat.Construction

open RedBlackRat
open RedBlackRat.CLRS

/-- Four literal original E-subtrees and three literal original top nodes.
    The external parent is black when q is not the global root. -/
structure RecolorInput (height : Nat) (whole : Tree) (context : Context)
    (q a b : Rat) (al ar bl br : Tree) : Prop where
  globalRB : RBTree whole
  located : context.Locates whole
    (.node .black q
      (.node .red a al ar)
      (.node .red b bl br))
  alShape : IsE height al
  arShape : IsE height ar
  blShape : IsE height bl
  brShape : IsE height br
  blackParentOrRoot :
    context.cursor = [] ∨
      ∃ frame outer, context.cursor = frame :: outer ∧
        frame.color = .black

def recolorResult (context : Context) (q a b : Rat)
    (al ar bl br : Tree) : Tree :=
  context.plug
    (.node (if context.cursor.isEmpty then .black else .red) q
      (.node .black a al ar)
      (.node .black b bl br))

def recolorAfterInsert (context : Context) (q a b z : Rat)
    (al ar bl br aux : Tree) : Tree :=
  context.plug
    (.node (if context.cursor.isEmpty then .black else .red) q
      (.node .black a al ar)
      (.node .black b bl (.node .red z br aux)))

def recolorDeleteContext (context : Context) (q a b : Rat)
    (al ar bl : Tree) : Context :=
  { cursor := Frame.right .black b bl ::
      Frame.right (if context.cursor.isEmpty then .black else .red) q
        (.node .black a al ar) :: context.cursor
    interval := (context.interval.rightOf q).rightOf b }

/-- A genuine insertion run, followed by genuine complete CLRS deletions.
    The endpoint is literal equality on all seven original nodes/subtrees. -/
structure RecolorWitness (height : Nat) (whole : Tree)
    (context : Context) (q a b : Rat)
    (al ar bl br : Tree) where
  insertProgram : List Rat
  afterInsert : Tree
  insertRun : RBInsertRun insertProgram whole afterInsert
  auxRoot : Rat
  auxTree : Tree
  auxShape : IsU height auxTree
  afterInsertEq : afterInsert =
    recolorAfterInsert context q a b auxRoot al ar bl br auxTree
  genuineUncleRed :
    ∃ (before : Tree) (key : Rat)
      (trace : InsertTrace before key afterInsert)
      (occurrence : BoundaryOccurrence trace),
      occurrence.rule = .uncleRedRight
  insertCount : insertProgram.length = 2 ^ (height + 1) - 1
  deleteProgram : List Rat
  deleteContext : Context
  deleteContextEq :
    deleteContext = recolorDeleteContext context q a b al ar bl
  deleteWithin : Cursor.AtOrBelow context.cursor deleteContext.cursor
  deleteRun : LocalDeleteRun deleteContext deleteProgram afterInsert
    (recolorResult context q a b al ar bl br)
  sameAuxKeys : insertProgram.Perm deleteProgram
  deleteCount : deleteProgram.length = 2 ^ (height + 1) - 1
  insertFresh : ∀ key ∈ insertProgram, key ∉ whole.keys
  finalRB : RBTree (recolorResult context q a b al ar bl br)
  noTemporaryKeys :
    ∀ key ∈ insertProgram,
      key ∉ (recolorResult context q a b al ar bl br).keys

def RecolorStatement : Prop :=
  ∀ (height : Nat) (whole : Tree) (context : Context)
    (q a b : Rat) (al ar bl br : Tree),
    RecolorInput height whole context q a b al ar bl br →
    Nonempty (RecolorWitness height whole context q a b al ar bl br)

def recolorInnerContext (context : Context) (q a b : Rat)
    (al ar bl : Tree) : Context :=
  { cursor := Frame.right .red b bl ::
      Frame.right .black q (.node .red a al ar) :: context.cursor
    interval := (context.interval.rightOf q).rightOf b }

theorem RecolorInput.innerLocated
    {height : Nat} {whole : Tree} {context : Context}
    {q a b : Rat} {al ar bl br : Tree}
    (input : RecolorInput height whole context q a b al ar bl br) :
    (recolorInnerContext context q a b al ar bl).Locates whole br := by
  have localBST := input.located.localBST input.globalRB.1.1
  have firstFits := input.located.2.rightChild localBST
  have secondFits := firstFits.rightChild localBST.2.1
  constructor
  · rw [input.located.1]
    simp [recolorInnerContext, Context.plug, Cursor.plug,
      Frame.right, Frame.plug]
  · simpa [recolorInnerContext] using secondFits

def recolorProtectedCore (tree : Tree) : ProtectedCore :=
  { keys := tree.keys, edges := [] }

structure RecolorAStage (height : Nat) (whole : Tree)
    (context : Context) (q a b : Rat)
    (al ar bl br : Tree) where
  supply : RightAuxSupply
    (recolorInnerContext context q a b al ar bl).interval whole br
    (2 ^ height - 1)
  witness : AWitness height whole br
    (recolorInnerContext context q a b al ar bl)
    (recolorProtectedCore br) supply

theorem RecolorInput.exists_a_stage
    {height : Nat} {whole : Tree} {context : Context}
    {q a b : Rat} {al ar bl br : Tree}
    (input : RecolorInput height whole context q a b al ar bl br) :
    Nonempty (RecolorAStage height whole context q a b al ar bl br) := by
  let inner := recolorInnerContext context q a b al ar bl
  have located : inner.Locates whole br := input.innerLocated
  have localBST : BST br := located.localBST input.globalRB.1.1
  have localRB : RBLocal br := input.brShape.toRBLocal localBST
  rcases rightAuxSupply_exists whole br inner (2 ^ height - 1)
      input.globalRB located localRB located.intervalValid with ⟨supply⟩
  have aInput : AInput height whole br inner
      (recolorProtectedCore br) :=
    { globalRB := input.globalRB
      located := located
      localBST := localBST
      intervalValid := located.intervalValid
      protectedKeysPresent := by
        intro key member
        exact member
      shape := input.brShape
      protectedCoversInput := List.Perm.refl _ }
  rcases aStatement_correct height whole br inner
      (recolorProtectedCore br) supply aInput with ⟨witness⟩
  exact ⟨⟨supply, witness⟩⟩

structure RecolorBStage (height : Nat) (whole : Tree)
    (context : Context) (q a b : Rat)
    (al ar bl br : Tree) (aStage : RecolorAStage height whole
      context q a b al ar bl br) where
  supply : RightAuxSupply
    (recolorInnerContext context q a b al ar bl).interval
    aStage.witness.finalWhole aStage.witness.finalSubtree
    (2 ^ height)
  witness : BWitness height aStage.witness.finalWhole
    aStage.witness.finalSubtree
    (recolorInnerContext context q a b al ar bl) br
    (recolorProtectedCore br) aStage.supply.keys supply

theorem RecolorAStage.exists_b_stage
    {height : Nat} {whole : Tree} {context : Context}
    {q a b : Rat} {al ar bl br : Tree}
    (input : RecolorInput height whole context q a b al ar bl br)
    (aStage : RecolorAStage height whole context q a b al ar bl br) :
    Nonempty (RecolorBStage height whole context q a b al ar bl br
      aStage) := by
  let inner := recolorInnerContext context q a b al ar bl
  let aw := aStage.witness
  rcases rightAuxSupply_exists aw.finalWhole aw.finalSubtree inner
      (2 ^ height) aw.finalRB aw.finalLocated
      (aw.finalShape.toRBLocal aw.finalBST)
      aw.finalLocated.intervalValid with ⟨supply⟩
  have disjoint : KeysDisjoint br.keys aStage.supply.keys := by
    intro key coreMember auxMember
    exact aStage.supply.fresh key auxMember
      (input.innerLocated.key_mem_whole coreMember)
  have classified : KeysSubset aw.finalSubtree.keys
      (br.keys ++ aStage.supply.keys) := by
    intro key member
    rcases List.mem_append.mp
        (aw.exactLocalKeys.mem_iff.mp member) with
      original | inserted
    · exact List.mem_append_left _ original
    · exact List.mem_append_right _
        (aw.usesSupply.mem_iff.mp inserted)
  have bInput : BInput height aw.finalWhole aw.finalSubtree inner br
      (recolorProtectedCore br) aStage.supply.keys :=
    { globalRB := aw.finalRB
      located := aw.finalLocated
      localBST := aw.finalBST
      intervalValid := aw.finalLocated.intervalValid
      protectedKeysPresent := aw.protectedKeysPreserved.2
      shape := aw.finalShape
      coreShape := input.brShape
      inputIdentityLayout := aw.finalIdentityLayout
      protectedCoversCore := List.Perm.refl _
      protectedAuxDisjoint := disjoint
      inputClassified := classified }
  rcases bStatement_correct height aw.finalWhole aw.finalSubtree
      inner br (recolorProtectedCore br) aStage.supply.keys
      supply bInput with ⟨witness⟩
  exact ⟨⟨supply, witness⟩⟩

theorem RecolorBStage.force_uncleRedRight
    {height : Nat} {whole : Tree} {context : Context}
    {q a b : Rat} {al ar bl br : Tree}
    {aStage : RecolorAStage height whole context q a b al ar bl br}
    (bStage : RecolorBStage height whole context q a b al ar bl br
      aStage) :
    ∃ (z : Rat) (aux : Tree),
      bStage.witness.boundarySubtree = .node .red z br aux ∧
      IsU height aux ∧
      bStage.witness.boundaryOccurrence.rule = .uncleRedRight ∧
      bStage.witness.boundaryOccurrence.next =
        ⟨bStage.witness.lastKey,
          .node .red q (.node .black a al ar)
            (.node .black b bl (.node .red z br aux)),
          context.cursor, .fixup⟩ := by
  let bw := bStage.witness
  rcases bw.boundaryShape with
    ⟨z, aux, localEq, _, auxShape, _, _⟩
  have stateEq : bw.boundaryState =
      ⟨bw.lastKey, bw.boundarySubtree,
        (recolorInnerContext context q a b al ar bl).cursor,
        .fixup⟩ := by
    rcases bw.atBoundary with ⟨keyEq, focusEq, cursorEq, phaseEq⟩
    cases h : bw.boundaryState with
    | mk key focus cursor phase =>
        simp only [h] at keyEq focusEq cursorEq phaseEq
        subst key
        subst focus
        subst cursor
        subst phase
        rfl
  have boundaryEq :
      bw.boundaryOccurrence.boundary =
        ⟨bw.lastKey, bw.boundarySubtree,
          Frame.right .red b bl ::
          Frame.right .black q (.node .red a al ar) ::
          context.cursor, .fixup⟩ := by
    simpa [recolorInnerContext] using
      bw.boundaryState_eq.trans stateEq
  have focusRed : bw.boundarySubtree.rootColor = .red := by
    rw [localEq]
    rfl
  have transition := bw.boundaryOccurrence.transition
  rw [boundaryEq] at transition
  rcases BoundaryTransition.force_uncleRedRight transition
      focusRed (by rfl) with ⟨ruleEq, nextEq⟩
  refine ⟨z, aux, localEq, auxShape, ruleEq, ?_⟩
  simpa [localEq, Tree.recolor, Frame.right, Frame.plug]
    using nextEq

/-- Once the real red-uncle step has recolored q, the remaining standard
    fixup is forced: black-parent exit, or root finalization. -/
theorem RecolorInput.finish_after_uncle
    {height : Nat} {whole : Tree} {context : Context}
    {q a b key z : Rat} {al ar bl br aux : Tree}
    (input : RecolorInput height whole context q a b al ar bl br)
    (completion : InsertCompletion
      ⟨key,
        .node .red q (.node .black a al ar)
          (.node .black b bl (.node .red z br aux)),
        context.cursor, .fixup⟩) :
    completion.after =
      recolorAfterInsert context q a b z al ar bl br aux := by
  let redLocal : Tree :=
    .node .red q (.node .black a al ar)
      (.node .black b bl (.node .red z br aux))
  let blackLocal : Tree :=
    .node .black q (.node .black a al ar)
      (.node .black b bl (.node .red z br aux))
  rcases input.blackParentOrRoot with root | ⟨frame, outer, cursorEq, black⟩
  · have rootStep : InsertStep
        ⟨key, redLocal, context.cursor, .fixup⟩
        ⟨key, redLocal, [], .rootFinalize⟩ := by
      simpa [root] using
        (InsertStep.fixupAtRoot (key := key) (focus := redLocal))
    have finalStep : InsertStep
        ⟨key, redLocal, [], .rootFinalize⟩
        (InsertState.finished blackLocal key) := by
      simpa [InsertState.finished, redLocal, blackLocal,
        Tree.recolor] using
        (InsertStep.finalizeRoot (key := key) (tree := redLocal))
    let canonical :=
      ((InsertCompletion.finished blackLocal key).prepend
        finalStep).prepend rootStep
    have finalEq : completion.after = blackLocal :=
      InsertChain.finished_unique completion.chain canonical.chain
        rfl rfl completion.ends canonical.ends
    simpa [recolorAfterInsert, root, blackLocal, Context.plug,
      Cursor.plug] using finalEq
  · have nonroot : context.cursor ≠ [] := by
      simp [cursorEq]
    have cursorRootBlack : Cursor.RootBlack context.cursor := by
      have rootBefore := input.globalRB.2
      rw [input.located.1] at rootBefore
      exact Cursor.rootBlack_of_plug (by
        simpa [Context.plug] using rootBefore)
    let rebuilt := context.plug redLocal
    have rebuiltRootBlack : rebuilt.rootColor = .black := by
      apply cursorRootBlack.plug
      exact fun empty => False.elim (nonroot empty)
    have recolorEq : rebuilt.recolor .black = rebuilt :=
      Tree.recolor_black_eq_of_rootColor rebuiltRootBlack
    have parentStep : InsertStep
        ⟨key, redLocal, context.cursor, .fixup⟩
        ⟨key, rebuilt, [], .rootFinalize⟩ := by
      cases frame with
      | mk side color parentKey sibling =>
          cases color with
          | red => simp at black
          | black =>
              simpa [rebuilt, cursorEq, Context.plug, Cursor.plug,
                Frame.plug] using
                (InsertStep.parentBlack (key := key)
                  (focus := redLocal) (side := side)
                  (parentKey := parentKey) (sibling := sibling)
                  (outer := outer))
    have finalStep : InsertStep
        ⟨key, rebuilt, [], .rootFinalize⟩
        (InsertState.finished rebuilt key) := by
      simpa [InsertState.finished, recolorEq] using
        (InsertStep.finalizeRoot (key := key) (tree := rebuilt))
    let canonical :=
      ((InsertCompletion.finished rebuilt key).prepend
        finalStep).prepend parentStep
    have finalEq : completion.after = rebuilt :=
      InsertChain.finished_unique completion.chain canonical.chain
        rfl rfl completion.ends canonical.ends
    simpa [recolorAfterInsert, rebuilt, cursorEq] using finalEq

theorem RecolorBStage.finalInsertedLayout
    {height : Nat} {whole : Tree} {context : Context}
    {q a b : Rat} {al ar bl br : Tree}
    {aStage : RecolorAStage height whole context q a b al ar bl br}
    (input : RecolorInput height whole context q a b al ar bl br)
    (bStage : RecolorBStage height whole context q a b al ar bl br
      aStage) :
    ∃ (z : Rat) (aux : Tree),
      IsU height aux ∧
      bStage.witness.boundarySubtree = .node .red z br aux ∧
      bStage.witness.boundaryOccurrence.rule = .uncleRedRight ∧
      bStage.witness.finalWhole =
        recolorAfterInsert context q a b z al ar bl br aux := by
  rcases bStage.force_uncleRedRight with
    ⟨z, aux, localEq, auxShape, ruleEq, nextEq⟩
  let actual := bStage.witness.boundaryOccurrence.nextCompletion
  have actualChain := actual.chain
  change InsertChain
    (bStage.witness.boundaryOccurrence.next ::
      bStage.witness.boundaryOccurrence.afterStates) at actualChain
  rw [nextEq] at actualChain
  have actualEnds := actual.ends
  change
    (bStage.witness.boundaryOccurrence.next ::
      bStage.witness.boundaryOccurrence.afterStates).getLast? =
      some (InsertState.finished bStage.witness.finalWhole
        bStage.witness.boundaryOccurrence.next.insertedKey)
    at actualEnds
  rw [nextEq] at actualEnds
  let completion : InsertCompletion
      ⟨bStage.witness.lastKey,
        .node .red q (.node .black a al ar)
          (.node .black b bl (.node .red z br aux)),
        context.cursor, .fixup⟩ :=
    { after := bStage.witness.finalWhole
      tail := bStage.witness.boundaryOccurrence.afterStates
      chain := actualChain
      ends := actualEnds }
  have completionAfter :
      completion.after = bStage.witness.finalWhole := by rfl
  exact ⟨z, aux, auxShape, localEq, ruleEq,
    completionAfter.symm.trans (input.finish_after_uncle completion)⟩

theorem recolorDeleteContext_within (context : Context) (q a b : Rat)
    (al ar bl : Tree) :
    Cursor.AtOrBelow context.cursor
      (recolorDeleteContext context q a b al ar bl).cursor := by
  exact ((Cursor.AtOrBelow.refl context.cursor).cons
    (Frame.right (if context.cursor.isEmpty then .black else .red) q
      (.node .black a al ar))).cons
    (Frame.right .black b bl)

theorem RecolorBStage.toDeleteAuxInput
    {height : Nat} {whole : Tree} {context : Context}
    {q a b z : Rat} {al ar bl br aux : Tree}
    {aStage : RecolorAStage height whole context q a b al ar bl br}
    (input : RecolorInput height whole context q a b al ar bl br)
    (bStage : RecolorBStage height whole context q a b al ar bl br
      aStage)
    (auxShape : IsU height aux)
    (layoutEq : bStage.witness.finalWhole =
      recolorAfterInsert context q a b z al ar bl br aux) :
    DeleteAuxInput height bStage.witness.finalWhole
      (recolorDeleteContext context q a b al ar bl) br aux z
      (recolorProtectedCore br) := by
  let afterLocal : Tree :=
    .node
      (if context.cursor.isEmpty then .black else .red) q
      (.node .black a al ar)
      (.node .black b bl (.node .red z br aux))
  have afterBST : BST (context.cursor.plug afterLocal) := by
    simpa [layoutEq, recolorAfterInsert, afterLocal, Context.plug] using
      bStage.witness.finalRB.1.1
  have outerFits : Cursor.FitsAt context.cursor context.interval
      afterLocal :=
    Cursor.FitsAt.of_plugBST input.located.2 afterBST
  have localBST : BST afterLocal := Cursor.bst_focus afterBST
  have firstFits := outerFits.rightChild localBST
  have secondFits := firstFits.rightChild localBST.2.1
  let deleteContext := recolorDeleteContext context q a b al ar bl
  have located : deleteContext.Locates bStage.witness.finalWhole
      (.node .red z br aux) := by
    constructor
    · rw [layoutEq]
      simp [deleteContext, recolorDeleteContext,
        recolorAfterInsert, Context.plug, Cursor.plug,
        Frame.right, Frame.plug]
    · simpa [deleteContext, recolorDeleteContext]
        using secondFits
  have localRB : RBLocal (.node .red z br aux) :=
    Context.Locates.localRB located bStage.witness.finalRB
  have auxBST : BST aux := localRB.1.2.1
  have disjoint : KeysDisjoint br.keys (z :: aux.keys) := by
    intro key coreMember rightMember
    simp only [List.mem_cons] at rightMember
    rcases rightMember with equal | member
    · have less := localRB.1.2.2.1 key coreMember
      grind
    · have less := localRB.1.2.2.1 key coreMember
      have greater := localRB.1.2.2.2 key member
      grind
  exact
    { globalRB := bStage.witness.finalRB
      located := located
      localRB := localRB
      coreShape := input.brShape
      auxRB := auxShape.toRBLocal auxBST
      auxBlackHeight := auxShape.blackHeight
      protectedHolds := by
        constructor
        · intro key member
          exact member
        · intro edge member
          simp [recolorProtectedCore] at member
      protectedKeysExact := List.Perm.refl _
      auxiliaryDisjoint := disjoint }

theorem RecolorBStage.insertRun
    {height : Nat} {whole : Tree} {context : Context}
    {q a b : Rat} {al ar bl br : Tree}
    {aStage : RecolorAStage height whole context q a b al ar bl br}
    (bStage : RecolorBStage height whole context q a b al ar bl br
      aStage) :
    RBInsertRun
      (aStage.witness.program ++
        (bStage.witness.prefixProgram ++ [bStage.witness.lastKey]))
      whole bStage.witness.finalWhole := by
  have last : RBInsertRun [bStage.witness.lastKey]
      bStage.witness.beforeLast bStage.witness.finalWhole :=
    .cons bStage.witness.beforeLastRB
      ⟨bStage.witness.lastTrace⟩ bStage.witness.finalRB
      (.nil bStage.witness.finalRB)
  exact aStage.witness.run.append
    (bStage.witness.prefixRun.append last)

theorem RecolorBStage.insertFresh
    {height : Nat} {whole : Tree} {context : Context}
    {q a b : Rat} {al ar bl br : Tree}
    {aStage : RecolorAStage height whole context q a b al ar bl br}
    (bStage : RecolorBStage height whole context q a b al ar bl br
      aStage) :
    ∀ key ∈
      aStage.witness.program ++
        (bStage.witness.prefixProgram ++ [bStage.witness.lastKey]),
      key ∉ whole.keys := by
  intro key member
  rcases List.mem_append.mp member with first | second
  · exact aStage.supply.fresh key
      (aStage.witness.usesSupply.mem_iff.mp first)
  · have inSupply := bStage.witness.usesSupply.mem_iff.mp second
    have notFirstWhole := bStage.supply.fresh key inSupply
    intro inWhole
    exact notFirstWhole
      ((aStage.witness.run.mem_final_iff key).mpr (Or.inr inWhole))

/-- The B boundary contains the original E-core plus exactly the keys
    inserted by A and B; cancellation identifies precisely z and U. -/
theorem RecolorBStage.auxKeysExact
    {height : Nat} {whole : Tree} {context : Context}
    {q a b z : Rat} {al ar bl br aux : Tree}
    {aStage : RecolorAStage height whole context q a b al ar bl br}
    (bStage : RecolorBStage height whole context q a b al ar bl br
      aStage)
    (localEq : bStage.witness.boundarySubtree =
      .node .red z br aux) :
    (z :: aux.keys).Perm
      (aStage.witness.program ++
        (bStage.witness.prefixProgram ++ [bStage.witness.lastKey])) := by
  let secondProgram :=
    bStage.witness.prefixProgram ++ [bStage.witness.lastKey]
  have secondExact :
      (Tree.node .red z br aux).keys.Perm
        (aStage.witness.finalSubtree.keys ++ secondProgram) := by
    simpa only [localEq, List.append_assoc] using
      bStage.witness.exactBoundaryKeys
  have firstExact :
      (aStage.witness.finalSubtree.keys ++ secondProgram).Perm
        ((br.keys ++ aStage.witness.program) ++ secondProgram) :=
    aStage.witness.exactLocalKeys.append_right secondProgram
  have moved :
      (br.keys ++ (z :: aux.keys)).Perm
        (Tree.node .red z br aux).keys := by
    simpa [Tree.keys, List.append_assoc] using
      ((List.perm_append_comm
        (l₁ := br.keys) (l₂ := [z])).append_right aux.keys)
  have normalized :
      (br.keys ++ (z :: aux.keys)).Perm
        (br.keys ++ (aStage.witness.program ++ secondProgram)) := by
    exact moved.trans (secondExact.trans (firstExact.trans
      (List.Perm.of_eq (by simp [List.append_assoc]))))
  simpa [secondProgram] using
    (List.perm_append_left_iff br.keys).mp normalized

theorem RecolorInput.resultSameKeys
    {height : Nat} {whole : Tree} {context : Context}
    {q a b : Rat} {al ar bl br : Tree}
    (input : RecolorInput height whole context q a b al ar bl br) :
    (recolorResult context q a b al ar bl br).SameKeys whole := by
  have localSame :
      (Tree.node .black q
        (.node .red a al ar) (.node .red b bl br)).SameKeys
      (.node (if context.cursor.isEmpty then .black else .red) q
        (.node .black a al ar) (.node .black b bl br)) := by
    intro key
    simp [Tree.keys]
  have globalSame :=
    Cursor.plug_sameKeys (cursor := context.cursor) localSame
  rw [input.located.1]
  simpa [recolorResult, Context.plug] using globalSame.symm

/-- The original four E-subtrees and q,a,b remain literal nodes at the
    endpoint; every inserted rational is subsequently deleted. -/
theorem RecolorInput.exists_witness
    {height : Nat} {whole : Tree} {context : Context}
    {q a b : Rat} {al ar bl br : Tree}
    (input : RecolorInput height whole context q a b al ar bl br) :
    Nonempty (RecolorWitness height whole context q a b al ar bl br) := by
  rcases input.exists_a_stage with ⟨aStage⟩
  rcases aStage.exists_b_stage input with ⟨bStage⟩
  rcases bStage.finalInsertedLayout input with
    ⟨z, aux, auxShape, localEq, ruleEq, layoutEq⟩
  have deleteInput :=
    bStage.toDeleteAuxInput input auxShape layoutEq
  rcases deleteInput.exists_witness with ⟨deleteWitness⟩
  have deleteRun : LocalDeleteRun
      (recolorDeleteContext context q a b al ar bl)
      deleteWitness.program bStage.witness.finalWhole
      (recolorResult context q a b al ar bl br) := by
    simpa [recolorDeleteContext, recolorResult,
      Context.plug, Cursor.plug, Frame.right, Frame.plug] using
      deleteWitness.run
  have finalRB : RBTree
      (recolorResult context q a b al ar bl br) := by
    simpa [recolorDeleteContext, recolorResult,
      Context.plug, Cursor.plug, Frame.right, Frame.plug] using
      deleteWitness.finalRB
  have sameAuxKeys :
      (aStage.witness.program ++
        (bStage.witness.prefixProgram ++ [bStage.witness.lastKey])).Perm
        deleteWitness.program := by
    rcases deleteWitness.orderedProgram with
      ⟨auxProgram, auxProgramPerm, _, programEq⟩
    rw [programEq]
    have rotate : (z :: aux.keys).Perm (aux.keys ++ [z]) := by
      simpa using
        (List.perm_append_comm (l₁ := [z]) (l₂ := aux.keys))
    have deletedKeys :
        (z :: aux.keys).Perm (auxProgram ++ [z]) :=
      rotate.trans (auxProgramPerm.symm.append_right [z])
    exact (bStage.auxKeysExact localEq).symm.trans deletedKeys
  have insertedCount :
      (aStage.witness.program ++
        (bStage.witness.prefixProgram ++
          [bStage.witness.lastKey])).length =
        2 ^ (height + 1) - 1 := by
    have aCount := aStage.witness.operationCount
    have bCount := bStage.witness.operationCount
    have positive : 0 < 2 ^ height :=
      Nat.pow_pos (by decide)
    simp only [List.length_append, List.length_singleton]
    rw [Nat.pow_succ]
    omega
  exact ⟨{
    insertProgram := aStage.witness.program ++
      (bStage.witness.prefixProgram ++ [bStage.witness.lastKey])
    afterInsert := bStage.witness.finalWhole
    insertRun := bStage.insertRun
    auxRoot := z
    auxTree := aux
    auxShape := auxShape
    afterInsertEq := layoutEq
    genuineUncleRed :=
      ⟨bStage.witness.beforeLast, bStage.witness.lastKey,
        bStage.witness.lastTrace,
        bStage.witness.boundaryOccurrence, ruleEq⟩
    insertCount := insertedCount
    deleteProgram := deleteWitness.program
    deleteContext := recolorDeleteContext context q a b al ar bl
    deleteContextEq := rfl
    deleteWithin := recolorDeleteContext_within context q a b al ar bl
    deleteRun := deleteRun
    sameAuxKeys := sameAuxKeys
    deleteCount := by
      have lengthEq := sameAuxKeys.length_eq
      omega
    insertFresh := bStage.insertFresh
    finalRB := finalRB
    noTemporaryKeys := by
      intro key member finalMember
      exact bStage.insertFresh key member
        ((input.resultSameKeys key).mp finalMember)
  }⟩

theorem recolorStatement_correct : RecolorStatement := by
  intro height whole context q a b al ar bl br input
  exact input.exists_witness

theorem recolor4_general : RecolorStatement :=
  recolorStatement_correct

end RedBlackRat.Construction
