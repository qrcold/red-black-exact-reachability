import RedBlackRat.Construction.AuxLive

namespace RedBlackRat.Construction

open RedBlackRat
open RedBlackRat.CLRS

/-- Syntactic counts of complete operations in the selected program. -/
def programInsertCount : List Operation → Nat
  | [] => 0
  | .insert _ :: rest => programInsertCount rest + 1
  | .delete _ :: rest => programInsertCount rest

def programDeleteCount : List Operation → Nat
  | [] => 0
  | .insert _ :: rest => programDeleteCount rest
  | .delete _ :: rest => programDeleteCount rest + 1

theorem programInsertCount_append (first second : List Operation) :
    programInsertCount (first ++ second) =
      programInsertCount first + programInsertCount second := by
  induction first with
  | nil => simp [programInsertCount]
  | cons op rest ih =>
      cases op <;> simp [programInsertCount, ih, Nat.add_comm,
        Nat.add_left_comm]

theorem programDeleteCount_append (first second : List Operation) :
    programDeleteCount (first ++ second) =
      programDeleteCount first + programDeleteCount second := by
  induction first with
  | nil => simp [programDeleteCount]
  | cons op rest ih =>
      cases op <;> simp [programDeleteCount, ih, Nat.add_comm,
        Nat.add_left_comm]

theorem programInsertCount_insert_map (keys : List Rat) :
    programInsertCount (keys.map Operation.insert) = keys.length := by
  induction keys with
  | nil => rfl
  | cons key rest ih => simp [programInsertCount, ih]

theorem programDeleteCount_insert_map (keys : List Rat) :
    programDeleteCount (keys.map Operation.insert) = 0 := by
  induction keys with
  | nil => rfl
  | cons key rest ih => simp [programDeleteCount, ih]

theorem programInsertCount_delete_map (keys : List Rat) :
    programInsertCount (keys.map Operation.delete) = 0 := by
  induction keys with
  | nil => rfl
  | cons key rest ih => simp [programInsertCount, ih]

theorem programDeleteCount_delete_map (keys : List Rat) :
    programDeleteCount (keys.map Operation.delete) = keys.length := by
  induction keys with
  | nil => rfl
  | cons key rest ih => simp [programDeleteCount, ih]

theorem program_length_eq_insert_add_delete (program : List Operation) :
    program.length = programInsertCount program + programDeleteCount program := by
  induction program with
  | nil => rfl
  | cons op rest ih =>
      cases op <;> simp [programInsertCount, programDeleteCount, ih,
        Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

/-- Keep the complete quantitative Recolor witness at the black-pair wrapper.
    The four original E-subtrees are exposed by `leftEq` and `rightEq`. -/
structure BlackPairRecolorWitness (height : Nat) (whole left right : Tree)
    (context : Context) (root : Rat) where
  a : Rat
  b : Rat
  al : Tree
  ar : Tree
  bl : Tree
  br : Tree
  leftEq : left = .node .black a al ar
  rightEq : right = .node .black b bl br
  recolor : RecolorWitness height whole context root a b al ar bl br
  endpointEq :
    recolorResult context root a b al ar bl br =
      context.plug
        (.node (if context.cursor.isEmpty then .black else .red)
          root left right)

namespace BlackPairRecolorWitness

def insertProgram {height whole left right context root}
    (w : BlackPairRecolorWitness height whole left right context root) :
    List Rat := w.recolor.insertProgram

def afterInsert {height whole left right context root}
    (w : BlackPairRecolorWitness height whole left right context root) :
    Tree := w.recolor.afterInsert

def deleteProgram {height whole left right context root}
    (w : BlackPairRecolorWitness height whole left right context root) :
    List Rat := w.recolor.deleteProgram

def deleteContext {height whole left right context root}
    (w : BlackPairRecolorWitness height whole left right context root) :
    Context := w.recolor.deleteContext

def program {height whole left right context root}
    (w : BlackPairRecolorWitness height whole left right context root) :
    List Operation :=
  w.insertProgram.map Operation.insert ++
    w.deleteProgram.map Operation.delete

theorem insertRun {height whole left right context root}
    (w : BlackPairRecolorWitness height whole left right context root) :
    RBInsertRun w.insertProgram whole w.afterInsert :=
  w.recolor.insertRun

theorem deleteRun {height whole left right context root}
    (w : BlackPairRecolorWitness height whole left right context root) :
    LocalDeleteRun w.deleteContext w.deleteProgram w.afterInsert
      (context.plug
        (.node (if context.cursor.isEmpty then .black else .red)
          root left right)) := by
  rw [← w.endpointEq]
  exact w.recolor.deleteRun

theorem finalRB {height whole left right context root}
    (w : BlackPairRecolorWitness height whole left right context root) :
    RBTree
      (context.plug
        (.node (if context.cursor.isEmpty then .black else .red)
          root left right)) := by
  rw [← w.endpointEq]
  exact w.recolor.finalRB

theorem insertLength {height whole left right context root}
    (w : BlackPairRecolorWitness height whole left right context root) :
    w.insertProgram.length = 2 ^ (height + 1) - 1 :=
  w.recolor.insertCount

theorem deleteLength {height whole left right context root}
    (w : BlackPairRecolorWitness height whole left right context root) :
    w.deleteProgram.length = 2 ^ (height + 1) - 1 :=
  w.recolor.deleteCount

theorem sameAuxKeys {height whole left right context root}
    (w : BlackPairRecolorWitness height whole left right context root) :
    w.insertProgram.Perm w.deleteProgram :=
  w.recolor.sameAuxKeys

theorem noTemporaryKeys {height whole left right context root}
    (w : BlackPairRecolorWitness height whole left right context root) :
    ∀ key ∈ w.insertProgram,
      key ∉ (context.plug
        (.node (if context.cursor.isEmpty then .black else .red)
          root left right)).keys := by
  rw [← w.endpointEq]
  exact w.recolor.noTemporaryKeys

theorem toGenuineRun {height whole left right context root}
    (w : BlackPairRecolorWitness height whole left right context root) :
    GenuineRun w.program whole
      (context.plug
        (.node (if context.cursor.isEmpty then .black else .red)
          root left right)) := by
  rw [← w.endpointEq]
  exact w.recolor.toGenuineRun

/-- Machine-checked arithmetic on the two counts already in `RecolorWitness`. -/
theorem totalUpdateCount {height whole left right context root}
    (w : BlackPairRecolorWitness height whole left right context root) :
    w.insertProgram.length + w.deleteProgram.length =
      2 * (2 ^ (height + 1) - 1) := by
  rw [w.insertLength, w.deleteLength]
  omega

theorem programLength {height whole left right context root}
    (w : BlackPairRecolorWitness height whole left right context root) :
    w.program.length = 2 * (2 ^ (height + 1) - 1) := by
  simpa [program] using w.totalUpdateCount

/-- Creation events in this Recolor block are precisely its temporary
    insertion program, not the genuine node restored outside the block. -/
def auxCreationCount {height whole left right context root}
    (w : BlackPairRecolorWitness height whole left right context root) :
    Nat := w.insertProgram.length

theorem auxCreationCount_exact {height whole left right context root}
    (w : BlackPairRecolorWitness height whole left right context root) :
    w.auxCreationCount = 2 ^ (height + 1) - 1 :=
  w.insertLength

theorem programLength_eq_twice_aux {height whole left right context root}
    (w : BlackPairRecolorWitness height whole left right context root) :
    w.program.length = 2 * w.auxCreationCount := by
  rw [w.programLength, w.auxCreationCount_exact]

theorem programInsertCount_exact {height whole left right context root}
    (w : BlackPairRecolorWitness height whole left right context root) :
    programInsertCount w.program = w.auxCreationCount := by
  simp [program, programInsertCount_append,
    programInsertCount_insert_map, programInsertCount_delete_map,
    auxCreationCount]

theorem programDeleteCount_exact {height whole left right context root}
    (w : BlackPairRecolorWitness height whole left right context root) :
    programDeleteCount w.program = w.auxCreationCount := by
  simp [program, programDeleteCount_append,
    programDeleteCount_insert_map, programDeleteCount_delete_map,
    auxCreationCount]
  exact w.sameAuxKeys.length_eq.symm

end BlackPairRecolorWitness

theorem BlackPairRecolorWitness.boundaryPeak_exact
    {height : Nat} {whole left right : Tree}
    {context : Context} {root : Rat}
    (w : BlackPairRecolorWitness height whole left right context root) :
    BoundaryPeak (w.toGenuineRun)
      (whole.nodeCount + (2 ^ (height + 1) - 1)) := by
  exact BoundaryPeak.transport_finish w.endpointEq
    w.recolor.boundaryPeak_exact

theorem BlackPairRecolorWitness.insertProgram_nodup
    {height : Nat} {whole left right : Tree}
    {context : Context} {root : Rat}
    (w : BlackPairRecolorWitness height whole left right context root) :
    w.insertProgram.Nodup :=
  RBInsertRun.program_nodup w.recolor.insertRun

theorem BlackPairRecolorWitness.batchLive_finish_zero
    {height : Nat} {whole left right : Tree}
    {context : Context} {root : Rat}
    (w : BlackPairRecolorWitness height whole left right context root) :
    batchLiveCount w.insertProgram
      (context.plug
        (.node (if context.cursor.isEmpty then .black else .red)
          root left right)) = 0 := by
  rw [← w.endpointEq]
  exact w.recolor.batchLive_finish_zero

theorem BlackPairRecolorWitness.auxLivePeak_exact
    {height : Nat} {whole left right : Tree}
    {context : Context} {root : Rat}
    (w : BlackPairRecolorWitness height whole left right context root) :
    AuxiliaryLivePeak w.toGenuineRun (2 ^ (height + 1) - 1) := by
  have cert : AuxiliaryLivePeak w.recolor.toGenuineRun
      w.insertProgram.length :=
    .recolor w.recolor w.recolor.batchLivePeak_exact
      w.recolor.batchLive_start_zero
      w.recolor.batchLive_finish_zero
  have transported : AuxiliaryLivePeak w.toGenuineRun
      w.insertProgram.length :=
    AuxiliaryLivePeak.transport_finish w.endpointEq cert
  simpa only [w.insertLength] using transported

theorem BlackPairRecolorWitness.boundaryPeak_eq_start_add_live
    {height : Nat} {whole left right : Tree}
    {context : Context} {root : Rat}
    (w : BlackPairRecolorWitness height whole left right context root) :
    BoundaryPeak w.toGenuineRun
      (whole.nodeCount + w.insertProgram.length) := by
  rw [w.insertLength]
  exact w.boundaryPeak_exact

theorem BlackPairRecolorWitness.boundaryPeak_and_auxLivePeak
    {height : Nat} {whole left right : Tree}
    {context : Context} {root : Rat}
    (w : BlackPairRecolorWitness height whole left right context root) :
    ∃ livePeak : Nat,
      AuxiliaryLivePeak w.toGenuineRun livePeak ∧
      BoundaryPeak w.toGenuineRun (whole.nodeCount + livePeak) := by
  exact ⟨2 ^ (height + 1) - 1,
    w.auxLivePeak_exact, w.boundaryPeak_exact⟩

/-- The black-pair wrapper, retaining the entire existing Recolor witness. -/
theorem recolor_black_pair_exact_quantitative
    {height : Nat} {whole left right : Tree}
    {context : Context} {root : Rat}
    (leftShape : IsE (height + 1) left)
    (rightShape : IsE (height + 1) right)
    (legal : RBTree whole)
    (located : context.Locates whole
      (.node .black root
        (left.recolor .red) (right.recolor .red)))
    (parentOrRoot :
      context.cursor = [] ∨ HasBlackParentContext context) :
    Nonempty (BlackPairRecolorWitness height whole left right context root) := by
  cases leftShape with
  | succ alShape arShape =>
      cases rightShape with
      | succ blShape brShape =>
          let input : RecolorInput height whole context
              root _ _ _ _ _ _ :=
            { globalRB := legal
              located := by
                simpa [Tree.recolor] using located
              alShape := alShape
              arShape := arShape
              blShape := blShape
              brShape := brShape
              blackParentOrRoot := parentOrRoot }
          rcases recolor4_general height whole context root
              _ _ _ _ _ _ input with ⟨witness⟩
          exact ⟨{
            a := _
            b := _
            al := _
            ar := _
            bl := _
            br := _
            leftEq := rfl
            rightEq := rfl
            recolor := witness
            endpointEq := by simp [recolorResult]
          }⟩

theorem recolor_black_pair_exact_boundary_peak
    {height : Nat} {whole left right : Tree}
    {context : Context} {root : Rat}
    (leftShape : IsE (height + 1) left)
    (rightShape : IsE (height + 1) right)
    (legal : RBTree whole)
    (located : context.Locates whole
      (.node .black root
        (left.recolor .red) (right.recolor .red)))
    (parentOrRoot :
      context.cursor = [] ∨ HasBlackParentContext context) :
    ∃ w : BlackPairRecolorWitness height whole left right context root,
      BoundaryPeak (w.toGenuineRun)
        (whole.nodeCount + (2 ^ (height + 1) - 1)) := by
  rcases recolor_black_pair_exact_quantitative leftShape rightShape
      legal located parentOrRoot with ⟨w⟩
  exact ⟨w, w.boundaryPeak_exact⟩

/-- The exact top-level recolor used at each restoration level.  It is only
    a wrapper around the already-proved genuine A/B + DeleteAux theorem. -/
theorem recolor_black_pair_exact
    {height : Nat} {whole left right : Tree}
    {context : Context} {root : Rat}
    (leftShape : IsE (height + 1) left)
    (rightShape : IsE (height + 1) right)
    (legal : RBTree whole)
    (located : context.Locates whole
      (.node .black root
        (left.recolor .red) (right.recolor .red)))
    (parentOrRoot :
      context.cursor = [] ∨ HasBlackParentContext context) :
    ∃ program : List Operation,
      GenuineRun program whole
        (context.plug
          (.node (if context.cursor.isEmpty then .black else .red)
            root left right)) ∧
      RBTree (context.plug
        (.node (if context.cursor.isEmpty then .black else .red)
          root left right)) := by
  rcases recolor_black_pair_exact_quantitative leftShape rightShape legal
      located parentOrRoot with ⟨witness⟩
  exact ⟨witness.program, witness.toGenuineRun, witness.finalRB⟩

/-- Lift an explicit localized insertion completion through the actual BST
    descent without forgetting its exact final tree. -/
theorem Cursor.FitsAt.prependInsertDescent_exact
    {cursor : Cursor} {interval : KeyInterval}
    {focus : Tree} {key : Rat}
    (localized : Cursor.FitsAt cursor interval focus)
    (keyFits : interval.Contains key)
    (completion : InsertCompletion
      ⟨key, focus, cursor, .descend⟩) :
    ∃ result : InsertCompletion
      (InsertState.start (cursor.plug focus) key),
        result.after = completion.after := by
  induction localized generalizing key with
  | root =>
      exact ⟨by
        simpa [InsertState.start, Cursor.plug] using completion, rfl⟩
  | @left outer parentInterval color pivot sibling focus
      pivotFits focusFits siblingFits outerFits ih =>
      have less : key < pivot := by
        simpa [KeyInterval.Contains, KeyInterval.leftOf, Bound.Lt]
          using keyFits.2
      have parentFits : parentInterval.Contains key :=
        ⟨keyFits.1, keyFits.2.trans pivotFits.2⟩
      let parentCompletion := completion.prepend
        (InsertStep.descendLeft less)
      rcases ih parentFits parentCompletion with ⟨result, afterEq⟩
      let globalResult : InsertCompletion
          (InsertState.start
            (Cursor.plug outer (.node color pivot focus sibling)) key) := by
        simpa [InsertState.start, Cursor.plug, Frame.left, Frame.plug]
          using result
      refine ⟨globalResult, ?_⟩
      simpa [globalResult, parentCompletion, InsertCompletion.prepend]
        using afterEq
  | @right outer parentInterval color pivot sibling focus
      pivotFits siblingFits focusFits outerFits ih =>
      have less : pivot < key := by
        simpa [KeyInterval.Contains, KeyInterval.rightOf, Bound.Lt]
          using keyFits.1
      have parentFits : parentInterval.Contains key :=
        ⟨pivotFits.1.trans keyFits.1, keyFits.2⟩
      let parentCompletion := completion.prepend
        (InsertStep.descendRight less)
      rcases ih parentFits parentCompletion with ⟨result, afterEq⟩
      let globalResult : InsertCompletion
          (InsertState.start
            (Cursor.plug outer (.node color pivot sibling focus)) key) := by
        simpa [InsertState.start, Cursor.plug, Frame.right, Frame.plug]
          using result
      refine ⟨globalResult, ?_⟩
      simpa [globalResult, parentCompletion, InsertCompletion.prepend]
        using afterEq

/-- Inserting at a known NIL below a black parent is the ordinary CLRS
    place/black-parent/finalize trace, with no rotation and exact endpoint. -/
theorem insert_nil_blackParent_exact
    {whole : Tree} {context : Context} {key parentKey : Rat}
    {side : Side} {sibling : Tree} {outer : Cursor}
    (legal : RBTree whole)
    (located : context.Locates whole .nil)
    (cursorEq : context.cursor =
      ⟨side, .black, parentKey, sibling⟩ :: outer)
    (keyFits : context.interval.Contains key)
    (fresh : key ∉ whole.keys) :
    Nonempty (InsertTrace whole key
      (context.plug (.node .red key .nil .nil))) := by
  let redLeaf := Tree.node .red key .nil .nil
  let target := context.plug redLeaf
  have cursorRootBlack : Cursor.RootBlack context.cursor := by
    apply Cursor.rootBlack_of_plug
    simpa [Context.plug, located.1] using legal.2
  have targetRootBlack : target.rootColor = .black := by
    change (context.cursor.plug redLeaf).rootColor = .black
    apply cursorRootBlack.plug
    intro impossible
    rw [cursorEq] at impossible
    cases impossible
  have recolorEq : target.recolor .black = target :=
    Tree.recolor_black_eq_of_rootColor targetRootBlack
  let done := InsertCompletion.finished target key
  let finalized : InsertCompletion
      ⟨key, target, [], .rootFinalize⟩ :=
    done.prepend (by
      simpa [InsertState.finished, recolorEq] using
        (InsertStep.finalizeRoot (key := key) (tree := target)))
  let fixed : InsertCompletion
      ⟨key, redLeaf, context.cursor, .fixup⟩ :=
    finalized.prepend (by
      simpa [target, redLeaf, Context.plug, cursorEq,
        Cursor.plug] using
        (InsertStep.parentBlack (key := key) (focus := redLeaf)
          (side := side) (parentKey := parentKey)
          (sibling := sibling) (outer := outer)))
  let placed : InsertCompletion
      ⟨key, .nil, context.cursor, .descend⟩ :=
    fixed.prepend InsertStep.place
  rcases Cursor.FitsAt.prependInsertDescent_exact
      located.2 keyFits placed with
    ⟨global, globalAfter⟩
  have afterEq : global.after = target := by
    simpa [placed, fixed, finalized, done,
      InsertCompletion.prepend, InsertCompletion.finished]
      using globalAfter
  exact ⟨{
    states := InsertState.start whole key :: global.tail
    chain := by
      rw [located.1]
      simpa [Context.plug] using global.chain
    begins := rfl
    ends := by
      simpa [located.1, Context.plug, target, redLeaf, afterEq,
        InsertState.start] using global.ends
    fresh := fresh
  }⟩

/-- Every localized red node of a legal whole tree is strictly below an
    actual black parent; this includes the red-leaf and deepest-red cases. -/
theorem locatedRed_hasBlackParent
    {whole left right : Tree} {context : Context} {key : Rat}
    (legal : RBTree whole)
    (located : context.Locates whole
      (.node .red key left right)) :
    HasBlackParentContext context := by
  let focus := Tree.node .red key left right
  have pluggedOK :
      RedChildrenBlack (context.cursor.plug focus) := by
    simpa [focus, Context.plug, located.1] using legal.1.2.1
  have pathOK : RedPathOK False context.cursor focus :=
    (redPathOK_of_plug pluggedOK).2
  cases cursorEq : context.cursor with
  | nil =>
      have rootRed : whole.rootColor = .red := by
        rw [located.1]
        simp [Context.plug, cursorEq, Cursor.plug, Tree.rootColor]
      rw [legal.2] at rootRed
      contradiction
  | cons frame outer =>
      refine ⟨frame, outer, cursorEq, ?_⟩
      have framePath : RedPathOK False (frame :: outer) focus := by
        simpa [cursorEq] using pathOK
      cases colorEq : frame.color with
      | black => rfl
      | red =>
          have focusBlack : focus.rootColor = .black :=
            ((framePath.2.1 colorEq).2.resolve_left id)
          simp [focus, Tree.rootColor] at focusBlack

/-- The manuscript's red-leaf case: genuine deletion gives a legal smaller
    tree, and one genuine insertion at the same NIL below its black parent
    restores the original tree literally. -/
theorem redLeaf_prune_restore_located
    {target : Tree} {context : Context} {key : Rat}
    (legal : RBTree target)
    (located : context.Locates target
      (.node .red key .nil .nil)) :
    ∃ smaller : Tree,
      smaller = context.plug .nil ∧
      Nonempty (DeleteTrace target key smaller) ∧
      RBTree smaller ∧
      smaller.nodeCount + 1 = target.nodeCount ∧
      Nonempty (InsertTrace smaller key target) := by
  let smaller := context.plug (.nil : Tree)
  rcases delete_located_redLeaf_complete_correct legal located with
    ⟨deleted, smallerRB, _, keysPerm⟩
  have count : smaller.nodeCount + 1 = target.nodeCount := by
    have lengthEq := keysPerm.length_eq
    simp only [List.length_cons] at lengthEq
    rw [Tree.keys_length_eq_nodeCount,
      Tree.keys_length_eq_nodeCount] at lengthEq
    change (context.plug (.nil : Tree)).nodeCount + 1 =
      target.nodeCount
    omega
  have localizedNil : context.Locates smaller .nil := by
    refine ⟨rfl, located.2.replace ?_⟩
    intro child member
    simp [Tree.keys] at member
  rcases locatedRed_hasBlackParent legal located with
    ⟨frame, outer, cursorEq, frameBlack⟩
  have keyFits : context.interval.Contains key :=
    located.fits key (by simp [Tree.keys])
  have fresh : key ∉ smaller.keys := by
    have originalNodup := BST.keys_nodup legal.1.1
    have prunedNodup : (key :: smaller.keys).Nodup :=
      keysPerm.nodup_iff.mp originalNodup
    exact (List.nodup_cons.mp prunedNodup).1
  cases frame with
  | mk side color parentKey sibling =>
      cases color with
      | red => cases frameBlack
      | black =>
          have cursorBlack :
              context.cursor =
                (⟨side, .black, parentKey, sibling⟩ : Frame) ::
                  outer := cursorEq
          rcases insert_nil_blackParent_exact smallerRB localizedNil
              cursorBlack keyFits fresh with ⟨restored⟩
          refine ⟨smaller, rfl, deleted, smallerRB, count, ?_⟩
          exact ⟨by simpa [smaller, located.1] using restored⟩

theorem redLeaf_prune_restore
    {target : Tree} {context : Context} {key : Rat}
    (legal : RBTree target)
    (located : context.Locates target
      (.node .red key .nil .nil)) :
    ∃ smaller : Tree,
      Nonempty (DeleteTrace target key smaller) ∧
      RBTree smaller ∧
      smaller.nodeCount + 1 = target.nodeCount ∧
      Nonempty (InsertTrace smaller key target) := by
  rcases redLeaf_prune_restore_located legal located with
    ⟨smaller, _, deleted, smallerRB, count, inserted⟩
  exact ⟨smaller, deleted, smallerRB, count, inserted⟩
/-- Deleting the leftmost black leaf from an all-black perfect tree leaves
    every ancestor in place and recolors exactly its right sibling red.
    This is a literal tree relation, not a deletion semantics. -/
inductive BlackLeftPrune : Nat → Tree → Rat → Tree → Prop where
  | leaf (key : Rat) :
      BlackLeftPrune 1 (.node .black key .nil .nil) key .nil
  | grow {height : Nat} {root leaf : Rat} {left right prunedLeft : Tree}
      (leftPrune : BlackLeftPrune (height + 1) left leaf prunedLeft)
      (rightShape : IsE (height + 1) right) :
      BlackLeftPrune (height + 2) (.node .black root left right) leaf
        (.node .black root prunedLeft (right.recolor .red))

/-- Every positive-height all-black perfect subtree has the canonical
    leftmost-black-leaf path required by the manuscript. -/
theorem IsE.existsBlackLeftPrune
    {height : Nat} {tree : Tree}
    (shape : IsE height tree) (positive : 0 < height) :
    ∃ leaf pruned, BlackLeftPrune height tree leaf pruned := by
  induction shape with
  | zero => omega
  | @succ h root left right leftShape rightShape leftIH rightIH =>
      cases h with
      | zero =>
          cases leftShape
          cases rightShape
          exact ⟨root, .nil, .leaf root⟩
      | succ smaller =>
          rcases leftIH (by omega) with ⟨leaf, prunedLeft, path⟩
          exact ⟨leaf,
            .node .black root prunedLeft (right.recolor .red),
            .grow path rightShape⟩

theorem BlackLeftPrune.originalShape
    {height : Nat} {original pruned : Tree} {leaf : Rat}
    (path : BlackLeftPrune height original leaf pruned) :
    IsE height original := by
  induction path with
  | leaf => exact .succ .zero .zero
  | grow leftPrune rightShape ih =>
      exact .succ ih rightShape

theorem BlackLeftPrune.leafMem
    {height : Nat} {original pruned : Tree} {leaf : Rat}
    (path : BlackLeftPrune height original leaf pruned) :
    leaf ∈ original.keys := by
  induction path with
  | leaf => simp [Tree.keys]
  | grow leftPrune rightShape ih =>
      simp only [Tree.keys, List.mem_cons, List.mem_append]
      exact Or.inr (Or.inl ih)

theorem BlackLeftPrune.prunedRootBlack
    {height : Nat} {original pruned : Tree} {leaf : Rat}
    (path : BlackLeftPrune height original leaf pruned) :
    pruned.rootColor = .black := by
  cases path <;> rfl

theorem BlackLeftPrune.count
    {height : Nat} {original pruned : Tree} {leaf : Rat}
    (path : BlackLeftPrune height original leaf pruned) :
    original.nodeCount = pruned.nodeCount + 1 := by
  induction path with
  | leaf => rfl
  | grow leftPrune rightShape ih =>
      simp only [Tree.nodeCount]
      cases rightShape with
      | succ leftShape rightShape =>
          simp only [Tree.recolor, Tree.nodeCount]
          omega

theorem BlackLeftPrune.prunedBlackHeight
    {height : Nat} {original pruned : Tree} {leaf : Rat}
    (path : BlackLeftPrune height original leaf pruned) :
    BlackHeight pruned (height - 1) := by
  induction path with
  | leaf => exact .nil
  | @grow h root leaf left right prunedLeft leftPrune rightShape ih =>
      have leftHeight : BlackHeight prunedLeft h := by
        simpa using ih
      simpa using BlackHeight.black leftHeight
        (BlackHeight.recolorRed_of_blackRoot
          rightShape.blackHeight rightShape.rootBlack)

theorem BlackLeftPrune.prunedRedChildren
    {height : Nat} {original pruned : Tree} {leaf : Rat}
    (path : BlackLeftPrune height original leaf pruned) :
    RedChildrenBlack pruned := by
  induction path with
  | leaf => trivial
  | @grow h root leaf left right prunedLeft leftPrune rightShape ih =>
      have childColors :
          right.left.rootColor = .black ∧
            right.right.rootColor = .black := by
        cases rightShape with
        | succ leftE rightE =>
            exact ⟨leftE.rootBlack, rightE.rootBlack⟩
      exact ⟨ih,
        RedChildrenBlack.recolorRed_of_childrenBlack
          rightShape.redChildrenBlack childColors.1 childColors.2,
        by intro impossible; cases impossible⟩

theorem BlackLeftPrune.prunedKeysSubset
    {height : Nat} {original pruned : Tree} {leaf : Rat}
    (path : BlackLeftPrune height original leaf pruned) :
    ∀ key ∈ pruned.keys, key ∈ original.keys := by
  induction path with
  | leaf =>
      intro key member
      simp [Tree.keys] at member
  | @grow h root leaf left right prunedLeft leftPrune rightShape ih =>
      intro key member
      simp only [Tree.keys, Tree.recolor_keys, List.mem_cons,
        List.mem_append] at member ⊢
      rcases member with equal | inLeft | inRight
      · exact Or.inl equal
      · exact Or.inr (Or.inl (ih key inLeft))
      · exact Or.inr (Or.inr inRight)

theorem BlackLeftPrune.prunedKeyNotMem
    {height : Nat} {original pruned : Tree} {leaf : Rat}
    (path : BlackLeftPrune height original leaf pruned)
    (ordered : BST original) :
    leaf ∉ pruned.keys := by
  induction path with
  | leaf => simp [Tree.keys]
  | @grow h root leaf left right prunedLeft leftPrune rightShape ih =>
      intro member
      simp only [Tree.keys, Tree.recolor_keys, List.mem_cons,
        List.mem_append] at member
      have less : leaf < root :=
        ordered.2.2.1 leaf leftPrune.leafMem
      rcases member with equal | inLeft | inRight
      · grind
      · exact ih ordered.1 inLeft
      · have greater := ordered.2.2.2 leaf inRight
        grind

theorem BlackLeftPrune.prunedBST
    {height : Nat} {original pruned : Tree} {leaf : Rat}
    (path : BlackLeftPrune height original leaf pruned)
    (ordered : BST original) : BST pruned := by
  induction path with
  | leaf => trivial
  | @grow h root leaf left right prunedLeft leftPrune rightShape ih =>
      refine ⟨ih ordered.1, ordered.2.1.recolor .red, ?_, ?_⟩
      · intro key member
        exact ordered.2.2.1 key (leftPrune.prunedKeysSubset key member)
      · intro key member
        exact ordered.2.2.2 key (by
          simpa [Tree.recolor_keys] using member)

/-- The path witness identifies the actual leftmost black leaf in the
    original whole tree, with its search cursor below the supplied context. -/
theorem BlackLeftPrune.locateLeaf
    {height : Nat} {original pruned whole : Tree} {leaf : Rat}
    {context : Context}
    (path : BlackLeftPrune height original leaf pruned)
    (located : context.Locates whole original)
    (ordered : BST original) :
    ∃ terminal : Context,
      terminal.Locates whole (.node .black leaf .nil .nil) ∧
      Cursor.AtOrBelow context.cursor terminal.cursor := by
  induction path generalizing whole context with
  | leaf key =>
      exact ⟨context, located, Cursor.AtOrBelow.refl context.cursor⟩
  | @grow h root leaf left right prunedLeft leftPrune rightShape ih =>
      let childContext : Context :=
        { cursor := Frame.left .black root right :: context.cursor
          interval := context.interval.leftOf root }
      have keyFits : context.interval.Contains leaf :=
        located.fits leaf (by
          simp only [Tree.keys, List.mem_cons, List.mem_append]
          exact Or.inr (Or.inl leftPrune.leafMem))
      have less : leaf < root :=
        ordered.2.2.1 leaf leftPrune.leafMem
      have childLocated : childContext.Locates whole left := by
        constructor
        · simpa [childContext, Context.plug, Cursor.plug,
            Frame.left, Frame.plug] using located.1
        · exact (located.2.descendLeft ordered keyFits less).1
      rcases ih childLocated ordered.1 with
        ⟨terminal, terminalLocated, childWithin⟩
      refine ⟨terminal, terminalLocated, ?_⟩
      exact (Cursor.AtOrBelow.cons
        (Cursor.AtOrBelow.refl context.cursor)
        (Frame.left .black root right)).trans childWithin

/-- The manuscript's entire all-black left spine is a sequence of genuine
    search, erase, and push-black-left steps.  The caller supplies only the
    completion after the deficit has reached the spine's outer cursor. -/
theorem BlackLeftPrune.prependDelete
    {height : Nat} {original pruned : Tree} {leaf : Rat}
    {outer : Cursor}
    (path : BlackLeftPrune height original leaf pruned)
    (ordered : BST original)
    (completion : DeleteCompletion
      ⟨leaf, pruned, outer, .fixup⟩) :
    ∃ result : DeleteCompletion
      ⟨leaf, original, outer, .search⟩,
        result.after = completion.after := by
  induction path generalizing outer with
  | leaf key =>
      exact ⟨completion.prepend
        (DeleteStep.eraseNoLeftBlack (key := key)
          (right := Tree.nil) (outer := outer)), rfl⟩
  | @grow h root leaf left right prunedLeft leftPrune rightShape ih =>
      have less : leaf < root :=
        ordered.2.2.1 leaf leftPrune.leafMem
      have leftOrdered : BST left := ordered.1
      have focusBlack : prunedLeft.rootColor = .black :=
        leftPrune.prunedRootBlack
      have siblingBlack : right.rootColor = .black :=
        rightShape.rootBlack
      have nearBlack : right.left.rootColor = .black := by
        cases rightShape with
        | succ leftE rightE => exact leftE.rootBlack
      have farBlack : right.right.rootColor = .black := by
        cases rightShape with
        | succ leftE rightE => exact rightE.rootBlack
      let pushed := completion.prepend
        (DeleteStep.blackSiblingChildrenBlackLeft
          focusBlack siblingBlack nearBlack farBlack)
      rcases ih leftOrdered pushed with ⟨lower, lowerAfter⟩
      refine ⟨lower.prepend (DeleteStep.descendLeft less), ?_⟩
      simpa [pushed, DeleteCompletion.prepend] using lowerAfter

/-- In the all-black-root case, the deficit propagates through exactly the
    black left spine and exits by the genuine root-fixup step. -/
theorem BlackLeftPrune.deleteAtRoot
    {height : Nat} {original pruned : Tree} {leaf : Rat}
    (path : BlackLeftPrune height original leaf pruned)
    (ordered : BST original) :
    Nonempty (DeleteTrace original leaf pruned) := by
  have prunedRootBlack := path.prunedRootBlack
  have recolorEq : pruned.recolor .black = pruned :=
    Tree.recolor_black_eq_of_rootColor prunedRootBlack
  let finished := DeleteCompletion.finished pruned leaf
  let finalized : DeleteCompletion
      ⟨leaf, pruned, [], .rootFinalize⟩ :=
    finished.prepend (by
      simpa [DeleteState.finished, recolorEq] using
        (DeleteStep.finalizeRoot (key := leaf) (tree := pruned)))
  let fixup : DeleteCompletion ⟨leaf, pruned, [], .fixup⟩ :=
    finalized.prepend DeleteStep.fixupAtRoot
  rcases path.prependDelete ordered fixup with ⟨searched, afterEq⟩
  have resultAfter : searched.after = pruned := by
    simpa [fixup, finalized, finished, DeleteCompletion.prepend,
      DeleteCompletion.finished] using afterEq
  exact ⟨by
    simpa [DeleteState.start, resultAfter] using searched.toTrace⟩

theorem BlackLeftPrune.prunedRBAtRoot
    {height : Nat} {original pruned : Tree} {leaf : Rat}
    (path : BlackLeftPrune height original leaf pruned)
    (ordered : BST original) : RBTree pruned := by
  refine ⟨⟨path.prunedBST ordered, path.prunedRedChildren,
    ⟨height - 1, path.prunedBlackHeight⟩⟩, path.prunedRootBlack⟩

/-- The non-root red-top case: after the black-leaf erase, all steps on the
    left spine are push-black-left, and the top red focus is blackened by the
    real CLRS red-focus exit.  The result is literal equality on every
    surviving key and child pointer. -/
theorem BlackLeftPrune.deleteBelowRed
    {height : Nat} {left right pruned whole : Tree}
    {context : Context} {root leaf : Rat}
    (path : BlackLeftPrune (height + 1) left leaf pruned)
    (rightShape : IsE (height + 1) right)
    (legal : RBTree whole)
    (located : context.Locates whole (.node .red root left right))
    (blackParent : HasBlackParentContext context) :
    Nonempty (DeleteTrace whole leaf
      (context.plug
        (.node .black root pruned (right.recolor .red)))) := by
  let resultLocal := Tree.node .black root pruned (right.recolor .red)
  let result := context.plug resultLocal
  rcases blackParent with ⟨frame, outer, cursorEq, frameBlack⟩
  have cursorRootBlack : Cursor.RootBlack context.cursor := by
    apply Cursor.rootBlack_of_plug
    simpa [Context.plug, located.1] using legal.2
  have resultRootBlack : result.rootColor = .black := by
    change (context.cursor.plug resultLocal).rootColor = .black
    apply cursorRootBlack.plug
    intro impossible
    rw [cursorEq] at impossible
    cases impossible
  have recolorEq : result.recolor .black = result :=
    Tree.recolor_black_eq_of_rootColor resultRootBlack
  let done := DeleteCompletion.finished result leaf
  let finalized : DeleteCompletion
      ⟨leaf, result, [], .rootFinalize⟩ :=
    done.prepend (by
      simpa [DeleteState.finished, recolorEq] using
        (DeleteStep.finalizeRoot (key := leaf) (tree := result)))
  let redFocus : DeleteCompletion
      ⟨leaf, .node .red root pruned (right.recolor .red),
        context.cursor, .fixup⟩ := by
    exact finalized.prepend (by
      simpa [result, resultLocal, Context.plug, cursorEq] using
        (DeleteStep.fixupRed (key := leaf) (focusKey := root)
          (left := pruned) (right := right.recolor .red)
          (frame := frame) (outer := outer)))
  have nearBlack : right.left.rootColor = .black := by
    cases rightShape with
    | succ leftE rightE => exact leftE.rootBlack
  have farBlack : right.right.rootColor = .black := by
    cases rightShape with
    | succ leftE rightE => exact rightE.rootBlack
  let pushed : DeleteCompletion
      ⟨leaf, pruned,
        Frame.left .red root right :: context.cursor, .fixup⟩ :=
    redFocus.prepend
      (DeleteStep.blackSiblingChildrenBlackLeft
        path.prunedRootBlack rightShape.rootBlack nearBlack farBlack)
  have localBST := located.localBST legal.1.1
  have less : leaf < root :=
    localBST.2.2.1 leaf path.leafMem
  rcases path.prependDelete localBST.1 pushed with
    ⟨leftSearch, leftAfter⟩
  let localSearch : DeleteCompletion
      ⟨leaf, .node .red root left right,
        context.cursor, .search⟩ :=
    leftSearch.prepend (DeleteStep.descendLeft less)
  have keyFits : context.interval.Contains leaf :=
    located.fits leaf (by
      simp only [Tree.keys, List.mem_cons, List.mem_append]
      exact Or.inr (Or.inl path.leafMem))
  rcases Cursor.FitsAt.prependDeleteSearch located.2 keyFits
      localSearch with ⟨globalSearch, globalAfter⟩
  have afterEq : globalSearch.after = result := by
    have localAfter : localSearch.after = result := by
      simpa [localSearch, pushed, redFocus, finalized, done,
        DeleteCompletion.prepend, DeleteCompletion.finished] using leftAfter
    exact globalAfter.trans localAfter
  exact ⟨by
    simpa [located.1, Context.plug, result, resultLocal,
      DeleteState.start, afterEq] using
      globalSearch.toTrace⟩

theorem BlackLeftPrune.deleteBelowRed_correct
    {height : Nat} {left right pruned whole : Tree}
    {context : Context} {root leaf : Rat}
    (path : BlackLeftPrune (height + 1) left leaf pruned)
    (rightShape : IsE (height + 1) right)
    (legal : RBTree whole)
    (located : context.Locates whole (.node .red root left right))
    (blackParent : HasBlackParentContext context) :
    RBTree (context.plug
      (.node .black root pruned (right.recolor .red))) ∧
    whole.keys.Perm (leaf :: (context.plug
      (.node .black root pruned (right.recolor .red))).keys) := by
  have localBST := located.localBST legal.1.1
  let childContext : Context :=
    { cursor := Frame.left .red root right :: context.cursor
      interval := context.interval.leftOf root }
  have keyFits : context.interval.Contains leaf :=
    located.fits leaf (by
      simp only [Tree.keys, List.mem_cons, List.mem_append]
      exact Or.inr (Or.inl path.leafMem))
  have less : leaf < root :=
    localBST.2.2.1 leaf path.leafMem
  have childLocated : childContext.Locates whole left := by
    constructor
    · simpa [childContext, Context.plug, Cursor.plug,
        Frame.left, Frame.plug] using located.1
    · exact (located.2.descendLeft localBST keyFits less).1
  rcases path.locateLeaf childLocated localBST.1 with
    ⟨terminal, terminalLocated, _⟩
  rcases delete_located_blackLeaf_complete legal terminalLocated
      (boundary := [])
      (by exact ⟨terminal.cursor, by simp⟩) with
    ⟨after, genericTrace, _, _, _, _, afterRB, _, keysPerm⟩
  rcases path.deleteBelowRed rightShape legal located blackParent with
    ⟨explicitTrace⟩
  have afterEq := genericTrace.deterministic explicitTrace
  exact ⟨by simpa [afterEq] using afterRB,
    by simpa [afterEq] using keysPerm⟩

/-- Number of complete updates, recursive on the height index of
    `BlackLeftPrune`.  The zero branch has no path constructor; leaf has one
    insertion, and grow adds the complete Recolor program at height `h`. -/
def restoreUpdateCount : Nat → Nat
  | 0 => 0
  | 1 => 1
  | h + 2 => restoreUpdateCount (h + 1) + 2 * (2 ^ (h + 1) - 1)

theorem restoreUpdateCount_leaf : restoreUpdateCount 1 = 1 := rfl

theorem restoreUpdateCount_grow (h : Nat) :
    restoreUpdateCount (h + 2) =
      restoreUpdateCount (h + 1) + 2 * (2 ^ (h + 1) - 1) := rfl

/-- The recurrence in an additive form, avoiding truncated subtraction. -/
theorem restoreUpdateCount_add_closed (height : Nat) (positive : 0 < height) :
    restoreUpdateCount height + 2 * height + 1 = 2 ^ (height + 1) := by
  induction height with
  | zero => omega
  | succ n ih =>
      cases n with
      | zero => decide
      | succ h =>
          have previous := ih (by omega : 0 < h + 1)
          have powerPositive : 0 < 2 ^ (h + 1) :=
            Nat.pow_pos (by decide)
          have powerStep : 2 ^ (h + 2 + 1) = 2 * 2 ^ (h + 1 + 1) := by
            calc
              2 ^ (h + 2 + 1) = 2 ^ ((h + 1 + 1) + 1) := by congr 1
              _ = 2 ^ (h + 1 + 1) * 2 := Nat.pow_succ 2 (h + 1 + 1)
              _ = 2 * 2 ^ (h + 1 + 1) := Nat.mul_comm _ _
          rw [restoreUpdateCount_grow]
          omega

/-- Exact closed form on the inhabited height range of `BlackLeftPrune`. -/
theorem restoreUpdateCount_closed (height : Nat) (positive : 0 < height) :
    restoreUpdateCount height = 2 ^ (height + 1) - 2 * height - 1 := by
  have additive := restoreUpdateCount_add_closed height positive
  omega

/-- Only temporary Recolor insertions count as auxiliary creation events.
    The leaf insertion restores the deleted genuine node and contributes zero. -/
def restoreAuxCreationCount : Nat → Nat
  | 0 => 0
  | 1 => 0
  | h + 2 => restoreAuxCreationCount (h + 1) + (2 ^ (h + 1) - 1)

theorem restoreAuxCreationCount_leaf : restoreAuxCreationCount 1 = 0 := rfl

theorem restoreAuxCreationCount_grow (h : Nat) :
    restoreAuxCreationCount (h + 2) =
      restoreAuxCreationCount (h + 1) + (2 ^ (h + 1) - 1) := rfl

theorem restoreAuxCreationCount_add_closed (height : Nat)
    (positive : 0 < height) :
    restoreAuxCreationCount height + height + 1 = 2 ^ height := by
  induction height with
  | zero => omega
  | succ n ih =>
      cases n with
      | zero => decide
      | succ h =>
          have previous := ih (by omega : 0 < h + 1)
          have powerPositive : 0 < 2 ^ (h + 1) :=
            Nat.pow_pos (by decide)
          have powerStep : 2 ^ (h + 2) = 2 * 2 ^ (h + 1) := by
            calc
              2 ^ (h + 2) = 2 ^ ((h + 1) + 1) := by congr 1
              _ = 2 ^ (h + 1) * 2 := Nat.pow_succ 2 (h + 1)
              _ = 2 * 2 ^ (h + 1) := Nat.mul_comm _ _
          rw [restoreAuxCreationCount_grow]
          omega

theorem restoreAuxCreationCount_closed (height : Nat)
    (positive : 0 < height) :
    restoreAuxCreationCount height = 2 ^ height - height - 1 := by
  have additive := restoreAuxCreationCount_add_closed height positive
  omega

/-- Each temporary auxiliary insertion has one matching deletion; the
    remaining update is the restored genuine leaf. -/
theorem restoreUpdateCount_eq_one_add_twice_aux (height : Nat)
    (positive : 0 < height) :
    restoreUpdateCount height =
      1 + 2 * restoreAuxCreationCount height := by
  have updates := restoreUpdateCount_add_closed height positive
  have aux := restoreAuxCreationCount_add_closed height positive
  have powerStep : 2 ^ (height + 1) = 2 * 2 ^ height := by
    rw [Nat.pow_succ]
    omega
  omega

theorem BlackLeftPrune.restore_result_nodeCount
    {height : Nat} {original pruned whole : Tree}
    {context : Context} {leaf : Rat}
    (path : BlackLeftPrune height original leaf pruned)
    (located : context.Locates whole pruned) :
    (context.plug (original.recolor .red)).nodeCount =
      whole.nodeCount + 1 := by
  rw [Context.plug_recolor_nodeCount, located.1]
  exact Context.plug_nodeCount_add_one context path.count

/-- A grow-level Recolor starts and finishes with the same number of real
    nodes. Its temporary insertions are deleted before the next level. -/
theorem BlackLeftPrune.grow_recolor_boundary_nodeCount_eq
    {height : Nat} {root leaf : Rat}
    {left right prunedLeft whole : Tree} {context : Context}
    (leftPrune : BlackLeftPrune (height + 1) left leaf prunedLeft)
    (rightShape : IsE (height + 1) right)
    (located : context.Locates whole
      (.node .black root prunedLeft (right.recolor .red)))
    (childLocated :
      ({ cursor := Frame.left .black root (right.recolor .red) ::
          context.cursor
         interval := context.interval.leftOf root } : Context).Locates
        whole prunedLeft) :
    (({ cursor := Frame.left .black root (right.recolor .red) ::
          context.cursor
        interval := context.interval.leftOf root } : Context).plug
      (left.recolor .red)).nodeCount =
      (context.plug
        ((Tree.node .black root left right).recolor .red)).nodeCount := by
  have lowerCount := leftPrune.restore_result_nodeCount childLocated
  have finalCount :=
    BlackLeftPrune.restore_result_nodeCount
      (BlackLeftPrune.grow (root := root) leftPrune rightShape) located
  omega

/-- The peak recurrence follows the actual leaf insertion and bottom-up
    concatenation of Recolor blocks. -/
inductive RestorePeakRecurrence :
    {height : Nat} → {original pruned : Tree} → {leaf : Rat} →
      BlackLeftPrune height original leaf pruned →
      Tree → Context → Nat → Prop where
  | leaf (key : Rat) (whole : Tree) (context : Context)
      (count :
        (context.plug (.node .red key .nil .nil)).nodeCount =
          whole.nodeCount + 1) :
      RestorePeakRecurrence (.leaf key) whole context
        (context.plug (.node .red key .nil .nil)).nodeCount
  | grow {height : Nat} {root leaf : Rat}
      {left right prunedLeft whole : Tree} {context : Context}
      {lowerPeak : Nat}
      (leftPrune : BlackLeftPrune (height + 1) left leaf prunedLeft)
      (rightShape : IsE (height + 1) right)
      (lower : RestorePeakRecurrence leftPrune whole
        { cursor := Frame.left .black root (right.recolor .red) ::
            context.cursor
          interval := context.interval.leftOf root } lowerPeak) :
      RestorePeakRecurrence (.grow leftPrune rightShape) whole context
        (max lowerPeak
          (whole.nodeCount + 1 + (2 ^ (height + 1) - 1)))

/-- Numerical live-batch recurrence along the actual prune path. -/
inductive RestoreAuxLiveRecurrence :
    {height : Nat} → {original pruned : Tree} → {leaf : Rat} →
      BlackLeftPrune height original leaf pruned → Nat → Prop where
  | leaf (key : Rat) : RestoreAuxLiveRecurrence (.leaf key) 0
  | grow {height : Nat} {root leaf : Rat}
      {left right prunedLeft : Tree} {lowerPeak : Nat}
      (leftPrune : BlackLeftPrune (height + 1) left leaf prunedLeft)
      (rightShape : IsE (height + 1) right)
      (lower : RestoreAuxLiveRecurrence leftPrune lowerPeak) :
      RestoreAuxLiveRecurrence (.grow (root := root) leftPrune rightShape)
        (max lowerPeak (2 ^ (height + 1) - 1))

theorem RestorePeakRecurrence.leaf_peak
    {key : Rat} {whole : Tree} {context : Context} {peak : Nat}
    (cert : RestorePeakRecurrence (.leaf key) whole context peak) :
    peak = (context.plug (.node .red key .nil .nil)).nodeCount := by
  cases cert
  rfl

theorem RestorePeakRecurrence.grow_peak
    {height : Nat} {root leaf : Rat}
    {left right prunedLeft whole : Tree} {context : Context}
    {peak : Nat}
    {leftPrune : BlackLeftPrune (height + 1) left leaf prunedLeft}
    {rightShape : IsE (height + 1) right}
    (cert : RestorePeakRecurrence
      (BlackLeftPrune.grow (root := root) leftPrune rightShape)
      whole context peak) :
    ∃ lowerPeak,
      peak = max lowerPeak
        (whole.nodeCount + 1 + (2 ^ (height + 1) - 1)) := by
  cases cert with
  | grow _ _ lower => exact ⟨_, rfl⟩

/-- The child of a grow node has height `h + 1`; its largest Recolor
    overhead is bounded by the current node's height-`h + 1` overhead. -/
theorem restorePeak_lower_le_current (whole : Tree) (h lowerPeak : Nat)
    (lowerExact : lowerPeak =
      whole.nodeCount + 1 + (2 ^ h - 1)) :
    lowerPeak ≤ whole.nodeCount + 1 + (2 ^ (h + 1) - 1) := by
  have powerStep : 2 ^ h ≤ 2 ^ (h + 1) := by
    rw [Nat.pow_succ]
    omega
  omega

theorem restoreAuxLive_lower_le_current (h lowerPeak : Nat)
    (lowerExact : lowerPeak = 2 ^ h - 1) :
    lowerPeak ≤ 2 ^ (h + 1) - 1 := by
  have powerStep : 2 ^ h ≤ 2 ^ (h + 1) := by
    rw [Nat.pow_succ]
    omega
  have positive : 0 < 2 ^ h := Nat.pow_pos (by decide)
  omega

/-- The existing restore sequence with its exact program length retained. -/
structure RestoreBelowBlackParentWitness
    {height : Nat} {original pruned : Tree} {leaf : Rat}
    (path : BlackLeftPrune height original leaf pruned)
    (whole : Tree) (context : Context) where
  program : List Operation
  run : GenuineRun program whole
    (context.plug (original.recolor .red))
  finalRB : RBTree (context.plug (original.recolor .red))
  programLength : program.length = restoreUpdateCount height
  auxCreationCount : Nat
  auxCreationExact : auxCreationCount = restoreAuxCreationCount height
  insertCountExact : programInsertCount program = 1 + auxCreationCount
  deleteCountExact : programDeleteCount program = auxCreationCount
  auxLivePeak : Nat
  auxLiveCert : AuxiliaryLivePeak run auxLivePeak
  auxLiveRecurrence : RestoreAuxLiveRecurrence path auxLivePeak
  auxLiveClosed : auxLivePeak = 2 ^ (height - 1) - 1
  peak : Nat
  peakCert : BoundaryPeak run peak
  peakRecurrence : RestorePeakRecurrence path whole context peak
  peakClosed : peak =
    whole.nodeCount + 1 + (2 ^ (height - 1) - 1)

theorem RestoreBelowBlackParentWitness.leaf_peak_exact
    {key : Rat} {whole : Tree} {context : Context}
    (w : RestoreBelowBlackParentWitness
      (BlackLeftPrune.leaf key) whole context) :
    w.peak = (context.plug (.node .red key .nil .nil)).nodeCount :=
  w.peakRecurrence.leaf_peak

theorem RestoreBelowBlackParentWitness.grow_peak_exact
    {height : Nat} {root leaf : Rat}
    {left right prunedLeft whole : Tree} {context : Context}
    {leftPrune : BlackLeftPrune (height + 1) left leaf prunedLeft}
    {rightShape : IsE (height + 1) right}
    (w : RestoreBelowBlackParentWitness
      (BlackLeftPrune.grow (root := root) leftPrune rightShape)
      whole context) :
    w.peak = whole.nodeCount + 1 +
      (2 ^ (height + 1) - 1) := by
  simpa only [show height + 2 - 1 = height + 1 by omega] using
    w.peakClosed

theorem RestoreBelowBlackParentWitness.peak_le_next
    {height : Nat} {original pruned whole : Tree}
    {context : Context} {leaf : Rat}
    {path : BlackLeftPrune (height + 1) original leaf pruned}
    (w : RestoreBelowBlackParentWitness path whole context) :
    w.peak ≤ whole.nodeCount + 1 + (2 ^ (height + 1) - 1) := by
  have exact : w.peak = whole.nodeCount + 1 + (2 ^ height - 1) := by
    simpa using w.peakClosed
  exact restorePeak_lower_le_current whole height w.peak exact

theorem RestoreBelowBlackParentWitness.peak_eq_final_add
    {height : Nat} {original pruned whole : Tree}
    {context : Context} {leaf : Rat}
    {path : BlackLeftPrune height original leaf pruned}
    (w : RestoreBelowBlackParentWitness path whole context)
    (located : context.Locates whole pruned) :
    w.peak =
      (context.plug (original.recolor .red)).nodeCount +
        (2 ^ (height - 1) - 1) := by
  rw [w.peakClosed, path.restore_result_nodeCount located]

/-- Restore one pruned all-black left spine below a black parent.  The leaf
    insertion is followed by manuscript-order recolors, from the bottom up.
    Each recolor is the existing A/B + DeleteAux construction. -/
theorem BlackLeftPrune.restoreBelowBlackParent_quantitative
    {height : Nat} {original pruned whole : Tree}
    {context : Context} {leaf : Rat}
    (path : BlackLeftPrune height original leaf pruned)
    (originalBST : BST original)
    (originalFits : Fits context.interval original)
    (legal : RBTree whole)
    (located : context.Locates whole pruned)
    (blackParent : HasBlackParentContext context)
    (fresh : leaf ∉ whole.keys) :
    Nonempty (RestoreBelowBlackParentWitness path whole context) := by
  induction path generalizing whole context with
  | leaf key =>
      rcases blackParent with ⟨frame, outer, cursorEq, frameBlack⟩
      have keyFits : context.interval.Contains key :=
        originalFits key (by simp [Tree.keys])
      cases frame with
      | mk side color parentKey sibling =>
          cases color with
          | red => cases frameBlack
          | black =>
              have cursorBlack :
                  context.cursor =
                    (⟨side, .black, parentKey, sibling⟩ : Frame) ::
                      outer := cursorEq
              rcases insert_nil_blackParent_exact legal located
                  cursorBlack keyFits fresh with ⟨trace⟩
              let restored := context.plug
                (.node .red key .nil .nil)
              have run : GenuineRun [.insert key] whole restored :=
                .cons ⟨trace⟩ (.nil restored)
              exact ⟨{
                program := [.insert key]
                run := by simpa [restored, Tree.recolor] using run
                finalRB := by simpa [restored, Tree.recolor] using
                  trace.preservesRBTree legal
                programLength := by
                  simp [restoreUpdateCount]
                auxCreationCount := 0
                auxCreationExact := rfl
                insertCountExact := rfl
                deleteCountExact := rfl
                auxLivePeak := 0
                auxLiveCert := by
                  simpa [restored, Tree.recolor] using
                    (AuxiliaryLivePeak.genuineInsert
                      (show Insert whole key restored from ⟨trace⟩))
                auxLiveRecurrence := .leaf key
                auxLiveClosed := by simp
                peak := restored.nodeCount
                peakCert := by
                  simpa [restored, Tree.recolor] using
                    BoundaryPeak.single_insert
                      (show Insert whole key restored from ⟨trace⟩)
                peakRecurrence := by
                  simpa [restored, Tree.recolor] using
                    (RestorePeakRecurrence.leaf key whole context
                      (by simpa [restored, Tree.recolor] using
                        ((BlackLeftPrune.leaf key).restore_result_nodeCount
                          located)))
                peakClosed := by
                  have finalCount :=
                    (BlackLeftPrune.leaf key).restore_result_nodeCount
                      located
                  simpa [restored, Tree.recolor] using finalCount
              }⟩
  | @grow h root leaf left right prunedLeft leftPrune rightShape ih =>
      let childContext : Context :=
        { cursor :=
            Frame.left .black root (right.recolor .red) ::
              context.cursor
          interval := context.interval.leftOf root }
      have currentBST := located.localBST legal.1.1
      have leafFits : context.interval.Contains leaf :=
        originalFits leaf (by
          simp only [Tree.keys, List.mem_cons, List.mem_append]
          exact Or.inr (Or.inl leftPrune.leafMem))
      have less : leaf < root :=
        originalBST.2.2.1 leaf leftPrune.leafMem
      have childLocated : childContext.Locates whole prunedLeft := by
        constructor
        · simpa [childContext, Context.plug, Cursor.plug,
            Frame.left, Frame.plug] using located.1
        · exact (located.2.descendLeft currentBST leafFits less).1
      have childOriginalFits : Fits childContext.interval left := by
        intro key member
        have inInterval : context.interval.Contains key :=
          originalFits key (by
            simp only [Tree.keys, List.mem_cons, List.mem_append]
            exact Or.inr (Or.inl member))
        exact ⟨inInterval.1, originalBST.2.2.1 key member⟩
      have childBlackParent : HasBlackParentContext childContext :=
        ⟨Frame.left .black root (right.recolor .red),
          context.cursor, rfl, rfl⟩
      rcases ih originalBST.1 childOriginalFits legal childLocated
          childBlackParent fresh with ⟨lower⟩
      let middle := childContext.plug (left.recolor .red)
      have middleLocated :
          context.Locates middle
            (.node .black root
              (left.recolor .red) (right.recolor .red)) := by
        constructor
        · simp [middle, childContext, Context.plug, Cursor.plug,
            Frame.left, Frame.plug]
        · apply located.2.replace
          intro key member
          apply originalFits key
          simpa [Tree.keys, Tree.recolor_keys] using member
      have middleRB : RBTree middle := by
        simpa [middle] using lower.finalRB
      rcases recolor_black_pair_exact_quantitative
          leftPrune.originalShape rightShape middleRB middleLocated
          (Or.inr blackParent) with ⟨witness⟩
      have endpointEq :
          context.plug
            (.node (if context.cursor.isEmpty then .black else .red)
              root left right) =
            context.plug
              ((Tree.node .black root left right).recolor .red) := by
        rcases blackParent with ⟨frame, outer, cursorEq, _⟩
        simp [Tree.recolor, cursorEq]
      have combined :=
        GenuineRun.append lower.run witness.toGenuineRun
      have middleCount : middle.nodeCount = whole.nodeCount + 1 := by
        simpa [middle] using
          leftPrune.restore_result_nodeCount childLocated
      have combinedPeak :
          BoundaryPeak combined
            (max lower.peak
              (whole.nodeCount + 1 + (2 ^ (h + 1) - 1))) := by
        have cert := BoundaryPeak.append lower.peakCert
          witness.boundaryPeak_exact
        simpa [middleCount] using cert
      have lowerExact : lower.peak =
          whole.nodeCount + 1 + (2 ^ h - 1) := by
        simpa using lower.peakClosed
      have lowerDominated : lower.peak ≤
          whole.nodeCount + 1 + (2 ^ (h + 1) - 1) :=
        restorePeak_lower_le_current whole h lower.peak lowerExact
      have lowerLiveDominated : lower.auxLivePeak ≤
          2 ^ (h + 1) - 1 := by
        have lowerLive : lower.auxLivePeak = 2 ^ h - 1 := by
          simpa only [show h + 1 - 1 = h by omega] using
            lower.auxLiveClosed
        have powerStep : 2 ^ h ≤ 2 ^ (h + 1) := by
          rw [Nat.pow_succ]
          omega
        have positive : 0 < 2 ^ h := Nat.pow_pos (by decide)
        omega
      have combinedLive :=
        AuxiliaryLivePeak.append lower.auxLiveCert
          witness.auxLivePeak_exact
      exact ⟨{
        program := lower.program ++ witness.program
        run := by
          rw [← endpointEq]
          simpa [middle] using combined
        finalRB := by
          rw [← endpointEq]
          exact witness.finalRB
        programLength := by
          calc
            (lower.program ++ witness.program).length =
                lower.program.length + witness.program.length := by simp
            _ = restoreUpdateCount (h + 1) +
                  2 * (2 ^ (h + 1) - 1) := by
                    rw [lower.programLength, witness.programLength]
            _ = restoreUpdateCount (h + 2) := rfl
        auxCreationCount := lower.auxCreationCount +
          witness.auxCreationCount
        auxCreationExact := by
          rw [lower.auxCreationExact, witness.auxCreationCount_exact]
          rfl
        insertCountExact := by
          rw [programInsertCount_append, lower.insertCountExact,
            witness.programInsertCount_exact]
          omega
        deleteCountExact := by
          rw [programDeleteCount_append, lower.deleteCountExact,
            witness.programDeleteCount_exact]
        auxLivePeak := max lower.auxLivePeak (2 ^ (h + 1) - 1)
        auxLiveCert := by
          exact AuxiliaryLivePeak.transport_finish
            (secondRun := by
              rw [← endpointEq]
              simpa [middle] using combined)
            endpointEq combinedLive
        auxLiveRecurrence := .grow leftPrune rightShape
          lower.auxLiveRecurrence
        auxLiveClosed := by
          simpa only [show h + 2 - 1 = h + 1 by omega,
            Nat.max_eq_right lowerLiveDominated]
        peak := max lower.peak
          (whole.nodeCount + 1 + (2 ^ (h + 1) - 1))
        peakCert := by
          exact BoundaryPeak.transport_finish
            (secondRun := by
              rw [← endpointEq]
              simpa [middle] using combined)
            endpointEq combinedPeak
        peakRecurrence := by
          simpa [childContext] using
            (RestorePeakRecurrence.grow leftPrune rightShape
              lower.peakRecurrence)
        peakClosed := by
          simpa only [show h + 2 - 1 = h + 1 by omega,
            Nat.max_eq_right lowerDominated]
      }⟩

/-- The original restore API is the projection of its quantitative companion. -/
theorem BlackLeftPrune.restoreBelowBlackParent
    {height : Nat} {original pruned whole : Tree}
    {context : Context} {leaf : Rat}
    (path : BlackLeftPrune height original leaf pruned)
    (originalBST : BST original)
    (originalFits : Fits context.interval original)
    (legal : RBTree whole)
    (located : context.Locates whole pruned)
    (blackParent : HasBlackParentContext context)
    (fresh : leaf ∉ whole.keys) :
    ∃ program : List Operation,
      GenuineRun program whole
        (context.plug (original.recolor .red)) ∧
      RBTree (context.plug (original.recolor .red)) := by
  rcases path.restoreBelowBlackParent_quantitative originalBST originalFits
      legal located blackParent fresh with ⟨witness⟩
  exact ⟨witness.program, witness.run, witness.finalRB⟩

/-- A prune/restore result retaining the selected smaller tree, the complete
    restore program, and its exact number of complete updates. -/
inductive PruneRestorePeakRecurrence
    (target smaller : Tree) (program : List Operation) : Nat → Prop where
  | redLeaf {key : Rat}
      (insertion : Insert smaller key target)
      (programEq : program = [.insert key]) :
      PruneRestorePeakRecurrence target smaller program
        target.nodeCount
  | recolor {height : Nat} {middle : Tree}
      {lowerProgram topProgram : List Operation} {lowerPeak : Nat}
      (lowerRun : GenuineRun lowerProgram smaller middle)
      (lowerCert : BoundaryPeak lowerRun lowerPeak)
      (topRun : GenuineRun topProgram middle target)
      (topCert : BoundaryPeak topRun
        (middle.nodeCount + (2 ^ (height + 1) - 1)))
      (middleCount : middle.nodeCount = target.nodeCount)
      (programEq : program = lowerProgram ++ topProgram) :
      PruneRestorePeakRecurrence target smaller program
        (max lowerPeak
          (target.nodeCount + (2 ^ (height + 1) - 1)))

structure PruneRestoreQuantitativeWitness
    (target : Tree) (deletedKey : Rat) (restoreCount : Nat) where
  smaller : Tree
  deletion : DeleteTrace target deletedKey smaller
  smallerRB : RBTree smaller
  count : smaller.nodeCount + 1 = target.nodeCount
  program : List Operation
  run : GenuineRun program smaller target
  finalRB : RBTree target
  programLength : program.length = restoreCount
  auxCreationCount : Nat
  updateAuxRelation : program.length = 1 + 2 * auxCreationCount
  insertCountExact : programInsertCount program = 1 + auxCreationCount
  deleteCountExact : programDeleteCount program = auxCreationCount
  auxLivePeak : Nat
  auxLiveCert : AuxiliaryLivePeak run auxLivePeak
  peak : Nat
  peakCert : BoundaryPeak run peak
  peakRecurrence : PruneRestorePeakRecurrence target smaller program peak

/-- The red-leaf restore is exactly its single insertion. -/
theorem redLeaf_prune_restore_peak_live_located
    {target : Tree} {context : Context} {key : Rat}
    (legal : RBTree target)
    (located : context.Locates target (.node .red key .nil .nil)) :
    Nonempty {w : PruneRestoreQuantitativeWitness target key 1 //
      w.peak = target.nodeCount ∧ w.auxLivePeak = 0 ∧
      w.smaller = context.plug .nil} := by
  rcases redLeaf_prune_restore_located legal located with
    ⟨smaller, smallerEq, ⟨deleted⟩, smallerRB, count, ⟨inserted⟩⟩
  exact ⟨⟨{
    smaller := smaller
    deletion := deleted
    smallerRB := smallerRB
    count := count
    program := [.insert key]
    run := .cons ⟨inserted⟩ (.nil target)
    finalRB := legal
    programLength := rfl
    auxCreationCount := 0
    updateAuxRelation := rfl
    insertCountExact := rfl
    deleteCountExact := rfl
    auxLivePeak := 0
    auxLiveCert := .genuineInsert ⟨inserted⟩
    peak := target.nodeCount
    peakCert := BoundaryPeak.single_insert ⟨inserted⟩
    peakRecurrence := .redLeaf ⟨inserted⟩ rfl
  }, ⟨rfl, rfl, smallerEq⟩⟩⟩

theorem redLeaf_prune_restore_peak_live
    {target : Tree} {context : Context} {key : Rat}
    (legal : RBTree target)
    (located : context.Locates target (.node .red key .nil .nil)) :
    Nonempty {w : PruneRestoreQuantitativeWitness target key 1 //
      w.peak = target.nodeCount ∧ w.auxLivePeak = 0} := by
  rcases redLeaf_prune_restore_peak_live_located legal located with ⟨w⟩
  exact ⟨⟨w.1, w.2.1, w.2.2.1⟩⟩

theorem redLeaf_prune_restore_peak
    {target : Tree} {context : Context} {key : Rat}
    (legal : RBTree target)
    (located : context.Locates target (.node .red key .nil .nil)) :
    Nonempty {w : PruneRestoreQuantitativeWitness target key 1 //
      w.peak = target.nodeCount} := by
  rcases redLeaf_prune_restore_peak_live legal located with ⟨w⟩
  exact ⟨⟨w.1, w.2.1⟩⟩

theorem redLeaf_prune_restore_quantitative
    {target : Tree} {context : Context} {key : Rat}
    (legal : RBTree target)
    (located : context.Locates target (.node .red key .nil .nil)) :
    Nonempty (PruneRestoreQuantitativeWitness target key 1) := by
  rcases redLeaf_prune_restore_peak legal located with ⟨w⟩
  exact ⟨w.1⟩

/-- Complete deepest-red prune/restore at a localized red top.  The initial
    prune is one real black-leaf deletion; restoration inserts that exact key
    once and then applies the already-proved recolor construction bottom-up. -/
theorem BlackLeftPrune.redTop_prune_restore_peak_live_located
    {height : Nat} {left right pruned target : Tree}
    {context : Context} {root leaf : Rat}
    (path : BlackLeftPrune (height + 1) left leaf pruned)
    (rightShape : IsE (height + 1) right)
    (legal : RBTree target)
    (located : context.Locates target (.node .red root left right)) :
    Nonempty {w : PruneRestoreQuantitativeWitness target leaf
        (restoreUpdateCount (height + 1) +
          2 * (2 ^ (height + 1) - 1)) //
      (∃ lowerPeak,
        w.peak = max lowerPeak
          (target.nodeCount + (2 ^ (height + 1) - 1))) ∧
      w.peak = target.nodeCount + (2 ^ (height + 1) - 1) ∧
      w.auxLivePeak = 2 ^ (height + 1) - 1 ∧
      w.smaller = context.plug
        (.node .black root pruned (right.recolor .red))} := by
  let smallerLocal := Tree.node .black root pruned
    (right.recolor .red)
  let smaller := context.plug smallerLocal
  have blackParent := locatedRed_hasBlackParent legal located
  rcases path.deleteBelowRed rightShape legal located blackParent with
    ⟨deleteTrace⟩
  obtain ⟨smallerRB, keysPerm⟩ :=
    path.deleteBelowRed_correct rightShape legal located blackParent
  have count : smaller.nodeCount + 1 = target.nodeCount := by
    have lengthEq := keysPerm.length_eq
    simp only [List.length_cons] at lengthEq
    rw [Tree.keys_length_eq_nodeCount,
      Tree.keys_length_eq_nodeCount] at lengthEq
    change (context.plug
      (.node .black root pruned (right.recolor .red))).nodeCount +
        1 = target.nodeCount
    omega
  have fresh : leaf ∉ smaller.keys := by
    have targetNodup := BST.keys_nodup legal.1.1
    have prunedNodup : (leaf :: smaller.keys).Nodup :=
      keysPerm.nodup_iff.mp targetNodup
    exact (List.nodup_cons.mp prunedNodup).1
  have smallerLocated : context.Locates smaller smallerLocal := by
    refine ⟨rfl, located.2.replace ?_⟩
    intro key member
    apply located.fits key
    simp only [smallerLocal, Tree.keys, Tree.recolor_keys,
      List.mem_cons, List.mem_append] at member ⊢
    rcases member with equal | inLeft | inRight
    · exact Or.inl equal
    · exact Or.inr (Or.inl
        (path.prunedKeysSubset key inLeft))
    · exact Or.inr (Or.inr inRight)
  let childContext : Context :=
    { cursor := Frame.left .black root (right.recolor .red) ::
        context.cursor
      interval := context.interval.leftOf root }
  have localBST := smallerLocated.localBST smallerRB.1.1
  have targetBST := located.localBST legal.1.1
  have leafFits : context.interval.Contains leaf :=
    located.fits leaf (by
      simp only [Tree.keys, List.mem_cons, List.mem_append]
      exact Or.inr (Or.inl path.leafMem))
  have less : leaf < root :=
    targetBST.2.2.1 leaf path.leafMem
  have childLocated : childContext.Locates smaller pruned := by
    constructor
    · simpa [childContext, Context.plug, Cursor.plug,
        Frame.left, Frame.plug, smallerLocal] using smallerLocated.1
    · exact (smallerLocated.2.descendLeft localBST
        leafFits less).1
  have childOriginalFits : Fits childContext.interval left := by
    intro key member
    have inInterval : context.interval.Contains key :=
      located.fits key (by
        simp only [Tree.keys, List.mem_cons, List.mem_append]
        exact Or.inr (Or.inl member))
    exact ⟨inInterval.1, targetBST.2.2.1 key member⟩
  have childParent : HasBlackParentContext childContext :=
    ⟨Frame.left .black root (right.recolor .red),
      context.cursor, rfl, rfl⟩
  rcases path.restoreBelowBlackParent_quantitative targetBST.1 childOriginalFits
      smallerRB childLocated childParent fresh with
    ⟨lower⟩
  have middleRB : RBTree (childContext.plug (left.recolor .red)) :=
    lower.finalRB
  let middle := childContext.plug (left.recolor .red)
  have middleLocated : context.Locates middle
      (.node .black root
        (left.recolor .red) (right.recolor .red)) := by
    constructor
    · simp [middle, childContext, Context.plug, Cursor.plug,
        Frame.left, Frame.plug]
    · apply located.2.replace
      intro key member
      apply located.fits key
      simpa [Tree.keys, Tree.recolor_keys] using member
  rcases recolor_black_pair_exact_quantitative path.originalShape rightShape
      middleRB middleLocated (Or.inr blackParent) with
    ⟨top⟩
  have endpointEq :
      context.plug
        (.node (if context.cursor.isEmpty then .black else .red)
          root left right) = target := by
    rcases blackParent with ⟨frame, outer, cursorEq, _⟩
    simpa [cursorEq] using located.1.symm
  have fullRun := GenuineRun.append lower.run top.toGenuineRun
  rw [endpointEq] at fullRun
  have middleCount : middle.nodeCount = target.nodeCount := by
    have restoredCount := path.restore_result_nodeCount childLocated
    change middle.nodeCount = smaller.nodeCount + 1 at restoredCount
    omega
  have topRun : GenuineRun top.program middle target := by
    rw [← endpointEq]
    exact top.toGenuineRun
  have topPeak : BoundaryPeak topRun
      (middle.nodeCount + (2 ^ (height + 1) - 1)) := by
    exact BoundaryPeak.transport_finish endpointEq top.boundaryPeak_exact
  have lowerDominated : lower.peak ≤
      target.nodeCount + (2 ^ (height + 1) - 1) := by
    have lowerBound := lower.peak_le_next
    rw [count] at lowerBound
    exact lowerBound
  have lowerLiveExact : lower.auxLivePeak = 2 ^ height - 1 := by
    simpa only [show height + 1 - 1 = height by omega] using
      lower.auxLiveClosed
  have lowerLiveDominated : lower.auxLivePeak ≤
      2 ^ (height + 1) - 1 :=
    restoreAuxLive_lower_le_current height lower.auxLivePeak
      lowerLiveExact
  exact ⟨⟨{
    smaller := smaller
    deletion := by simpa [smaller, smallerLocal] using deleteTrace
    smallerRB := smallerRB
    count := count
    program := lower.program ++ top.program
    run := by simpa [middle, smaller, smallerLocal] using fullRun
    finalRB := legal
    programLength := by
      simp only [List.length_append, lower.programLength, top.programLength]
    auxCreationCount := lower.auxCreationCount + top.auxCreationCount
    updateAuxRelation := by
      have lowerRelation := restoreUpdateCount_eq_one_add_twice_aux
        (height + 1) (by omega)
      rw [← lower.auxCreationExact] at lowerRelation
      simp only [List.length_append, lower.programLength,
        top.programLength_eq_twice_aux]
      omega
    insertCountExact := by
      rw [programInsertCount_append, lower.insertCountExact,
        top.programInsertCount_exact]
      omega
    deleteCountExact := by
      rw [programDeleteCount_append, lower.deleteCountExact,
        top.programDeleteCount_exact]
    auxLivePeak := max lower.auxLivePeak (2 ^ (height + 1) - 1)
    auxLiveCert := by
      have cert := AuxiliaryLivePeak.append lower.auxLiveCert
        top.auxLivePeak_exact
      simpa [middle, smaller, smallerLocal] using
        (AuxiliaryLivePeak.transport_finish endpointEq cert)
    peak := max lower.peak
      (target.nodeCount + (2 ^ (height + 1) - 1))
    peakCert := by
      have cert := BoundaryPeak.append lower.peakCert topPeak
      simpa [middleCount] using cert
    peakRecurrence := .recolor lower.run lower.peakCert topRun
      topPeak middleCount rfl
  }, ⟨⟨lower.peak, rfl⟩,
    Nat.max_eq_right lowerDominated,
    Nat.max_eq_right lowerLiveDominated, rfl⟩⟩⟩

theorem BlackLeftPrune.redTop_prune_restore_peak_live
    {height : Nat} {left right pruned target : Tree}
    {context : Context} {root leaf : Rat}
    (path : BlackLeftPrune (height + 1) left leaf pruned)
    (rightShape : IsE (height + 1) right)
    (legal : RBTree target)
    (located : context.Locates target (.node .red root left right)) :
    Nonempty {w : PruneRestoreQuantitativeWitness target leaf
        (restoreUpdateCount (height + 1) +
          2 * (2 ^ (height + 1) - 1)) //
      (∃ lowerPeak,
        w.peak = max lowerPeak
          (target.nodeCount + (2 ^ (height + 1) - 1))) ∧
      w.peak = target.nodeCount + (2 ^ (height + 1) - 1) ∧
      w.auxLivePeak = 2 ^ (height + 1) - 1} := by
  rcases path.redTop_prune_restore_peak_live_located rightShape legal located
    with ⟨w⟩
  exact ⟨⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1⟩⟩

theorem BlackLeftPrune.redTop_prune_restore_peak
    {height : Nat} {left right pruned target : Tree}
    {context : Context} {root leaf : Rat}
    (path : BlackLeftPrune (height + 1) left leaf pruned)
    (rightShape : IsE (height + 1) right)
    (legal : RBTree target)
    (located : context.Locates target (.node .red root left right)) :
    Nonempty {w : PruneRestoreQuantitativeWitness target leaf
        (restoreUpdateCount (height + 1) +
          2 * (2 ^ (height + 1) - 1)) //
      (∃ lowerPeak,
        w.peak = max lowerPeak
          (target.nodeCount + (2 ^ (height + 1) - 1))) ∧
      w.peak = target.nodeCount + (2 ^ (height + 1) - 1)} := by
  rcases path.redTop_prune_restore_peak_live rightShape legal located with ⟨w⟩
  exact ⟨⟨w.1, w.2.1, w.2.2.1⟩⟩

theorem BlackLeftPrune.redTop_prune_restore_quantitative
    {height : Nat} {left right pruned target : Tree}
    {context : Context} {root leaf : Rat}
    (path : BlackLeftPrune (height + 1) left leaf pruned)
    (rightShape : IsE (height + 1) right)
    (legal : RBTree target)
    (located : context.Locates target (.node .red root left right)) :
    Nonempty (PruneRestoreQuantitativeWitness target leaf
      (restoreUpdateCount (height + 1) +
        2 * (2 ^ (height + 1) - 1))) := by
  rcases path.redTop_prune_restore_peak rightShape legal located with ⟨w⟩
  exact ⟨w.1⟩

/-- The original localized red-top API is a projection of its companion. -/
theorem BlackLeftPrune.redTop_prune_restore
    {height : Nat} {left right pruned target : Tree}
    {context : Context} {root leaf : Rat}
    (path : BlackLeftPrune (height + 1) left leaf pruned)
    (rightShape : IsE (height + 1) right)
    (legal : RBTree target)
    (located : context.Locates target (.node .red root left right)) :
    ∃ smaller : Tree,
      Nonempty (DeleteTrace target leaf smaller) ∧
      RBTree smaller ∧
      smaller.nodeCount + 1 = target.nodeCount ∧
      ∃ program : List Operation,
        GenuineRun program smaller target := by
  rcases path.redTop_prune_restore_quantitative rightShape legal located with
    ⟨witness⟩
  exact ⟨witness.smaller, ⟨witness.deletion⟩, witness.smallerRB,
    witness.count, witness.program, witness.run⟩

/-- Complete all-black-root case.  The same no-rotation left-spine deletion
    exits at the genuine global root; the last recolor keeps that root black. -/
theorem BlackLeftPrune.allBlackRoot_prune_restore_peak_live_located
    {height : Nat} {left right pruned : Tree}
    {root leaf : Rat}
    (path : BlackLeftPrune (height + 1) left leaf pruned)
    (rightShape : IsE (height + 1) right)
    (legal : RBTree (.node .black root left right)) :
    Nonempty {w : PruneRestoreQuantitativeWitness
        (.node .black root left right) leaf
        (restoreUpdateCount (height + 1) +
          2 * (2 ^ (height + 1) - 1)) //
      (∃ lowerPeak,
        w.peak = max lowerPeak
          ((Tree.node .black root left right).nodeCount +
            (2 ^ (height + 1) - 1))) ∧
      w.peak = (Tree.node .black root left right).nodeCount +
        (2 ^ (height + 1) - 1) ∧
      w.auxLivePeak = 2 ^ (height + 1) - 1 ∧
      w.smaller = .node .black root pruned (right.recolor .red)} := by
  let wholePath : BlackLeftPrune (height + 2)
      (.node .black root left right) leaf
      (.node .black root pruned (right.recolor .red)) :=
    .grow path rightShape
  let smaller := Tree.node .black root pruned
    (right.recolor .red)
  have ordered := legal.1.1
  rcases wholePath.deleteAtRoot ordered with ⟨deleteTrace⟩
  have smallerRB := wholePath.prunedRBAtRoot ordered
  have count : smaller.nodeCount + 1 =
      (Tree.node .black root left right).nodeCount := by
    simpa [smaller] using wholePath.count.symm
  have fresh : leaf ∉ smaller.keys := by
    simpa [smaller] using wholePath.prunedKeyNotMem ordered
  let context : Context :=
    { cursor := []
      interval := .unbounded }
  let childContext : Context :=
    { cursor := [Frame.left .black root
        (right.recolor .red)]
      interval := context.interval.leftOf root }
  have smallerLocated : context.Locates smaller smaller := by
    exact ⟨rfl, Cursor.FitsAt.root (Fits.unbounded smaller)⟩
  have childLocated : childContext.Locates smaller pruned := by
    constructor
    · rfl
    · have keyFits : context.interval.Contains leaf :=
        ⟨trivial, trivial⟩
      have less : leaf < root :=
        ordered.2.2.1 leaf path.leafMem
      exact (smallerLocated.2.descendLeft smallerRB.1.1
        keyFits less).1
  have originalFits : Fits childContext.interval left := by
    intro key member
    exact ⟨trivial, ordered.2.2.1 key member⟩
  have childParent : HasBlackParentContext childContext :=
    ⟨Frame.left .black root (right.recolor .red),
      [], rfl, rfl⟩
  rcases path.restoreBelowBlackParent_quantitative ordered.1 originalFits
      smallerRB childLocated childParent fresh with
    ⟨lower⟩
  have middleRB : RBTree (childContext.plug (left.recolor .red)) :=
    lower.finalRB
  let middle := childContext.plug (left.recolor .red)
  have middleLocated : context.Locates middle
      (.node .black root
        (left.recolor .red) (right.recolor .red)) := by
    constructor
    · rfl
    · exact Cursor.FitsAt.root (Fits.unbounded _)
  rcases recolor_black_pair_exact_quantitative path.originalShape rightShape
      middleRB middleLocated (Or.inl rfl) with
    ⟨top⟩
  have fullRun := GenuineRun.append lower.run top.toGenuineRun
  have middleCount : middle.nodeCount =
      (Tree.node .black root left right).nodeCount := by
    have restoredCount := path.restore_result_nodeCount childLocated
    change middle.nodeCount = smaller.nodeCount + 1 at restoredCount
    omega
  have topRun : GenuineRun top.program middle
      (.node .black root left right) := by
    simpa [middle, context, Context.plug, Cursor.plug] using
      top.toGenuineRun
  have topPeak : BoundaryPeak topRun
      (middle.nodeCount + (2 ^ (height + 1) - 1)) := by
    simpa [middle, context, Context.plug, Cursor.plug] using
      top.boundaryPeak_exact
  have lowerDominated : lower.peak ≤
      (Tree.node .black root left right).nodeCount +
        (2 ^ (height + 1) - 1) := by
    have lowerBound := lower.peak_le_next
    rw [count] at lowerBound
    exact lowerBound
  have lowerLiveExact : lower.auxLivePeak = 2 ^ height - 1 := by
    simpa only [show height + 1 - 1 = height by omega] using
      lower.auxLiveClosed
  have lowerLiveDominated : lower.auxLivePeak ≤
      2 ^ (height + 1) - 1 :=
    restoreAuxLive_lower_le_current height lower.auxLivePeak
      lowerLiveExact
  exact ⟨⟨{
    smaller := smaller
    deletion := by simpa [smaller] using deleteTrace
    smallerRB := smallerRB
    count := count
    program := lower.program ++ top.program
    run := by
      simpa [middle, context, childContext, smaller,
        Context.plug, Cursor.plug] using fullRun
    finalRB := legal
    programLength := by
      simp only [List.length_append, lower.programLength, top.programLength]
    auxCreationCount := lower.auxCreationCount + top.auxCreationCount
    updateAuxRelation := by
      have lowerRelation := restoreUpdateCount_eq_one_add_twice_aux
        (height + 1) (by omega)
      rw [← lower.auxCreationExact] at lowerRelation
      simp only [List.length_append, lower.programLength,
        top.programLength_eq_twice_aux]
      omega
    insertCountExact := by
      rw [programInsertCount_append, lower.insertCountExact,
        top.programInsertCount_exact]
      omega
    deleteCountExact := by
      rw [programDeleteCount_append, lower.deleteCountExact,
        top.programDeleteCount_exact]
    auxLivePeak := max lower.auxLivePeak (2 ^ (height + 1) - 1)
    auxLiveCert := by
      have cert := AuxiliaryLivePeak.append lower.auxLiveCert
        top.auxLivePeak_exact
      simpa [middle, context, childContext, smaller,
        Context.plug, Cursor.plug] using cert
    peak := max lower.peak
      ((Tree.node .black root left right).nodeCount +
        (2 ^ (height + 1) - 1))
    peakCert := by
      have cert := BoundaryPeak.append lower.peakCert topPeak
      rw [middleCount] at cert
      simpa [middle, context, childContext,
        Context.plug, Cursor.plug] using cert
    peakRecurrence := .recolor lower.run lower.peakCert topRun
      topPeak middleCount rfl
  }, ⟨⟨lower.peak, rfl⟩,
    Nat.max_eq_right lowerDominated,
    Nat.max_eq_right lowerLiveDominated, rfl⟩⟩⟩

theorem BlackLeftPrune.allBlackRoot_prune_restore_peak_live
    {height : Nat} {left right pruned : Tree}
    {root leaf : Rat}
    (path : BlackLeftPrune (height + 1) left leaf pruned)
    (rightShape : IsE (height + 1) right)
    (legal : RBTree (.node .black root left right)) :
    Nonempty {w : PruneRestoreQuantitativeWitness
        (.node .black root left right) leaf
        (restoreUpdateCount (height + 1) +
          2 * (2 ^ (height + 1) - 1)) //
      (∃ lowerPeak,
        w.peak = max lowerPeak
          ((Tree.node .black root left right).nodeCount +
            (2 ^ (height + 1) - 1))) ∧
      w.peak = (Tree.node .black root left right).nodeCount +
        (2 ^ (height + 1) - 1) ∧
      w.auxLivePeak = 2 ^ (height + 1) - 1} := by
  rcases path.allBlackRoot_prune_restore_peak_live_located rightShape legal
    with ⟨w⟩
  exact ⟨⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1⟩⟩

theorem BlackLeftPrune.allBlackRoot_prune_restore_peak
    {height : Nat} {left right pruned : Tree}
    {root leaf : Rat}
    (path : BlackLeftPrune (height + 1) left leaf pruned)
    (rightShape : IsE (height + 1) right)
    (legal : RBTree (.node .black root left right)) :
    Nonempty {w : PruneRestoreQuantitativeWitness
        (.node .black root left right) leaf
        (restoreUpdateCount (height + 1) +
          2 * (2 ^ (height + 1) - 1)) //
      (∃ lowerPeak,
        w.peak = max lowerPeak
          ((Tree.node .black root left right).nodeCount +
            (2 ^ (height + 1) - 1))) ∧
      w.peak = (Tree.node .black root left right).nodeCount +
        (2 ^ (height + 1) - 1)} := by
  rcases path.allBlackRoot_prune_restore_peak_live rightShape legal with ⟨w⟩
  exact ⟨⟨w.1, w.2.1, w.2.2.1⟩⟩

theorem BlackLeftPrune.allBlackRoot_prune_restore_quantitative
    {height : Nat} {left right pruned : Tree}
    {root leaf : Rat}
    (path : BlackLeftPrune (height + 1) left leaf pruned)
    (rightShape : IsE (height + 1) right)
    (legal : RBTree (.node .black root left right)) :
    Nonempty (PruneRestoreQuantitativeWitness
      (.node .black root left right) leaf
      (restoreUpdateCount (height + 1) +
        2 * (2 ^ (height + 1) - 1))) := by
  rcases path.allBlackRoot_prune_restore_peak rightShape legal with ⟨w⟩
  exact ⟨w.1⟩

/-- The original global all-black-root API is a projection of its companion. -/
theorem BlackLeftPrune.allBlackRoot_prune_restore
    {height : Nat} {left right pruned : Tree}
    {root leaf : Rat}
    (path : BlackLeftPrune (height + 1) left leaf pruned)
    (rightShape : IsE (height + 1) right)
    (legal : RBTree (.node .black root left right)) :
    ∃ smaller : Tree,
      Nonempty (DeleteTrace (.node .black root left right)
        leaf smaller) ∧
      RBTree smaller ∧
      smaller.nodeCount + 1 =
        (Tree.node .black root left right).nodeCount ∧
      ∃ program : List Operation,
        GenuineRun program smaller
          (.node .black root left right) := by
  rcases path.allBlackRoot_prune_restore_quantitative rightShape legal with
    ⟨witness⟩
  exact ⟨witness.smaller, ⟨witness.deletion⟩, witness.smallerRB,
    witness.count, witness.program, witness.run⟩

/-- The common two-stage restore cost, first given by the actual program
    concatenation and then simplified using the height recurrence. -/
theorem restoreUpdateCount_outer_closed (height : Nat) :
    restoreUpdateCount (height + 1) +
        2 * (2 ^ (height + 1) - 1) =
      2 ^ (height + 3) - 2 * (height + 2) - 1 := by
  rw [← restoreUpdateCount_grow height]
  simpa only [Nat.add_assoc, Nat.reduceAdd] using
    restoreUpdateCount_closed (height + 2) (by omega)

/-- Closed program length for the localized red-top companion. -/
theorem BlackLeftPrune.redTop_prune_restore_quantitative_closed
    {height : Nat} {left right pruned target : Tree}
    {context : Context} {root leaf : Rat}
    (path : BlackLeftPrune (height + 1) left leaf pruned)
    (rightShape : IsE (height + 1) right)
    (legal : RBTree target)
    (located : context.Locates target (.node .red root left right)) :
    Nonempty (PruneRestoreQuantitativeWitness target leaf
      (2 ^ (height + 3) - 2 * (height + 2) - 1)) := by
  rcases path.redTop_prune_restore_quantitative rightShape legal located with
    ⟨witness⟩
  rw [restoreUpdateCount_outer_closed height] at witness
  exact ⟨witness⟩

/-- Closed program length for the global all-black-root companion. -/
theorem BlackLeftPrune.allBlackRoot_prune_restore_quantitative_closed
    {height : Nat} {left right pruned : Tree}
    {root leaf : Rat}
    (path : BlackLeftPrune (height + 1) left leaf pruned)
    (rightShape : IsE (height + 1) right)
    (legal : RBTree (.node .black root left right)) :
    Nonempty (PruneRestoreQuantitativeWitness
      (.node .black root left right) leaf
      (2 ^ (height + 3) - 2 * (height + 2) - 1)) := by
  rcases path.allBlackRoot_prune_restore_quantitative rightShape legal with
    ⟨witness⟩
  rw [restoreUpdateCount_outer_closed height] at witness
  exact ⟨witness⟩

/-- The whole all-black-root target has the exact perfect-tree size. -/
theorem BlackLeftPrune.allBlackRoot_target_nodeCount
    {height : Nat} {left right pruned : Tree} {root leaf : Rat}
    (path : BlackLeftPrune (height + 1) left leaf pruned)
    (rightShape : IsE (height + 1) right) :
    (Tree.node .black root left right).nodeCount =
      2 ^ (height + 2) - 1 :=
  (IsE.succ path.originalShape rightShape).nodeCount

/-- The red-top focus has the same node count as the corresponding
    all-black perfect tree. -/
theorem BlackLeftPrune.redTop_local_nodeCount
    {height : Nat} {left right pruned : Tree} {root leaf : Rat}
    (path : BlackLeftPrune (height + 1) left leaf pruned)
    (rightShape : IsE (height + 1) right) :
    (Tree.node .red root left right).nodeCount =
      2 ^ (height + 2) - 1 := by
  simpa only [Tree.nodeCount] using
    (IsE.succ (key := root) path.originalShape rightShape).nodeCount

/-- The localized red top may be nested in an arbitrary context. -/
theorem BlackLeftPrune.redTop_nodeCount_le_target
    {height : Nat} {left right pruned target : Tree}
    {context : Context} {root leaf : Rat}
    (path : BlackLeftPrune (height + 1) left leaf pruned)
    (rightShape : IsE (height + 1) right)
    (located : context.Locates target (.node .red root left right)) :
    2 ^ (height + 2) - 1 ≤ target.nodeCount := by
  rw [← path.redTop_local_nodeCount rightShape]
  exact located.nodeCount_le_whole

/-- The leaf restore has only the genuine-node insertion. -/
theorem PruneRestoreQuantitativeWitness.redLeaf_auxCreation_exact
    {target : Tree} {key : Rat}
    (w : PruneRestoreQuantitativeWitness target key 1) :
    w.auxCreationCount = 0 := by
  have relation := w.updateAuxRelation
  rw [w.programLength] at relation
  omega

/-- Both complex outer restores are a lower restore followed by one top
    Recolor, so their auxiliary count is the next Restore recurrence term. -/
theorem PruneRestoreQuantitativeWitness.complex_auxCreation_exact
    {target : Tree} {key : Rat} {height : Nat}
    (w : PruneRestoreQuantitativeWitness target key
      (restoreUpdateCount (height + 1) +
        2 * (2 ^ (height + 1) - 1))) :
    w.auxCreationCount = restoreAuxCreationCount (height + 2) := by
  have relation := w.updateAuxRelation
  rw [w.programLength] at relation
  have grownRelation : restoreUpdateCount (height + 2) =
      1 + 2 * w.auxCreationCount := by
    calc
      restoreUpdateCount (height + 2) =
          restoreUpdateCount (height + 1) +
            2 * (2 ^ (height + 1) - 1) := restoreUpdateCount_grow height
      _ = 1 + 2 * w.auxCreationCount := relation
  have closed := restoreUpdateCount_eq_one_add_twice_aux
    (height + 2) (by omega)
  omega

theorem PruneRestoreQuantitativeWitness.complex_auxCreation_add_closed
    {target : Tree} {key : Rat} {height : Nat}
    (w : PruneRestoreQuantitativeWitness target key
      (restoreUpdateCount (height + 1) +
        2 * (2 ^ (height + 1) - 1))) :
    w.auxCreationCount + (height + 2) + 1 =
      2 ^ (height + 2) := by
  rw [w.complex_auxCreation_exact]
  exact restoreAuxCreationCount_add_closed (height + 2) (by omega)

theorem PruneRestoreQuantitativeWitness.complex_auxCreation_closed
    {target : Tree} {key : Rat} {height : Nat}
    (w : PruneRestoreQuantitativeWitness target key
      (restoreUpdateCount (height + 1) +
        2 * (2 ^ (height + 1) - 1))) :
    w.auxCreationCount =
      2 ^ (height + 2) - (height + 2) - 1 := by
  rw [w.complex_auxCreation_exact]
  exact restoreAuxCreationCount_closed (height + 2) (by omega)

/-- Exact auxiliary creation count for the localized red-top restore. -/
theorem BlackLeftPrune.redTop_auxCreation_exact
    {height : Nat} {left pruned target : Tree}
    {leaf : Rat}
    (_path : BlackLeftPrune (height + 1) left leaf pruned)
    (w : PruneRestoreQuantitativeWitness target leaf
      (restoreUpdateCount (height + 1) +
        2 * (2 ^ (height + 1) - 1))) :
    w.auxCreationCount = restoreAuxCreationCount (height + 2) :=
  w.complex_auxCreation_exact

/-- Exact auxiliary creation count for the all-black-root restore. -/
theorem BlackLeftPrune.allBlackRoot_auxCreation_exact
    {height : Nat} {left right pruned : Tree} {root leaf : Rat}
    (_path : BlackLeftPrune (height + 1) left leaf pruned)
    (w : PruneRestoreQuantitativeWitness
      (.node .black root left right) leaf
      (restoreUpdateCount (height + 1) +
        2 * (2 ^ (height + 1) - 1))) :
    w.auxCreationCount = restoreAuxCreationCount (height + 2) :=
  w.complex_auxCreation_exact

theorem BlackLeftPrune.redTop_auxCreation_linear
    {height : Nat} {left right pruned target : Tree}
    {context : Context} {root leaf : Rat}
    (path : BlackLeftPrune (height + 1) left leaf pruned)
    (rightShape : IsE (height + 1) right)
    (located : context.Locates target (.node .red root left right))
    (w : PruneRestoreQuantitativeWitness target leaf
      (restoreUpdateCount (height + 1) +
        2 * (2 ^ (height + 1) - 1))) :
    w.auxCreationCount + 2 ≤ target.nodeCount := by
  have localBound := path.redTop_nodeCount_le_target rightShape located
  have exact := w.complex_auxCreation_add_closed
  have positive : 0 < 2 ^ (height + 2) := Nat.pow_pos (by decide)
  omega

theorem BlackLeftPrune.allBlackRoot_auxCreation_linear
    {height : Nat} {left right pruned : Tree} {root leaf : Rat}
    (path : BlackLeftPrune (height + 1) left leaf pruned)
    (rightShape : IsE (height + 1) right)
    (w : PruneRestoreQuantitativeWitness
      (.node .black root left right) leaf
      (restoreUpdateCount (height + 1) +
        2 * (2 ^ (height + 1) - 1))) :
    w.auxCreationCount + 2 ≤
      (Tree.node .black root left right).nodeCount := by
  have targetCount := path.allBlackRoot_target_nodeCount
    (root := root) rightShape
  have exact := w.complex_auxCreation_add_closed
  have positive : 0 < 2 ^ (height + 2) := Nat.pow_pos (by decide)
  omega

theorem redLeaf_prune_restore_peak_linear
    {target : Tree} {context : Context} {key : Rat}
    (legal : RBTree target)
    (located : context.Locates target (.node .red key .nil .nil)) :
    Nonempty {w : PruneRestoreQuantitativeWitness target key 1 //
      2 * w.peak + 1 ≤ 3 * target.nodeCount} := by
  rcases redLeaf_prune_restore_peak legal located with ⟨w⟩
  have positive : 1 ≤ target.nodeCount := by
    have localLe := located.nodeCount_le_whole
    simpa [Tree.nodeCount] using localLe
  exact ⟨⟨w.1, by rw [w.2]; omega⟩⟩

theorem BlackLeftPrune.redTop_prune_restore_peak_linear
    {height : Nat} {left right pruned target : Tree}
    {context : Context} {root leaf : Rat}
    (path : BlackLeftPrune (height + 1) left leaf pruned)
    (rightShape : IsE (height + 1) right)
    (legal : RBTree target)
    (located : context.Locates target (.node .red root left right)) :
    Nonempty {w : PruneRestoreQuantitativeWitness target leaf
        (restoreUpdateCount (height + 1) +
          2 * (2 ^ (height + 1) - 1)) //
      2 * w.peak + 1 ≤ 3 * target.nodeCount} := by
  rcases path.redTop_prune_restore_peak rightShape legal located with ⟨w⟩
  have peakEq := w.2.2
  have localLe := path.redTop_nodeCount_le_target rightShape located
  have powerPositive : 0 < 2 ^ (height + 1) :=
    Nat.pow_pos (by decide)
  have powerStep : 2 ^ (height + 2) =
      2 * 2 ^ (height + 1) := by
    calc
      2 ^ (height + 2) = 2 ^ (height + 1) * 2 := by
        simpa only [Nat.add_assoc] using Nat.pow_succ 2 (height + 1)
      _ = 2 * 2 ^ (height + 1) := Nat.mul_comm _ _
  exact ⟨⟨w.1, by omega⟩⟩

theorem BlackLeftPrune.allBlackRoot_prune_restore_peak_linear_eq
    {height : Nat} {left right pruned : Tree}
    {root leaf : Rat}
    (path : BlackLeftPrune (height + 1) left leaf pruned)
    (rightShape : IsE (height + 1) right)
    (legal : RBTree (.node .black root left right)) :
    Nonempty {w : PruneRestoreQuantitativeWitness
        (.node .black root left right) leaf
        (restoreUpdateCount (height + 1) +
          2 * (2 ^ (height + 1) - 1)) //
      2 * w.peak + 1 =
        3 * (Tree.node .black root left right).nodeCount} := by
  rcases path.allBlackRoot_prune_restore_peak rightShape legal with ⟨w⟩
  have peakEq := w.2.2
  have targetCount :=
    path.allBlackRoot_target_nodeCount (root := root) rightShape
  have powerPositive : 0 < 2 ^ (height + 1) :=
    Nat.pow_pos (by decide)
  have powerStep : 2 ^ (height + 2) =
      2 * 2 ^ (height + 1) := by
    calc
      2 ^ (height + 2) = 2 ^ (height + 1) * 2 := by
        simpa only [Nat.add_assoc] using Nat.pow_succ 2 (height + 1)
      _ = 2 * 2 ^ (height + 1) := Nat.mul_comm _ _
  exact ⟨⟨w.1, by omega⟩⟩

theorem redLeaf_prune_restore_peak_linear_live
    {target : Tree} {context : Context} {key : Rat}
    (legal : RBTree target)
    (located : context.Locates target (.node .red key .nil .nil)) :
    Nonempty {w : PruneRestoreQuantitativeWitness target key 1 //
      2 * w.peak + 1 ≤ 3 * target.nodeCount ∧
      w.auxLivePeak = 0} := by
  rcases redLeaf_prune_restore_peak_live legal located with ⟨w⟩
  have positive : 1 ≤ target.nodeCount := by
    have localLe := located.nodeCount_le_whole
    simpa [Tree.nodeCount] using localLe
  exact ⟨⟨w.1, ⟨by rw [w.2.1]; omega, w.2.2⟩⟩⟩

theorem BlackLeftPrune.redTop_prune_restore_peak_linear_live
    {height : Nat} {left right pruned target : Tree}
    {context : Context} {root leaf : Rat}
    (path : BlackLeftPrune (height + 1) left leaf pruned)
    (rightShape : IsE (height + 1) right)
    (legal : RBTree target)
    (located : context.Locates target (.node .red root left right)) :
    Nonempty {w : PruneRestoreQuantitativeWitness target leaf
        (restoreUpdateCount (height + 1) +
          2 * (2 ^ (height + 1) - 1)) //
      2 * w.peak + 1 ≤ 3 * target.nodeCount ∧
      w.auxLivePeak = 2 ^ (height + 1) - 1 ∧
      2 * w.auxLivePeak + 1 ≤ target.nodeCount} := by
  rcases path.redTop_prune_restore_peak_live rightShape legal located with ⟨w⟩
  have peakEq := w.2.2.1
  have liveEq := w.2.2.2
  have localLe := path.redTop_nodeCount_le_target rightShape located
  have powerPositive : 0 < 2 ^ (height + 1) := Nat.pow_pos (by decide)
  have powerStep : 2 ^ (height + 2) =
      2 * 2 ^ (height + 1) := by
    rw [Nat.pow_succ]
    omega
  exact ⟨⟨w.1, ⟨by omega, liveEq, by omega⟩⟩⟩

theorem BlackLeftPrune.allBlackRoot_prune_restore_peak_linear_live_eq
    {height : Nat} {left right pruned : Tree} {root leaf : Rat}
    (path : BlackLeftPrune (height + 1) left leaf pruned)
    (rightShape : IsE (height + 1) right)
    (legal : RBTree (.node .black root left right)) :
    Nonempty {w : PruneRestoreQuantitativeWitness
        (.node .black root left right) leaf
        (restoreUpdateCount (height + 1) +
          2 * (2 ^ (height + 1) - 1)) //
      2 * w.peak + 1 =
        3 * (Tree.node .black root left right).nodeCount ∧
      w.auxLivePeak = 2 ^ (height + 1) - 1 ∧
      2 * w.auxLivePeak + 1 =
        (Tree.node .black root left right).nodeCount} := by
  rcases path.allBlackRoot_prune_restore_peak_live rightShape legal with ⟨w⟩
  have peakEq := w.2.2.1
  have liveEq := w.2.2.2
  have targetCount :=
    path.allBlackRoot_target_nodeCount (root := root) rightShape
  have powerPositive : 0 < 2 ^ (height + 1) := Nat.pow_pos (by decide)
  have powerStep : 2 ^ (height + 2) =
      2 * 2 ^ (height + 1) := by
    rw [Nat.pow_succ]
    omega
  exact ⟨⟨w.1, ⟨by omega, liveEq, by omega⟩⟩⟩

/-- The red-leaf quantitative witness retains the literal smaller tree used
    by this branch, for synchronizing the reverse prune history. -/
theorem redLeaf_prune_restore_peak_linear_live_located
    {target : Tree} {context : Context} {key : Rat}
    (legal : RBTree target)
    (located : context.Locates target (.node .red key .nil .nil)) :
    Nonempty {w : PruneRestoreQuantitativeWitness target key 1 //
      (2 * w.peak + 1 ≤ 3 * target.nodeCount ∧
        w.auxLivePeak = 0) ∧
      w.smaller = context.plug .nil} := by
  rcases redLeaf_prune_restore_peak_live_located legal located with ⟨w⟩
  have positive : 1 ≤ target.nodeCount := by
    have localLe := located.nodeCount_le_whole
    simpa [Tree.nodeCount] using localLe
  exact ⟨⟨w.1, ⟨⟨by rw [w.2.1]; omega, w.2.2.1⟩,
    w.2.2.2⟩⟩⟩

/-- The charged focus and the restore witness refer to the same smaller. -/
theorem BlackLeftPrune.redTop_prune_restore_peak_linear_live_located
    {height : Nat} {left right pruned target : Tree}
    {context : Context} {root leaf : Rat}
    (path : BlackLeftPrune (height + 1) left leaf pruned)
    (rightShape : IsE (height + 1) right)
    (legal : RBTree target)
    (located : context.Locates target (.node .red root left right)) :
    Nonempty {w : PruneRestoreQuantitativeWitness target leaf
        (restoreUpdateCount (height + 1) +
          2 * (2 ^ (height + 1) - 1)) //
      (2 * w.peak + 1 ≤ 3 * target.nodeCount ∧
        w.auxLivePeak = 2 ^ (height + 1) - 1 ∧
        2 * w.auxLivePeak + 1 ≤ target.nodeCount) ∧
      w.smaller = context.plug
        (.node .black root pruned (right.recolor .red))} := by
  rcases path.redTop_prune_restore_peak_live_located rightShape legal located
    with ⟨w⟩
  have localLe := path.redTop_nodeCount_le_target rightShape located
  have powerPositive : 0 < 2 ^ (height + 1) := Nat.pow_pos (by decide)
  have powerStep : 2 ^ (height + 2) =
      2 * 2 ^ (height + 1) := by
    rw [Nat.pow_succ]
    omega
  exact ⟨⟨w.1, ⟨⟨by omega, w.2.2.2.1, by omega⟩,
    w.2.2.2.2⟩⟩⟩

theorem BlackLeftPrune.allBlackRoot_prune_restore_peak_linear_live_eq_located
    {height : Nat} {left right pruned : Tree} {root leaf : Rat}
    (path : BlackLeftPrune (height + 1) left leaf pruned)
    (rightShape : IsE (height + 1) right)
    (legal : RBTree (.node .black root left right)) :
    Nonempty {w : PruneRestoreQuantitativeWitness
        (.node .black root left right) leaf
        (restoreUpdateCount (height + 1) +
          2 * (2 ^ (height + 1) - 1)) //
      (2 * w.peak + 1 =
          3 * (Tree.node .black root left right).nodeCount ∧
        w.auxLivePeak = 2 ^ (height + 1) - 1 ∧
        2 * w.auxLivePeak + 1 =
          (Tree.node .black root left right).nodeCount) ∧
      w.smaller = .node .black root pruned (right.recolor .red)} := by
  rcases path.allBlackRoot_prune_restore_peak_live_located rightShape legal
    with ⟨w⟩
  have targetCount :=
    path.allBlackRoot_target_nodeCount (root := root) rightShape
  have powerPositive : 0 < 2 ^ (height + 1) := Nat.pow_pos (by decide)
  have powerStep : 2 ^ (height + 2) =
      2 * 2 ^ (height + 1) := by
    rw [Nat.pow_succ]
    omega
  exact ⟨⟨w.1, ⟨⟨by omega, w.2.2.2.1, by omega⟩,
    w.2.2.2.2⟩⟩⟩

/-- Arithmetic consequence of the exact restore recurrence. -/
theorem restoreUpdateCount_linear (height : Nat) :
    restoreUpdateCount (height + 2) + 3 ≤
      2 * (2 ^ (height + 2) - 1) := by
  have additive := restoreUpdateCount_add_closed (height + 2) (by omega)
  have powerPositive : 0 < 2 ^ (height + 2) := Nat.pow_pos (by decide)
  have powerStep : 2 ^ (height + 2 + 1) =
      2 * 2 ^ (height + 2) := by
    calc
      2 ^ (height + 2 + 1) = 2 ^ (height + 2) * 2 :=
        Nat.pow_succ 2 (height + 2)
      _ = 2 * 2 ^ (height + 2) := Nat.mul_comm _ _
  rw [powerStep] at additive
  omega

/-- Linear restore bound for the actual localized red-top witness. -/
theorem BlackLeftPrune.redTop_restore_length_linear
    {height : Nat} {left right pruned target : Tree}
    {context : Context} {root leaf : Rat}
    (path : BlackLeftPrune (height + 1) left leaf pruned)
    (rightShape : IsE (height + 1) right)
    (located : context.Locates target (.node .red root left right))
    (witness : PruneRestoreQuantitativeWitness target leaf
      (restoreUpdateCount (height + 1) +
        2 * (2 ^ (height + 1) - 1))) :
    witness.program.length + 3 ≤ 2 * target.nodeCount := by
  have localBound := path.redTop_nodeCount_le_target rightShape located
  have restoreBound := restoreUpdateCount_linear height
  rw [witness.programLength, ← restoreUpdateCount_grow height]
  omega

/-- Linear restore bound for the actual global all-black-root witness. -/
theorem BlackLeftPrune.allBlackRoot_restore_length_linear
    {height : Nat} {left right pruned : Tree} {root leaf : Rat}
    (path : BlackLeftPrune (height + 1) left leaf pruned)
    (rightShape : IsE (height + 1) right)
    (witness : PruneRestoreQuantitativeWitness
      (.node .black root left right) leaf
      (restoreUpdateCount (height + 1) +
        2 * (2 ^ (height + 1) - 1))) :
    witness.program.length + 3 ≤
      2 * (Tree.node .black root left right).nodeCount := by
  rw [witness.programLength, ← restoreUpdateCount_grow height,
    path.allBlackRoot_target_nodeCount rightShape]
  exact restoreUpdateCount_linear height

end RedBlackRat.Construction
