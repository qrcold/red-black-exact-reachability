import RedBlackRat.Construction.ABSpec
import RedBlackRat.CLRS.DeleteCorrect

namespace RedBlackRat.Construction

open RedBlackRat
open RedBlackRat.CLRS

/-- The manuscript deletes auxiliary keys from greatest to least. -/
def StrictlyDescending (keys : List Rat) : Prop :=
  keys.Pairwise (fun earlier later => later < earlier)

/-- During one completed deletion, every genuine deficit state stays at or
    below the declared local context.  Search states and the global
    root-finalization state are intentionally not constrained by this
    predicate. -/
def DeleteFixupWithin
    {before : Tree} {key : Rat} {after : Tree}
    (trace : DeleteTrace before key after) (context : Context) : Prop :=
  ∀ state ∈ trace.states, state.phase = .fixup →
    Cursor.AtOrBelow context.cursor state.cursor

/-- A sequence of standard CLRS deletions.  Every operation exposes its real
    `DeleteTrace`; legality of all intermediate endpoint trees and locality
    of every fixup are proof obligations, not postconditions hidden in an
    abstract deletion function. -/
inductive LocalDeleteRun (context : Context) :
    List Rat → Tree → Tree → Prop where
  | nil {tree : Tree} (legal : RBTree tree) :
      LocalDeleteRun context [] tree tree
  | cons {key : Rat} {keys : List Rat} {before middle after : Tree}
      (beforeLegal : RBTree before)
      (trace : DeleteTrace before key middle)
      (fixupWithin : DeleteFixupWithin trace context)
      (tail : LocalDeleteRun context keys middle after) :
      LocalDeleteRun context (key :: keys) before after

theorem DeleteFixupWithin.of_outer
    {before after : Tree} {key : Rat}
    {inner outer : Context} (trace : DeleteTrace before key after)
    (within : Cursor.AtOrBelow outer.cursor inner.cursor)
    (innerWithin : DeleteFixupWithin trace inner) :
    DeleteFixupWithin trace outer := by
  intro state member phase
  exact within.trans (innerWithin state member phase)

theorem LocalDeleteRun.append
    {context : Context} {first second : List Rat}
    {before middle after : Tree}
    (firstRun : LocalDeleteRun context first before middle)
    (suffix : LocalDeleteRun context second middle after) :
    LocalDeleteRun context (first ++ second) before after := by
  induction firstRun with
  | nil _ => simpa using suffix
  | cons beforeLegal trace fixupWithin tail ih =>
      exact .cons beforeLegal trace fixupWithin (ih suffix)

theorem LocalDeleteRun.of_outer
    {inner outer : Context} {keys : List Rat}
    {before after : Tree}
    (within : Cursor.AtOrBelow outer.cursor inner.cursor)
    (run : LocalDeleteRun inner keys before after) :
    LocalDeleteRun outer keys before after := by
  induction run with
  | nil legal => exact .nil legal
  | cons beforeLegal trace fixupWithin tail ih =>
      exact .cons beforeLegal trace
        (DeleteFixupWithin.of_outer trace within fixupWithin) ih

/-- The exact manuscript input `R_z(E_h,V)`.  `coreTree` is the literal
    protected all-black tree; `z` and every node of `auxTree` are auxiliary.
    Global RB validity plus exact localization supplies the required external
    black parent (proved below), rather than adding it as an input premise. -/
structure DeleteAuxInput (height : Nat) (whole : Tree) (context : Context)
    (coreTree auxTree : Tree) (z : Rat) (core : ProtectedCore) : Prop where
  globalRB : RBTree whole
  located : context.Locates whole
    (.node .red z coreTree auxTree)
  localRB : RBLocal (.node .red z coreTree auxTree)
  coreShape : IsE height coreTree
  auxRB : RBLocal auxTree
  auxBlackHeight : BlackHeight auxTree height
  protectedHolds : core.Holds coreTree
  protectedKeysExact : core.keys.Perm coreTree.keys
  auxiliaryDisjoint : KeysDisjoint coreTree.keys (z :: auxTree.keys)

/-- The external condition stated in the manuscript: a localized red `z`
    cannot be the global root and its immediate parent is black. -/
def HasBlackParentContext (context : Context) : Prop :=
  ∃ frame outer,
    context.cursor = frame :: outer ∧ frame.color = .black

theorem DeleteAuxInput.hasBlackParent
    {height : Nat} {whole : Tree} {context : Context}
    {coreTree auxTree : Tree} {z : Rat} {core : ProtectedCore}
    (input : DeleteAuxInput height whole context coreTree auxTree z core) :
    HasBlackParentContext context := by
  let focus := Tree.node .red z coreTree auxTree
  have pluggedOK :
      RedChildrenBlack (context.cursor.plug focus) := by
    rw [show context.cursor.plug focus = whole by
      simpa [focus, Context.plug] using input.located.1.symm]
    exact input.globalRB.1.2.1
  have pathOK : RedPathOK False context.cursor focus :=
    (redPathOK_of_plug pluggedOK).2
  cases cursorEq : context.cursor with
  | nil =>
      have rootRed : whole.rootColor = .red := by
        rw [input.located.1]
        simp [Context.plug, cursorEq, Cursor.plug, Tree.rootColor]
      rw [input.globalRB.2] at rootRed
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

/-- The non-root condition used by the F₁ terminal stage follows from the
    original DeleteAux input, rather than being a new input restriction. -/
theorem DeleteAuxInput.context_nonempty
    {height : Nat} {whole : Tree} {context : Context}
    {coreTree auxTree : Tree} {z : Rat} {core : ProtectedCore}
    (input : DeleteAuxInput height whole context coreTree auxTree z core) :
    context.cursor ≠ [] := by
  rcases input.hasBlackParent with ⟨frame, outer, cursorEq, _⟩
  simp [cursorEq]

/-- A completed deletion that never consumes the right-child boundary and
    therefore ends with the literal R_z(E_h, remaining) layout re-establishes
    the complete input invariant for the next greatest auxiliary key. -/
theorem DeleteAuxInput.of_noBoundaryResult
    {height : Nat} {whole after : Tree} {context : Context}
    {coreTree auxTree remaining : Tree} {z : Rat}
    {core : ProtectedCore}
    (input : DeleteAuxInput height whole context coreTree auxTree z core)
    (afterRB : RBTree after)
    (finalEq : after =
      context.plug (.node .red z coreTree remaining)) :
    DeleteAuxInput height after context coreTree remaining z core := by
  let resultLocal := Tree.node .red z coreTree remaining
  have resultEq : after = context.plug resultLocal := by
    simpa [resultLocal] using finalEq
  have resultBST : BST (context.cursor.plug resultLocal) := by
    have pluggedEq : context.cursor.plug resultLocal = after := by
      simpa [Context.plug] using resultEq.symm
    rw [pluggedEq]
    exact afterRB.1.1
  have resultFitsAt : Cursor.FitsAt context.cursor
      context.interval resultLocal :=
    RedBlackRat.CLRS.Cursor.FitsAt.of_plugBST
      input.located.2 resultBST
  have resultLocated : context.Locates after resultLocal :=
    ⟨resultEq, resultFitsAt⟩
  have resultLocalRB : RBLocal resultLocal :=
    RedBlackRat.CLRS.Context.Locates.localRB resultLocated afterRB
  change RBLocal (.node .red z coreTree remaining) at resultLocalRB
  have remainingRB : RBLocal remaining := by
    refine ⟨resultLocalRB.1.2.1, resultLocalRB.2.1.2.1, ?_⟩
    rcases resultLocalRB.2.2 with ⟨localHeight, balanced⟩
    cases balanced with
    | red coreHeight remainingHeight =>
        exact ⟨localHeight, remainingHeight⟩
  have remainingHeight : BlackHeight remaining height := by
    rcases resultLocalRB.2.2 with ⟨localHeight, balanced⟩
    cases balanced with
    | red coreHeight remainingAt =>
        have heightEq : height = localHeight :=
          RedBlackRat.CLRS.BlackHeight.unique
            input.coreShape.blackHeight coreHeight
        rw [heightEq]
        exact remainingAt
  have disjoint : KeysDisjoint coreTree.keys (z :: remaining.keys) := by
    intro key coreMember rightMember
    have localBST : BST resultLocal := resultLocalRB.1
    simp only [List.mem_cons] at rightMember
    rcases rightMember with keyEq | remainingMember
    · subst key
      have impossible := localBST.2.2.1 z coreMember
      grind
    · have coreLess : key < z :=
        localBST.2.2.1 key coreMember
      have remainingGreater : z < key :=
        localBST.2.2.2 key remainingMember
      grind
  exact
    { globalRB := afterRB
      located := by simpa [resultLocal] using resultLocated
      localRB := by simpa [resultLocal] using resultLocalRB
      coreShape := input.coreShape
      auxRB := remainingRB
      auxBlackHeight := remainingHeight
      protectedHolds := input.protectedHolds
      protectedKeysExact := input.protectedKeysExact
      auxiliaryDisjoint := disjoint }

/-- The operation order is exactly a decreasing permutation of the original
    auxiliary subtree keys, followed by deletion of `z`. -/
def DeleteAuxProgram (auxTree : Tree) (z : Rat)
    (program : List Rat) : Prop :=
  ∃ auxProgram,
    auxProgram.Perm auxTree.keys ∧
    StrictlyDescending auxProgram ∧
    program = auxProgram ++ [z]

/-- Complete DeleteAux witness.  The final tree is literally the original
    context with the original `coreTree` restored, so protected node keys and
    parent-child identities are preserved definitionally at the endpoint. -/
structure DeleteAuxWitness (height : Nat) (whole : Tree)
    (context : Context) (coreTree auxTree : Tree) (z : Rat)
    (core : ProtectedCore) where
  program : List Rat
  orderedProgram : DeleteAuxProgram auxTree z program
  run : LocalDeleteRun context program whole (context.plug coreTree)
  finalRB : RBTree (context.plug coreTree)
  finalLocated : context.Locates (context.plug coreTree) coreTree
  protectedAtEndpoints :
    core.HoldsAtEndpoints whole (context.plug coreTree)
  operationCount : program.length = auxTree.nodeCount + 1

/-- The exact DeleteAux theorem requested by manuscript Section 4. -/
def DeleteAuxStatement : Prop :=
  ∀ (height : Nat) (whole : Tree) (context : Context)
    (coreTree auxTree : Tree) (z : Rat) (core : ProtectedCore),
    DeleteAuxInput height whole context coreTree auxTree z core →
    Nonempty
      (DeleteAuxWitness height whole context coreTree auxTree z core)

/-- The concrete recursive state
    `F_k(V) = B_z(R_c(E_(k-1),E_(k-1)),V)`, retaining the literal root and
    child identities of the original `E_k`. -/
def DeleteAuxFLayout : Nat → Tree → Rat → Tree → Tree → Prop
  | 0, _, _, _, _ => False
  | height + 1, coreTree, z, auxTree, resultTree =>
      ∃ c left right,
        coreTree = .node .black c left right ∧
        resultTree =
          .node .black z (.node .red c left right) auxTree ∧
        IsE height left ∧ IsE height right

/-- The occurrence of the deficit at the right child of `z`. -/
def deleteAuxRightContext (context : Context) (z : Rat)
    (leftSibling : Tree) : Context :=
  { cursor := Frame.right .red z leftSibling :: context.cursor
    interval := context.interval.rightOf z }

theorem framePlug_injective (frame : Frame) :
    Function.Injective frame.plug := by
  intro first second equal
  cases frame with
  | mk side color parentKey sibling =>
      cases side <;> simp [Frame.plug] at equal <;> assumption

theorem cursorPlug_injective (cursor : Cursor) :
    Function.Injective cursor.plug := by
  induction cursor with
  | nil =>
      intro first second equal
      simpa [Cursor.plug] using equal
  | cons frame outer induction =>
      intro first second equal
      apply framePlug_injective frame
      apply induction
      simpa [Cursor.plug] using equal

theorem BST.keys_nodup {tree : Tree} (ordered : BST tree) :
    tree.keys.Nodup := by
  induction tree with
  | nil => simp [Tree.keys]
  | node color key left right leftInduction rightInduction =>
      simp only [BST] at ordered
      have leftNodup := leftInduction ordered.1
      have rightNodup := rightInduction ordered.2.1
      simp only [Tree.keys]
      apply List.nodup_cons.mpr
      constructor
      · simp only [List.mem_append, not_or]
        constructor
        · intro member
          have less := ordered.2.2.1 key member
          grind
        · intro member
          have less := ordered.2.2.2 key member
          grind
      · apply List.nodup_append.mpr
        refine ⟨leftNodup, rightNodup, ?_⟩
        intro leftKey leftMember rightKey rightMember equal
        subst rightKey
        have leftLess := ordered.2.2.1 leftKey leftMember
        have rightGreater := ordered.2.2.2 leftKey rightMember
        grind

def frameFixedKeys (frame : Frame) : List Rat :=
  frame.key :: frame.sibling.keys

def cursorFixedKeys : Cursor -> List Rat
  | [] => []
  | frame :: outer => frameFixedKeys frame ++ cursorFixedKeys outer

theorem framePlug_keys_perm (frame : Frame) (focus : Tree) :
    (frame.plug focus).keys.Perm
      (focus.keys ++ frameFixedKeys frame) := by
  cases frame with
  | mk side color parentKey sibling =>
      cases side with
      | left =>
          simpa [Frame.plug, frameFixedKeys, Tree.keys] using
            (List.perm_middle (l₁ := focus.keys)
              (l₂ := sibling.keys) (a := parentKey)).symm
      | right =>
          simpa [Frame.plug, frameFixedKeys, Tree.keys,
            List.append_assoc] using
            (List.perm_append_comm (l₁ := parentKey :: sibling.keys)
              (l₂ := focus.keys))

theorem cursorPlug_keys_perm (cursor : Cursor) (focus : Tree) :
    (cursor.plug focus).keys.Perm
      (focus.keys ++ cursorFixedKeys cursor) := by
  induction cursor generalizing focus with
  | nil => simpa [Cursor.plug, cursorFixedKeys]
  | cons frame outer induction =>
      have outerPermutation := induction (frame.plug focus)
      have innerPermutation :=
        (framePlug_keys_perm frame focus).append_right
          (cursorFixedKeys outer)
      exact outerPermutation.trans (by
        simpa [cursorFixedKeys, List.append_assoc] using innerPermutation)

theorem cursorPlug_deleteKey_cancel
    {cursor : Cursor} {before after : Tree} {key : Rat}
    (permutation : (cursor.plug before).keys.Perm
      (key :: (cursor.plug after).keys)) :
    before.keys.Perm (key :: after.keys) := by
  have normalized :
      (before.keys ++ cursorFixedKeys cursor).Perm
        ((key :: after.keys) ++ cursorFixedKeys cursor) :=
    (cursorPlug_keys_perm cursor before).symm.trans
      (permutation.trans ((cursorPlug_keys_perm cursor after).cons key))
  exact (List.perm_append_right_iff (cursorFixedKeys cursor)).mp normalized

theorem DeleteAuxInput.localKeys_of_noBoundaryResult
    {height : Nat} {whole after : Tree} {context : Context}
    {coreTree auxTree remaining : Tree} {z key : Rat}
    {core : ProtectedCore}
    (input : DeleteAuxInput height whole context coreTree auxTree z core)
    (finalEq : after =
      context.plug (.node .red z coreTree remaining))
    (keys : whole.keys.Perm (key :: after.keys)) :
    auxTree.keys.Perm (key :: remaining.keys) := by
  have globalKeys := keys
  rw [input.located.1, finalEq] at globalKeys
  have localKeys := cursorPlug_deleteKey_cancel (by
    simpa [Context.plug] using globalKeys)
  have auxiliaryKeys := cursorPlug_deleteKey_cancel
    (cursor := [Frame.right .red z coreTree]) localKeys
  simpa [Cursor.plug, Frame.right, Frame.plug] using auxiliaryKeys

/-- Delete the current greatest auxiliary key once.  Internal completion
    returns the full next DeleteAuxInput with the literal protected layout;
    boundary completion exposes the first genuine frame-consuming event on
    the same complete trace, whose real suffix is available through
    DeleteBoundaryOccurrence.nextCompletion. -/
theorem DeleteAuxInput.deleteMaximumProgress
    {height : Nat} {whole : Tree} {context : Context}
    {coreTree auxTree : Tree} {z : Rat} {core : ProtectedCore}
    (input : DeleteAuxInput height whole context coreTree auxTree z core)
    (auxNonempty : auxTree ≠ .nil) :
    ∃ (key : Rat) (after : Tree) (trace : DeleteTrace whole key after),
      key ∈ auxTree.keys ∧
      (∀ candidate ∈ auxTree.keys, candidate ≤ key) ∧
      RBTree after ∧ BST after ∧
      whole.keys.Perm (key :: after.keys) ∧
      ((∃ remaining,
          after = context.plug (.node .red z coreTree remaining) ∧
          auxTree.keys.Perm (key :: remaining.keys) ∧
          (∀ state ∈ trace.states,
            ¬ (state.cursor =
              (deleteAuxRightContext context z coreTree).cursor ∧
              state.phase = .fixup ∧
              state.focus.rootColor = .black)) ∧
          DeleteAuxInput height after context coreTree remaining z core) ∨
        ∃ deficit, Nonempty
          (DeleteBoundaryConsumption trace
            (deleteAuxRightContext context z coreTree) deficit)) := by
  let boundary := deleteAuxRightContext context z coreTree
  have auxLocated : boundary.Locates whole auxTree := by
    constructor
    · simpa [boundary, deleteAuxRightContext, Context.plug,
        Cursor.plug, Frame.right, Frame.plug] using input.located.1
    · exact input.located.2.rightChild input.localRB.1
  have auxBST : BST auxTree := input.auxRB.1
  rcases RedBlackRat.CLRS.Context.Locates.exists_maximal_node
      auxLocated auxBST auxNonempty with
    ⟨terminal, color, key, left, terminalLocated, deletedMember, maximum,
      terminalWithin⟩
  have terminalLocal : RBLocal (.node color key left .nil) :=
    RedBlackRat.CLRS.Context.Locates.localRB
      terminalLocated input.globalRB
  have boundaryNonempty : boundary.cursor ≠ [] := by
    simp [boundary, deleteAuxRightContext]
  have terminalNonempty : terminal.cursor ≠ [] := by
    intro terminalEmpty
    have boundaryEmpty : boundary.cursor = [] := by
      apply Cursor.AtOrBelow.boundary_eq_nil
      simpa [terminalEmpty] using terminalWithin
    exact boundaryNonempty boundaryEmpty
  cases color with
  | red =>
      have leftNil : left = .nil :=
        RedBlackRat.CLRS.RBLocal.no_right_shape terminalLocal
      subst left
      rcases delete_located_redLeaf_complete_correct
          input.globalRB terminalLocated with
        ⟨traceExists, afterRB, afterBST, keys⟩
      let trace := Classical.choice traceExists
      rcases terminalWithin with ⟨leading, terminalCursorEq⟩
      let remaining := Cursor.plug leading (.nil : Tree)
      have finalEq : terminal.plug (.nil : Tree) =
          context.plug (.node .red z coreTree remaining) := by
        simp [Context.plug, terminalCursorEq, boundary,
          deleteAuxRightContext, remaining, Cursor.plug_append,
          Cursor.plug, Frame.right, Frame.plug]
      have nextInput := input.of_noBoundaryResult afterRB finalEq
      have localKeys :=
        input.localKeys_of_noBoundaryResult finalEq keys
      rcases trace.firstBoundaryConsumption_or_never boundary boundaryNonempty with never | reached
      · exact ⟨key, terminal.plug .nil, trace, deletedMember, maximum,
          afterRB, afterBST, keys,
          Or.inl ⟨remaining, finalEq, localKeys, never, nextInput⟩⟩
      · exact ⟨key, terminal.plug .nil, trace, deletedMember, maximum,
          afterRB, afterBST, keys, Or.inr reached⟩
  | black =>
      rcases RedBlackRat.CLRS.RBLocal.no_right_shape terminalLocal with
        leftNil | ⟨childKey, leftRed⟩
      · subst left
        rcases delete_located_blackLeaf_boundary_progress
            input.globalRB terminalLocated terminalWithin boundaryNonempty with
          ⟨after, trace, afterRB, afterBST, keys, progress⟩
        rcases progress with noArrival | arrival
        · rcases noArrival with ⟨never, remaining, finalBoundaryEq⟩
          have finalEq : after =
              context.plug (.node .red z coreTree remaining) := by
            simpa [boundary, deleteAuxRightContext, Context.plug,
              Cursor.plug, Frame.right, Frame.plug] using finalBoundaryEq
          have nextInput := input.of_noBoundaryResult afterRB finalEq
          have localKeys :=
            input.localKeys_of_noBoundaryResult finalEq keys
          exact ⟨key, after, trace, deletedMember, maximum, afterRB, afterBST, keys,
            Or.inl ⟨remaining, finalEq, localKeys, never, nextInput⟩⟩
        · exact ⟨key, after, trace, deletedMember, maximum, afterRB, afterBST, keys,
            Or.inr arrival⟩
      · subst left
        rcases delete_located_black_with_redLeft_complete_correct
            input.globalRB terminalLocated terminalNonempty with
          ⟨traceExists, afterRB, afterBST, keys⟩
        let trace := Classical.choice traceExists
        rcases terminalWithin with ⟨leading, terminalCursorEq⟩
        let replacement := Tree.node .black childKey .nil .nil
        let remaining := Cursor.plug leading replacement
        have finalEq : terminal.plug replacement =
            context.plug (.node .red z coreTree remaining) := by
          simp [Context.plug, terminalCursorEq, boundary,
            deleteAuxRightContext, remaining, replacement,
            Cursor.plug_append, Cursor.plug, Frame.right, Frame.plug]
        have nextInput := input.of_noBoundaryResult afterRB finalEq
        have localKeys :=
          input.localKeys_of_noBoundaryResult finalEq keys
        rcases trace.firstBoundaryConsumption_or_never boundary boundaryNonempty with never | reached
        · exact ⟨key, terminal.plug replacement, trace, deletedMember, maximum,
            afterRB, afterBST, keys,
            Or.inl ⟨remaining, finalEq, localKeys, never, nextInput⟩⟩
        · exact ⟨key, terminal.plug replacement, trace, deletedMember, maximum,
            afterRB, afterBST, keys, Or.inr reached⟩

/-- A completed maximum-key deletion with no consuming boundary edge keeps
    every genuine fixup within the original DeleteAux context. -/
theorem DeleteAuxInput.maximum_no_consumption_within
    {height : Nat} {whole after : Tree} {context : Context}
    {coreTree auxTree : Tree} {z key : Rat} {core : ProtectedCore}
    (input : DeleteAuxInput height whole context coreTree auxTree z core)
    (keyMember : key ∈ auxTree.keys)
    (maximum : ∀ candidate ∈ auxTree.keys, candidate ≤ key)
    (trace : DeleteTrace whole key after)
    (never : ∀ state ∈ trace.states,
      ¬ (state.cursor =
        (deleteAuxRightContext context z coreTree).cursor ∧
        state.phase = .fixup ∧ state.focus.rootColor = .black)) :
    DeleteFixupWithin trace context := by
  let boundary := deleteAuxRightContext context z coreTree
  have auxLocated : boundary.Locates whole auxTree := by
    constructor
    · simpa [boundary, deleteAuxRightContext, Context.plug,
        Cursor.plug, Frame.right, Frame.plug] using input.located.1
    · exact input.located.2.rightChild input.localRB.1
  have boundaryNonempty : boundary.cursor ≠ [] := by
    simp [boundary, deleteAuxRightContext]
  have within := delete_maximal_no_consumption_within
    input.globalRB auxLocated keyMember maximum boundaryNonempty
    trace never
  have outerWithin : Cursor.AtOrBelow context.cursor boundary.cursor := by
    exact (Cursor.AtOrBelow.refl context.cursor).cons
      (Frame.right .red z coreTree)
  intro state member phase
  exact outerWithin.trans (within state member phase)

/-- The reusable maximal-key step at any genuine localized boundary.
    No red-z assumption is made; the no-consumption endpoint literally
    retains the boundary frames. -/
theorem deleteMaximumAtLocatedBoundary
    {whole auxTree : Tree} {boundary : Context}
    (wholeRB : RBTree whole)
    (located : boundary.Locates whole auxTree)
    (nonempty : auxTree ≠ .nil)
    (boundaryNonempty : boundary.cursor ≠ []) :
    ∃ (key : Rat) (after : Tree) (trace : DeleteTrace whole key after),
      key ∈ auxTree.keys ∧
      (∀ candidate ∈ auxTree.keys, candidate ≤ key) ∧
      RBTree after ∧ BST after ∧
      whole.keys.Perm (key :: after.keys) ∧
      ((∃ remaining,
          after = boundary.plug remaining ∧
          auxTree.keys.Perm (key :: remaining.keys) ∧
          (∀ state ∈ trace.states,
            ¬ (state.cursor = boundary.cursor ∧
              state.phase = .fixup ∧
              state.focus.rootColor = .black))) ∨
        ∃ deficit, Nonempty
          (DeleteBoundaryConsumption trace boundary deficit)) := by
  have auxBST : BST auxTree := located.localBST wholeRB.1.1
  rcases Context.Locates.exists_maximal_node
      located auxBST nonempty with
    ⟨terminal, color, key, left, terminalLocated, keyMember, maximum,
      terminalWithin⟩
  have terminalLocal : RBLocal (.node color key left .nil) :=
    Context.Locates.localRB terminalLocated wholeRB
  have terminalNonempty : terminal.cursor ≠ [] := by
    intro empty
    have boundaryEmpty : boundary.cursor = [] := by
      apply Cursor.AtOrBelow.boundary_eq_nil
      simpa [empty] using terminalWithin
    exact boundaryNonempty boundaryEmpty
  have localKeys {after remaining : Tree}
      (finalEq : after = boundary.plug remaining)
      (keys : whole.keys.Perm (key :: after.keys)) :
      auxTree.keys.Perm (key :: remaining.keys) := by
    rw [located.1, finalEq] at keys
    exact cursorPlug_deleteKey_cancel
      (by simpa [Context.plug] using keys)
  cases color with
  | red =>
      have leftNil : left = .nil :=
        RBLocal.no_right_shape terminalLocal
      subst left
      rcases delete_located_redLeaf_complete_correct
          wholeRB terminalLocated with
        ⟨traceExists, afterRB, afterBST, keys⟩
      let trace := Classical.choice traceExists
      rcases terminalWithin with ⟨leading, terminalCursorEq⟩
      let remaining := Cursor.plug leading (.nil : Tree)
      have finalEq : terminal.plug (.nil : Tree) =
          boundary.plug remaining := by
        simp [Context.plug, terminalCursorEq, remaining,
          Cursor.plug_append]
      rcases trace.firstBoundaryConsumption_or_never
          boundary boundaryNonempty with never | reached
      · exact ⟨key, terminal.plug .nil, trace, keyMember, maximum,
          afterRB, afterBST, keys,
          Or.inl ⟨remaining, finalEq, localKeys finalEq keys, never⟩⟩
      · exact ⟨key, terminal.plug .nil, trace, keyMember, maximum,
          afterRB, afterBST, keys, Or.inr reached⟩
  | black =>
      rcases RBLocal.no_right_shape terminalLocal with
        leftNil | ⟨childKey, leftRed⟩
      · subst left
        rcases delete_located_blackLeaf_boundary_progress
            wholeRB terminalLocated terminalWithin boundaryNonempty with
          ⟨after, trace, afterRB, afterBST, keys, progress⟩
        rcases progress with internal | reached
        · rcases internal with ⟨never, remaining, finalEq⟩
          exact ⟨key, after, trace, keyMember, maximum, afterRB,
            afterBST, keys,
            Or.inl ⟨remaining, finalEq, localKeys finalEq keys, never⟩⟩
        · exact ⟨key, after, trace, keyMember, maximum, afterRB,
            afterBST, keys, Or.inr reached⟩
      · subst left
        rcases delete_located_black_with_redLeft_complete_correct
            wholeRB terminalLocated terminalNonempty with
          ⟨traceExists, afterRB, afterBST, keys⟩
        let trace := Classical.choice traceExists
        rcases terminalWithin with ⟨leading, terminalCursorEq⟩
        let replacement := Tree.node .black childKey .nil .nil
        let remaining := Cursor.plug leading replacement
        have finalEq : terminal.plug replacement =
            boundary.plug remaining := by
          simp [Context.plug, terminalCursorEq, remaining,
            replacement, Cursor.plug_append]
        rcases trace.firstBoundaryConsumption_or_never
            boundary boundaryNonempty with never | reached
        · exact ⟨key, terminal.plug replacement, trace, keyMember,
            maximum, afterRB, afterBST, keys,
            Or.inl ⟨remaining, finalEq, localKeys finalEq keys, never⟩⟩
        · exact ⟨key, terminal.plug replacement, trace, keyMember,
            maximum, afterRB, afterBST, keys, Or.inr reached⟩

/-- A finite sequence of genuine deletions of the current greatest auxiliary
    key.  Every internal constructor records its complete real trace and the
    literal next `R_z(coreTree, remaining)` input.  The only terminal
    constructors are exhaustion and the first boundary consumption of one trace. -/
inductive DeleteAuxMaximumIteration
    (height : Nat) (context : Context) (coreTree : Tree) (z : Rat)
    (core : ProtectedCore) :
    List Rat → Tree → Tree → Tree → Prop where
  | exhausted {whole auxTree : Tree}
      (input : DeleteAuxInput height whole context coreTree auxTree z core)
      (auxEmpty : auxTree = .nil) :
      DeleteAuxMaximumIteration height context coreTree z core
        [] whole auxTree whole
  | arrival {whole auxTree after : Tree} {key : Rat}
      {trace : DeleteTrace whole key after} {deficit : Tree}
      (input : DeleteAuxInput height whole context coreTree auxTree z core)
      (keyMember : key ∈ auxTree.keys)
      (maximum : ∀ candidate ∈ auxTree.keys, candidate ≤ key)
      (afterRB : RBTree after) (afterBST : BST after)
      (wholeKeys : whole.keys.Perm (key :: after.keys))
      (reached : Nonempty (DeleteBoundaryConsumption trace
        (deleteAuxRightContext context z coreTree) deficit)) :
      DeleteAuxMaximumIteration height context coreTree z core
        [key] whole auxTree after
  | cons {whole auxTree middle remaining finalWhole : Tree}
      {key : Rat} {keys : List Rat}
      (input : DeleteAuxInput height whole context coreTree auxTree z core)
      (keyMember : key ∈ auxTree.keys)
      (maximum : ∀ candidate ∈ auxTree.keys, candidate ≤ key)
      (trace : DeleteTrace whole key middle)
      (middleRB : RBTree middle) (middleBST : BST middle)
      (wholeKeys : whole.keys.Perm (key :: middle.keys))
      (middleEq : middle =
        context.plug (.node .red z coreTree remaining))
      (localKeys : auxTree.keys.Perm (key :: remaining.keys))
      (neverAtBoundary : ∀ state ∈ trace.states,
        ¬ (state.cursor =
          (deleteAuxRightContext context z coreTree).cursor ∧
          state.phase = .fixup ∧
          state.focus.rootColor = .black))
      (nextInput :
        DeleteAuxInput height middle context coreTree remaining z core)
      (tail : DeleteAuxMaximumIteration height context coreTree z core
        keys middle remaining finalWhole) :
      DeleteAuxMaximumIteration height context coreTree z core
        (key :: keys) whole auxTree finalWhole

theorem DeleteAuxMaximumIteration.deletedKeys_mem
    {height : Nat} {context : Context} {coreTree : Tree} {z : Rat}
    {core : ProtectedCore} {keys : List Rat}
    {whole auxTree finalWhole : Tree}
    (iteration : DeleteAuxMaximumIteration height context coreTree z core
      keys whole auxTree finalWhole) :
    ∀ key ∈ keys, key ∈ auxTree.keys := by
  induction iteration with
  | exhausted => simp
  | @arrival whole auxTree after key trace deficit input keyMember maximum
      afterRB afterBST wholeKeys reached =>
      intro candidate member
      have equal : candidate = key := by simpa using member
      subst candidate
      exact keyMember
  | @cons whole auxTree middle remaining finalWhole key keys input
      keyMember maximum trace middleRB middleBST wholeKeys middleEq
      localKeys neverAtBoundary nextInput tail induction =>
      intro candidate member
      simp only [List.mem_cons] at member
      rcases member with rfl | later
      · exact keyMember
      · apply localKeys.mem_iff.mpr
        exact List.mem_cons_of_mem _ (induction candidate later)

theorem DeleteAuxMaximumIteration.strictlyDescending
    {height : Nat} {context : Context} {coreTree : Tree} {z : Rat}
    {core : ProtectedCore} {keys : List Rat}
    {whole auxTree finalWhole : Tree}
    (iteration : DeleteAuxMaximumIteration height context coreTree z core
      keys whole auxTree finalWhole) :
    StrictlyDescending keys := by
  induction iteration with
  | exhausted => simp [StrictlyDescending]
  | arrival => simp [StrictlyDescending]
  | @cons whole auxTree middle remaining finalWhole key keys input
      keyMember maximum trace middleRB middleBST wholeKeys middleEq
      localKeys neverAtBoundary nextInput tail induction =>
      simp only [StrictlyDescending, List.pairwise_cons]
      constructor
      · intro later laterMember
        have remainingMember :=
          tail.deletedKeys_mem later laterMember
        have targetNodup :=
          localKeys.nodup_iff.mp
            (RedBlackRat.Construction.BST.keys_nodup input.auxRB.1)
        have keyNotRemaining :=
          (List.nodup_cons.mp targetNodup).1
        have laterNe : later ≠ key := by
          intro equal
          subst later
          exact keyNotRemaining remainingMember
        have laterInAux : later ∈ auxTree.keys :=
          localKeys.mem_iff.mpr (List.mem_cons_of_mem key remainingMember)
        have laterLe := maximum later laterInAux
        grind
      · exact induction

/-- Exact terminal information for an iteration.  In the arrival branch,
    `prefix` contains exactly the earlier greatest-key deletions and `trace`
    is the real deletion whose first boundary occurrence is retained. -/
def DeleteAuxIterationTerminal
    (height : Nat) (context : Context) (coreTree auxTree : Tree)
    (z : Rat) (core : ProtectedCore) (keys : List Rat)
    (finalWhole : Tree) : Prop :=
  (auxTree.keys.Perm keys ∧
    DeleteAuxInput height finalWhole context coreTree .nil z core) ∨
  ∃ (prior : List Rat) (currentWhole currentAux : Tree) (key : Rat)
      (trace : DeleteTrace currentWhole key finalWhole) (deficit : Tree),
    keys = prior ++ [key] ∧
    auxTree.keys.Perm (prior ++ currentAux.keys) ∧
    auxTree.keys.Perm (keys ++ currentAux.keys.erase key) ∧
    DeleteAuxInput height currentWhole context coreTree currentAux z core ∧
    key ∈ currentAux.keys ∧
    (∀ candidate ∈ currentAux.keys, candidate ≤ key) ∧
    RBTree finalWhole ∧ BST finalWhole ∧
    currentWhole.keys.Perm (key :: finalWhole.keys) ∧
    Nonempty (DeleteBoundaryConsumption trace
      (deleteAuxRightContext context z coreTree) deficit)

theorem DeleteAuxMaximumIteration.terminal
    {height : Nat} {context : Context} {coreTree : Tree} {z : Rat}
    {core : ProtectedCore} {keys : List Rat}
    {whole auxTree finalWhole : Tree}
    (iteration : DeleteAuxMaximumIteration height context coreTree z core
      keys whole auxTree finalWhole) :
    DeleteAuxIterationTerminal height context coreTree auxTree z core
      keys finalWhole := by
  induction iteration with
  | @exhausted whole auxTree input auxEmpty =>
      subst auxTree
      exact Or.inl ⟨by simp [Tree.keys], input⟩
  | @arrival whole auxTree after key trace deficit input keyMember maximum
      afterRB afterBST wholeKeys reached =>
      have exactKeys :
          auxTree.keys.Perm ([key] ++ auxTree.keys.erase key) := by
        simpa using List.perm_cons_erase keyMember
      exact Or.inr ⟨[], whole, auxTree, key, trace, deficit,
        by simp, List.Perm.refl _, exactKeys, input, keyMember, maximum,
        afterRB, afterBST, wholeKeys, reached⟩
  | @cons whole auxTree middle remaining finalWhole key keys input
      keyMember maximum trace middleRB middleBST wholeKeys middleEq
      localKeys neverAtBoundary nextInput tail induction =>
      rcases induction with exhausted | arrival
      · rcases exhausted with ⟨remainingKeys, finalInput⟩
        exact Or.inl ⟨localKeys.trans (remainingKeys.cons key), finalInput⟩
      · rcases arrival with
          ⟨prior, currentWhole, currentAux, lastKey, lastTrace, deficit,
            keysEq, remainingKeys, exactRemaining, currentInput, lastMember,
            lastMaximum,
            finalRB, finalBST, finalKeys, reached⟩
        refine Or.inr ⟨key :: prior, currentWhole, currentAux, lastKey,
          lastTrace, deficit, ?_, ?_, ?_, currentInput, lastMember,
          lastMaximum,
          finalRB, finalBST, finalKeys, reached⟩
        · simpa [keysEq]
        · have combined := localKeys.trans (remainingKeys.cons key)
          simpa [List.append_assoc] using combined
        · have combinedExact := localKeys.trans (exactRemaining.cons key)
          simpa [List.append_assoc] using combinedExact

/-- Before the first consuming edge, the complete real deletion traces form
    a local run.  The last deletion trace is deliberately kept separate. -/
theorem DeleteAuxMaximumIteration.prefixRun_positive
    {height : Nat} {context : Context} {coreTree : Tree} {z : Rat}
    {core : ProtectedCore} {keys : List Rat}
    {whole auxTree finalWhole : Tree}
    (iteration : DeleteAuxMaximumIteration height context coreTree z core
      keys whole auxTree finalWhole)
    (positive : 0 < height) :
    ∃ (prior : List Rat) (currentWhole currentAux : Tree) (key : Rat)
      (trace : DeleteTrace currentWhole key finalWhole) (deficit : Tree),
      keys = prior ++ [key] ∧
      LocalDeleteRun context prior whole currentWhole ∧
      auxTree.keys.Perm (prior ++ currentAux.keys) ∧
      auxTree.keys.Perm (keys ++ currentAux.keys.erase key) ∧
      DeleteAuxInput height currentWhole context coreTree currentAux z core ∧
      key ∈ currentAux.keys ∧
      (∀ candidate ∈ currentAux.keys, candidate ≤ key) ∧
      RBTree finalWhole ∧
      currentWhole.keys.Perm (key :: finalWhole.keys) ∧
      Nonempty (DeleteBoundaryConsumption trace
        (deleteAuxRightContext context z coreTree) deficit) := by
  induction iteration with
  | exhausted input auxEmpty =>
      have emptyHeight : BlackHeight .nil height := by
        simpa [auxEmpty] using input.auxBlackHeight
      have zero : height = 0 :=
        BlackHeight.unique emptyHeight .nil
      omega
  | @arrival whole auxTree after key trace deficit input keyMember maximum
      afterRB afterBST wholeKeys reached =>
      have exactKeys :
          auxTree.keys.Perm ([key] ++ auxTree.keys.erase key) := by
        simpa using List.perm_cons_erase keyMember
      exact ⟨[], whole, auxTree, key, trace, deficit,
        by simp, .nil input.globalRB, List.Perm.refl _, exactKeys,
        input, keyMember, maximum, afterRB, wholeKeys, reached⟩
  | @cons whole auxTree middle remaining finalWhole key keys input
      keyMember maximum trace middleRB middleBST wholeKeys middleEq
      localKeys neverAtBoundary nextInput tail induction =>
      rcases induction with
        ⟨prior, currentWhole, currentAux, lastKey, lastTrace, deficit,
          keysEq, tailRun, remainingKeys, exactRemaining, currentInput,
          lastMember, lastMaximum, finalRB, finalKeys, reached⟩
      have within : DeleteFixupWithin trace context :=
        input.maximum_no_consumption_within keyMember maximum
          trace neverAtBoundary
      refine ⟨key :: prior, currentWhole, currentAux, lastKey,
        lastTrace, deficit, ?_, ?_, ?_, ?_, currentInput, lastMember,
        lastMaximum, finalRB, finalKeys, reached⟩
      · simpa [keysEq]
      · exact LocalDeleteRun.cons input.globalRB trace within tailRun
      · have combined := localKeys.trans (remainingKeys.cons key)
        simpa [List.append_assoc] using combined
      · have combined := localKeys.trans (exactRemaining.cons key)
        simpa [List.append_assoc] using combined

/-- Well-founded iteration of `deleteMaximumProgress`.  The recursive call is
    justified by the exact local key permutation, hence the auxiliary-key
    length decreases by exactly one rather than by an external fuel. -/
theorem DeleteAuxInput.iterateMaximum
    {height : Nat} {whole : Tree} {context : Context}
    {coreTree auxTree : Tree} {z : Rat} {core : ProtectedCore}
    (input : DeleteAuxInput height whole context coreTree auxTree z core) :
    ∃ (keys : List Rat) (finalWhole : Tree),
      DeleteAuxMaximumIteration height context coreTree z core
        keys whole auxTree finalWhole := by
  by_cases auxEmpty : auxTree = .nil
  · exact ⟨[], whole, .exhausted input auxEmpty⟩
  · rcases input.deleteMaximumProgress auxEmpty with
      ⟨key, after, trace, keyMember, maximum, afterRB, afterBST,
        wholeKeys, progress⟩
    rcases progress with internal | reached
    · rcases internal with ⟨remaining, afterEq, localKeys, neverAtBoundary, nextInput⟩
      have decrease : remaining.keys.length < auxTree.keys.length := by
        have lengthEq := localKeys.length_eq
        simp only [List.length_cons] at lengthEq
        omega
      rcases nextInput.iterateMaximum with ⟨keys, finalWhole, tail⟩
      exact ⟨key :: keys, finalWhole,
        .cons input keyMember maximum trace afterRB afterBST wholeKeys
          afterEq localKeys neverAtBoundary nextInput tail⟩
    · rcases reached with ⟨deficit, arrival⟩
      exact ⟨[key], after,
        .arrival input keyMember maximum afterRB afterBST wholeKeys arrival⟩
termination_by auxTree.keys.length

/-- Packaged finite progress: a strictly decreasing real deletion program,
    all of its complete traces, and the exact exhausted/first-engagement result. -/
theorem DeleteAuxInput.iterateMaximumProgress
    {height : Nat} {whole : Tree} {context : Context}
    {coreTree auxTree : Tree} {z : Rat} {core : ProtectedCore}
    (input : DeleteAuxInput height whole context coreTree auxTree z core) :
    ∃ (keys : List Rat) (finalWhole : Tree),
      StrictlyDescending keys ∧
      DeleteAuxMaximumIteration height context coreTree z core
        keys whole auxTree finalWhole ∧
      DeleteAuxIterationTerminal height context coreTree auxTree z core
        keys finalWhole := by
  rcases input.iterateMaximum with ⟨keys, finalWhole, iteration⟩
  exact ⟨keys, finalWhole, iteration.strictlyDescending,
    iteration, iteration.terminal⟩
/-- A positive-height auxiliary subtree cannot be empty: its certified black
    height would then be both positive and zero. -/
theorem DeleteAuxInput.positive_aux_nonempty
    {height : Nat} {whole : Tree} {context : Context}
    {coreTree auxTree : Tree} {z : Rat} {core : ProtectedCore}
    (input : DeleteAuxInput height whole context coreTree auxTree z core)
    (positive : 0 < height) : auxTree ≠ .nil := by
  intro empty
  subst auxTree
  have zero : height = 0 :=
    RedBlackRat.CLRS.BlackHeight.unique input.auxBlackHeight .nil
  omega

/-- At positive height the real maximum-key iteration terminates at its
    first genuine boundary-consuming event, not at exhaustion. -/
theorem DeleteAuxInput.iterateMaximumProgress_positive
    {height : Nat} {whole : Tree} {context : Context}
    {coreTree auxTree : Tree} {z : Rat} {core : ProtectedCore}
    (input : DeleteAuxInput height whole context coreTree auxTree z core)
    (positive : 0 < height) :
    ∃ (keys : List Rat) (finalWhole : Tree),
      StrictlyDescending keys ∧
      DeleteAuxMaximumIteration height context coreTree z core
        keys whole auxTree finalWhole ∧
      ∃ (prior : List Rat) (currentWhole currentAux : Tree) (key : Rat)
          (trace : DeleteTrace currentWhole key finalWhole) (deficit : Tree),
        keys = prior ++ [key] ∧
        auxTree.keys.Perm (prior ++ currentAux.keys) ∧
        auxTree.keys.Perm (keys ++ currentAux.keys.erase key) ∧
        DeleteAuxInput height currentWhole context coreTree currentAux z core ∧
        key ∈ currentAux.keys ∧
        (∀ candidate ∈ currentAux.keys, candidate ≤ key) ∧
        RBTree finalWhole ∧ BST finalWhole ∧
        currentWhole.keys.Perm (key :: finalWhole.keys) ∧
        Nonempty (DeleteBoundaryConsumption trace
          (deleteAuxRightContext context z coreTree) deficit) := by
  rcases input.iterateMaximumProgress with
    ⟨keys, finalWhole, descending, iteration, terminal⟩
  rcases terminal with exhausted | consumed
  · exact False.elim ((exhausted.2.positive_aux_nonempty positive) rfl)
  · exact ⟨keys, finalWhole, descending, iteration, consumed⟩

def deleteAuxFirstPushedState (key z : Rat) (context : Context)
    (coreTree deficit : Tree) : DeleteState :=
  ⟨key, .node .red z (coreTree.recolor .red) deficit,
    context.cursor, .fixup⟩

def deleteAuxFirstExitState (key z : Rat) (context : Context)
    (coreTree deficit : Tree) : DeleteState :=
  ⟨key,
    context.plug (.node .black z (coreTree.recolor .red) deficit),
    [], .rootFinalize⟩

/-- The two local rules asserted by manuscript Section 4.3 are exact
    constructors of the implemented deletion semantics. -/
theorem deleteAux_firstBoundary_transitions
    {height : Nat} {key z c : Rat} {context : Context}
    {left right deficit : Tree}
    (leftShape : IsE height left) (rightShape : IsE height right)
    (deficitBlack : deficit.rootColor = .black)
    (parent : HasBlackParentContext context) :
    DeleteBoundaryTransition .pushBlackRight
        ⟨key, deficit,
          Frame.right .red z (.node .black c left right) ::
            context.cursor, .fixup⟩
        (deleteAuxFirstPushedState key z context
          (.node .black c left right) deficit) ∧
      DeleteBoundaryTransition .redFocus
        (deleteAuxFirstPushedState key z context
          (.node .black c left right) deficit)
        (deleteAuxFirstExitState key z context
          (.node .black c left right) deficit) := by
  constructor
  · simpa [deleteAuxFirstPushedState, Tree.recolor] using
      (DeleteBoundaryTransition.pushBlackRight
        (key := key) (focus := deficit) (parentColor := Color.red)
        (parentKey := z) (sibling := Tree.node .black c left right)
        (outer := context.cursor) deficitBlack rfl
        rightShape.rootBlack leftShape.rootBlack)
  · rcases parent with ⟨frame, outer, cursorEq, _⟩
    simpa [deleteAuxFirstPushedState, deleteAuxFirstExitState,
      Context.plug, cursorEq, Tree.recolor] using
      (DeleteBoundaryTransition.redFocus
        (key := key) (focusKey := z)
        (left := Tree.node .red c left right) (right := deficit)
        (frame := frame) (outer := outer))

/-- At the first positive-height DeleteAux boundary, the protected E-root is
    black with black-rooted children. Any actual consuming CLRS edge is
    therefore the black-sibling/two-black-nephews right-hand case. -/
theorem DeleteAuxInput.force_first_boundary_rule
    {height : Nat} {whole after : Tree} {context : Context}
    {coreTree auxTree deficit : Tree} {z key : Rat}
    {core : ProtectedCore} {trace : DeleteTrace whole key after}
    (input : DeleteAuxInput (height + 1) whole context
      coreTree auxTree z core)
    (event : DeleteBoundaryConsumption trace
      (deleteAuxRightContext context z coreTree) deficit) :
    event.occurrence.rule = .pushBlackRight := by
  cases event with
  | mk occurrence atBoundary focusBlack consumesFrame firstConsumption =>
      cases occurrence with
      | mk rule boundary next beforeStates afterStates decomposition transition =>
          cases input.coreShape with
          | succ leftShape rightShape =>
              have atCursor := atBoundary.2.2.1
              have atFocus := atBoundary.2.1
              have leftBlack := leftShape.rootBlack
              have rightBlack := rightShape.rootBlack
              cases transition <;>
                simp_all [deleteAuxRightContext, Frame.left, Frame.right,
                  Tree.rootColor] <;>
                try {
                  change DeleteBoundaryRule.redFocus.ConsumesFrame at consumesFrame
                  exact False.elim (consumesFrame.2 rfl)
                } <;>
                grind
/-- The next state of the first consuming edge is the literal manuscript
    pushed state; this follows from real-step determinism, not tree isomorphism. -/
theorem DeleteAuxInput.first_boundary_next
    {height : Nat} {whole after : Tree} {context : Context}
    {coreTree auxTree deficit : Tree} {z key : Rat}
    {core : ProtectedCore} {trace : DeleteTrace whole key after}
    (input : DeleteAuxInput (height + 1) whole context
      coreTree auxTree z core)
    (event : DeleteBoundaryConsumption trace
      (deleteAuxRightContext context z coreTree) deficit) :
    ∃ c left right,
      coreTree = .node .black c left right ∧
      IsE height left ∧ IsE height right ∧
      event.occurrence.boundary =
        ⟨key, deficit, (deleteAuxRightContext context z coreTree).cursor,
          .fixup⟩ ∧
      event.occurrence.next =
        deleteAuxFirstPushedState key z context coreTree deficit := by
  cases event with
  | mk occurrence atBoundary focusBlack consumesFrame firstConsumption =>
      cases occurrence with
      | mk rule boundary next beforeStates afterStates decomposition transition =>
          cases input.coreShape with
          | @succ _ c left right leftShape rightShape =>
              change boundary.deletedKey = key ∧ boundary.focus = deficit ∧
                boundary.cursor =
                  (deleteAuxRightContext context z
                    (.node .black c left right)).cursor ∧
                boundary.phase = .fixup at atBoundary
              change boundary.focus.rootColor = .black at focusBlack
              have boundaryEq : boundary =
                  ⟨key, deficit,
                    (deleteAuxRightContext context z
                      (.node .black c left right)).cursor, .fixup⟩ := by
                cases boundary with
                | mk deleted focus cursor phase =>
                    rcases atBoundary with ⟨hkey, hfocus, hcursor, hphase⟩
                    cases hkey; cases hfocus; cases hcursor; cases hphase
                    rfl
              have deficitBlack : deficit.rootColor = .black := by
                rw [← atBoundary.2.1]
                exact focusBlack
              have expected :=
                (deleteAux_firstBoundary_transitions
                  (key := key) (z := z) (c := c) (context := context)
                  (left := left) (right := right) (deficit := deficit)
                  leftShape rightShape deficitBlack input.hasBlackParent).1
              have expectedStep : DeleteStep boundary
                  (deleteAuxFirstPushedState key z context
                    (.node .black c left right) deficit) := by
                rw [boundaryEq]
                exact expected.toDeleteStep
              have nextEq := DeleteStep.deterministic
                transition.toDeleteStep expectedStep
              exact ⟨c, left, right, rfl, leftShape, rightShape,
                boundaryEq, nextEq⟩
/-- The already-given trace completes from the pushed state to the literal
    first-boundary result; the mandatory global root recolor is inert. -/
theorem DeleteAuxInput.first_boundary_final_layout
    {height : Nat} {whole after : Tree} {context : Context}
    {coreTree auxTree deficit : Tree} {z key : Rat}
    {core : ProtectedCore} {trace : DeleteTrace whole key after}
    (input : DeleteAuxInput (height + 1) whole context
      coreTree auxTree z core)
    (event : DeleteBoundaryConsumption trace
      (deleteAuxRightContext context z coreTree) deficit) :
    ∃ c left right,
      coreTree = .node .black c left right ∧
      IsE height left ∧ IsE height right ∧
      after = context.plug
        (.node .black z (.node .red c left right) deficit) := by
  rcases input.first_boundary_next event with
    ⟨c, left, right, coreEq, leftShape, rightShape, boundaryEq, nextEq⟩
  subst coreTree
  let finalTree : Tree :=
    context.plug (.node .black z (.node .red c left right) deficit)
  have cursorRootBlack : Cursor.RootBlack context.cursor := by
    apply Cursor.rootBlack_of_plug
      (focus := .node .red z (.node .black c left right) auxTree)
    change (context.plug (.node .red z
      (.node .black c left right) auxTree)).rootColor = .black
    rw [← input.located.1]
    exact input.globalRB.2
  have finalRootBlack : finalTree.rootColor = .black := by
    apply cursorRootBlack.plug
    intro empty
    simp [finalTree, Context.plug, empty, Tree.rootColor]
  have finalRecolor : finalTree.recolor .black = finalTree :=
    Tree.recolor_black_eq_of_rootColor finalRootBlack
  have deficitBlack : deficit.rootColor = .black := by
    rw [← event.atBoundary.2.1]
    exact event.focusBlack
  have redTransition :=
    (deleteAux_firstBoundary_transitions
      (key := key) (z := z) (c := c) (context := context)
      (left := left) (right := right) (deficit := deficit)
      leftShape rightShape deficitBlack input.hasBlackParent).2
  let pushed := deleteAuxFirstPushedState key z context
    (.node .black c left right) deficit
  have realChain :
      DeleteChain (pushed :: event.occurrence.afterStates) := by
    dsimp only [pushed]
    rw [← nextEq]
    exact event.occurrence.nextCompletion.chain
  have realEnds :
      (pushed :: event.occurrence.afterStates).getLast? =
        some (DeleteState.finished after key) := by
    dsimp only [pushed]
    rw [← nextEq]
    have traceEnds := trace.ends
    rw [event.occurrence.decomposition] at traceEnds
    simpa using traceEnds
  have finalStep : DeleteStep
      (deleteAuxFirstExitState key z context
        (.node .black c left right) deficit)
      (DeleteState.finished finalTree key) := by
    have step := (DeleteStep.finalizeRoot
      (key := key) (tree := finalTree))
    rw [finalRecolor] at step
    simpa [deleteAuxFirstExitState, finalTree, Context.plug,
      DeleteState.finished, Tree.recolor] using step
  let expectedCompletion : DeleteCompletion pushed :=
    ((DeleteCompletion.finished finalTree key).prepend finalStep).prepend
      redTransition.toDeleteStep
  have afterEq : after = finalTree :=
    DeleteChain.finished_unique realChain expectedCompletion.chain
      rfl rfl realEnds expectedCompletion.ends
  exact ⟨c, left, right, rfl, leftShape, rightShape, afterEq⟩
/-- The remaining auxiliary subtree has lost exactly one black level after
    the first genuine boundary repair. -/
theorem DeleteAuxInput.first_boundary_deficit_height
    {height : Nat} {whole after : Tree} {context : Context}
    {coreTree auxTree deficit : Tree} {z key : Rat}
    {core : ProtectedCore} {trace : DeleteTrace whole key after}
    (input : DeleteAuxInput (height + 1) whole context
      coreTree auxTree z core)
    (afterRB : RBTree after)
    (event : DeleteBoundaryConsumption trace
      (deleteAuxRightContext context z coreTree) deficit) :
    BlackHeight deficit height := by
  rcases input.first_boundary_final_layout event with
    ⟨c, left, right, coreEq, leftShape, rightShape, finalEq⟩
  subst coreTree
  let finalLocal : Tree :=
    .node .black z (.node .red c left right) deficit
  have finalBST : BST (context.cursor.plug finalLocal) := by
    change BST (context.plug finalLocal)
    rw [← finalEq]
    exact afterRB.1.1
  have finalFits : Cursor.FitsAt context.cursor context.interval
      finalLocal :=
    Cursor.FitsAt.of_plugBST input.located.2 finalBST
  have finalLocated : context.Locates after finalLocal := by
    constructor
    · exact finalEq
    · exact finalFits
  have finalRB : RBLocal finalLocal :=
    Context.Locates.localRB finalLocated afterRB
  rcases finalRB.2.2 with ⟨localHeight, balanced⟩
  change BlackHeight
    (.node .black z (.node .red c left right) deficit)
    localHeight at balanced
  cases balanced with
  | black leftHeight rightHeight =>
      cases leftHeight with
      | red leftAt rightAt =>
          have heightEq : height = _ :=
            BlackHeight.unique leftShape.blackHeight leftAt
          rw [heightEq]
          exact rightHeight
/-- The second repair edge is adjacent to the consuming edge in that same
    deletion trace, rather than merely being a separately possible step. -/
theorem DeleteAuxInput.first_boundary_redFocus_adjacent
    {height : Nat} {whole after : Tree} {context : Context}
    {coreTree auxTree deficit : Tree} {z key : Rat}
    {core : ProtectedCore} {trace : DeleteTrace whole key after}
    (input : DeleteAuxInput (height + 1) whole context
      coreTree auxTree z core)
    (event : DeleteBoundaryConsumption trace
      (deleteAuxRightContext context z coreTree) deficit) :
    ∃ remaining,
      event.occurrence.afterStates =
        deleteAuxFirstExitState key z context coreTree deficit :: remaining := by
  rcases input.first_boundary_next event with
    ⟨c, left, right, coreEq, leftShape, rightShape, boundaryEq, nextEq⟩
  subst coreTree
  have deficitBlack : deficit.rootColor = .black := by
    rw [← event.atBoundary.2.1]
    exact event.focusBlack
  have expected :=
    (deleteAux_firstBoundary_transitions
      (key := key) (z := z) (c := c) (context := context)
      (left := left) (right := right) (deficit := deficit)
      leftShape rightShape deficitBlack input.hasBlackParent).2.toDeleteStep
  have realChain : DeleteChain
      (deleteAuxFirstPushedState key z context
        (.node .black c left right) deficit ::
          event.occurrence.afterStates) := by
    rw [← nextEq]
    exact event.occurrence.nextCompletion.chain
  have realEnds :
      (deleteAuxFirstPushedState key z context
        (.node .black c left right) deficit ::
          event.occurrence.afterStates).getLast? =
        some (DeleteState.finished after key) := by
    rw [← nextEq]
    have traceEnds := trace.ends
    rw [event.occurrence.decomposition] at traceEnds
    simpa using traceEnds
  cases tailEq : event.occurrence.afterStates with
  | nil =>
      simp [tailEq, deleteAuxFirstPushedState,
        DeleteState.finished] at realEnds
  | cons next remaining =>
      have chain : DeleteChain
          (deleteAuxFirstPushedState key z context
            (.node .black c left right) deficit :: next :: remaining) := by
        simpa [tailEq] using realChain
      cases chain with
      | cons realStep _ =>
          have nextEq' := DeleteStep.deterministic realStep expected
          subst next
          exact ⟨remaining, rfl⟩
/-- The finite first-boundary stage, retaining the exact trace that consumes
    the boundary and the original protected-node identities. -/
structure DeleteAuxFirstStage
    (height : Nat) (whole : Tree) (context : Context)
    (coreTree auxTree : Tree) (z : Rat) (core : ProtectedCore) : Type where
  keys : List Rat
  finalWhole : Tree
  descending : StrictlyDescending keys
  iteration : DeleteAuxMaximumIteration (height + 1) context coreTree z core
    keys whole auxTree finalWhole
  prior : List Rat
  currentWhole : Tree
  currentAux : Tree
  prefixRun : LocalDeleteRun context prior whole currentWhole
  deletedKey : Rat
  trace : DeleteTrace currentWhole deletedKey finalWhole
  deficit : Tree
  keysEq : keys = prior ++ [deletedKey]
  auxiliaryAccounting : auxTree.keys.Perm (prior ++ currentAux.keys)
  exactAccounting :
    auxTree.keys.Perm (keys ++ currentAux.keys.erase deletedKey)
  currentInput : DeleteAuxInput (height + 1) currentWhole context
    coreTree currentAux z core
  deletedIsAuxiliary : deletedKey ∈ currentAux.keys
  deletedIsMaximum :
    ∀ candidate ∈ currentAux.keys, candidate ≤ deletedKey
  finalRB : RBTree finalWhole
  wholeKeys : currentWhole.keys.Perm (deletedKey :: finalWhole.keys)
  event : DeleteBoundaryConsumption trace
    (deleteAuxRightContext context z coreTree) deficit
  forcedRule : event.occurrence.rule = .pushBlackRight
  pushedEq : event.occurrence.next =
    deleteAuxFirstPushedState deletedKey z context coreTree deficit
  afterBoundaryStates : List DeleteState
  afterStatesEq : event.occurrence.afterStates =
    deleteAuxFirstExitState deletedKey z context coreTree deficit ::
      afterBoundaryStates
  deficitBlackHeight : BlackHeight deficit height
  c : Rat
  left : Tree
  right : Tree
  coreEq : coreTree = .node .black c left right
  leftShape : IsE height left
  rightShape : IsE height right
  finalTreeEq : finalWhole = context.plug
    (.node .black z (.node .red c left right) deficit)

/-- The consuming deletion itself remains within the original local
    context: its earlier fixup states are localized by the maximal-black-leaf
    bridge, and its only later fixup state is the real pushed state. -/
theorem DeleteAuxFirstStage.lastTraceWithin
    {height : Nat} {whole : Tree} {context : Context}
    {coreTree auxTree : Tree} {z : Rat} {core : ProtectedCore}
    (stage : DeleteAuxFirstStage height whole context
      coreTree auxTree z core) :
    DeleteFixupWithin stage.trace context := by
  let boundary := deleteAuxRightContext context z coreTree
  have auxLocated : boundary.Locates stage.currentWhole
      stage.currentAux := by
    constructor
    · simpa [boundary, deleteAuxRightContext, Context.plug,
        Cursor.plug, Frame.right, Frame.plug] using
        stage.currentInput.located.1
    · exact stage.currentInput.located.2.rightChild
        stage.currentInput.localRB.1
  have boundaryNonempty : boundary.cursor ≠ [] := by
    simp [boundary, deleteAuxRightContext]
  have prefixWithin := delete_maximal_consumption_prefix_within
    stage.currentInput.globalRB auxLocated stage.deletedIsAuxiliary
    stage.deletedIsMaximum boundaryNonempty stage.trace stage.event
  have suffixChain : DeleteChain
      (deleteAuxFirstPushedState stage.deletedKey z context
        coreTree stage.deficit ::
       deleteAuxFirstExitState stage.deletedKey z context
        coreTree stage.deficit :: stage.afterBoundaryStates) := by
    have chain : DeleteChain
        (stage.event.occurrence.next ::
          stage.event.occurrence.afterStates) :=
      stage.event.occurrence.nextCompletion.chain
    simpa only [stage.pushedEq, stage.afterStatesEq] using chain
  have afterNoFixup :
      ∀ state ∈
        deleteAuxFirstExitState stage.deletedKey z context
          coreTree stage.deficit :: stage.afterBoundaryStates,
        state.phase ≠ .fixup :=
    suffixChain.tail.no_fixup_after_rootFinalize rfl rfl
  have outerWithin : Cursor.AtOrBelow context.cursor
      boundary.cursor := by
    exact (Cursor.AtOrBelow.refl context.cursor).cons
      (Frame.right .red z coreTree)
  intro state member phase
  rw [stage.event.occurrence.decomposition,
    stage.pushedEq, stage.afterStatesEq] at member
  simp only [List.mem_append, List.mem_cons] at member
  rcases member with before | atBoundary | atPushed | afterPushed
  · exact outerWithin.trans
      (prefixWithin state (by simp [before]) phase)
  · subst state
    exact outerWithin.trans
      (prefixWithin _ (by simp) phase)
  · subst state
    exact Cursor.AtOrBelow.refl context.cursor
  · exact False.elim
      ((afterNoFixup state (by simpa using afterPushed)) phase)

theorem DeleteAuxFirstStage.localRun
    {height : Nat} {whole : Tree} {context : Context}
    {coreTree auxTree : Tree} {z : Rat} {core : ProtectedCore}
    (stage : DeleteAuxFirstStage height whole context
      coreTree auxTree z core) :
    LocalDeleteRun context stage.keys whole stage.finalWhole := by
  have last : LocalDeleteRun context [stage.deletedKey]
      stage.currentWhole stage.finalWhole :=
    .cons stage.currentInput.globalRB stage.trace stage.lastTraceWithin
      (.nil stage.finalRB)
  rw [stage.keysEq]
  exact stage.prefixRun.append last

/-- The consuming deletion removes exactly its selected auxiliary key;
    recoloring the protected core does not change its keys. -/
theorem DeleteAuxFirstStage.deficitKeys
    {height : Nat} {whole : Tree} {context : Context}
    {coreTree auxTree : Tree} {z : Rat} {core : ProtectedCore}
    (stage : DeleteAuxFirstStage height whole context
      coreTree auxTree z core) :
    stage.currentAux.keys.Perm
      (stage.deletedKey :: stage.deficit.keys) := by
  have localPerm :
      (Tree.node .red z coreTree stage.currentAux).keys.Perm
        (stage.deletedKey ::
          (Tree.node .black z
            (.node .red stage.c stage.left stage.right)
            stage.deficit).keys) := by
    apply cursorPlug_deleteKey_cancel
    have keys := stage.wholeKeys
    rw [stage.currentInput.located.1, stage.finalTreeEq] at keys
    simpa [Context.plug] using keys
  have recoloredKeys :
      (Tree.node .red stage.c stage.left stage.right).keys =
        coreTree.keys := by
    calc
      (Tree.node .red stage.c stage.left stage.right).keys =
          (Tree.node .black stage.c stage.left stage.right).keys := by
            simp [Tree.keys]
      _ = coreTree.keys := congrArg Tree.keys stage.coreEq.symm
  let fixedKeys := z :: coreTree.keys
  have beforeEq :
      fixedKeys ++ stage.currentAux.keys =
        (Tree.node .red z coreTree stage.currentAux).keys := by
    simp [fixedKeys, Tree.keys]
  have afterEq :
      (Tree.node .black z
        (.node .red stage.c stage.left stage.right)
        stage.deficit).keys =
        fixedKeys ++ stage.deficit.keys := by
    change z ::
        ((Tree.node .red stage.c stage.left stage.right).keys ++
          stage.deficit.keys) = fixedKeys ++ stage.deficit.keys
    simp [fixedKeys, recoloredKeys]
  have moved :
      (stage.deletedKey :: (fixedKeys ++ stage.deficit.keys)).Perm
        (fixedKeys ++ (stage.deletedKey :: stage.deficit.keys)) := by
    simpa [List.append_assoc] using
      (List.perm_append_comm
        (l₁ := [stage.deletedKey]) (l₂ := fixedKeys)).append_right
          stage.deficit.keys
  have normalized :
      (fixedKeys ++ stage.currentAux.keys).Perm
        (fixedKeys ++ (stage.deletedKey :: stage.deficit.keys)) :=
    (List.Perm.of_eq beforeEq).trans
      (localPerm.trans ((List.Perm.of_eq (congrArg
        (stage.deletedKey :: ·) afterEq)).trans moved))
  exact (List.perm_append_left_iff fixedKeys).mp normalized

theorem DeleteAuxFirstStage.allAuxKeys
    {height : Nat} {whole : Tree} {context : Context}
    {coreTree auxTree : Tree} {z : Rat} {core : ProtectedCore}
    (stage : DeleteAuxFirstStage height whole context
      coreTree auxTree z core) :
    auxTree.keys.Perm (stage.keys ++ stage.deficit.keys) := by
  have combined := stage.auxiliaryAccounting.trans
    (stage.deficitKeys.append_left stage.prior)
  simpa [stage.keysEq, List.append_assoc] using combined

/-- Positive-height maximum-key deletion reaches the literal F-stage through
    finite, genuine CLRS traces and the first boundary-consuming edge. -/
theorem DeleteAuxInput.exists_first_boundary_stage
    {height : Nat} {whole : Tree} {context : Context}
    {coreTree auxTree : Tree} {z : Rat} {core : ProtectedCore}
    (input : DeleteAuxInput (height + 1) whole context
      coreTree auxTree z core) :
    Nonempty (DeleteAuxFirstStage height whole context
      coreTree auxTree z core) := by
  rcases input.iterateMaximum with ⟨keys, finalWhole, iteration⟩
  have descending := iteration.strictlyDescending
  rcases iteration.prefixRun_positive (by omega) with
    ⟨prior, currentWhole, currentAux, key, trace, deficit,
      keysEq, prefixRun, auxiliaryAccounting, exactAccounting,
      currentInput, keyMember, maximum, finalRB, wholeKeys,
      ⟨event⟩⟩
  rcases currentInput.first_boundary_final_layout event with
    ⟨c, left, right, coreEq, leftShape, rightShape, finalEq⟩
  rcases currentInput.first_boundary_next event with
    ⟨c', left', right', coreEq', leftShape', rightShape',
      boundaryEq, pushedEq⟩
  rcases currentInput.first_boundary_redFocus_adjacent event with
    ⟨remaining, afterStatesEq⟩
  exact ⟨{
    keys := keys
    finalWhole := finalWhole
    descending := descending
    iteration := iteration
    prior := prior
    currentWhole := currentWhole
    currentAux := currentAux
    prefixRun := prefixRun
    deletedKey := key
    trace := trace
    deficit := deficit
    keysEq := keysEq
    auxiliaryAccounting := auxiliaryAccounting
    exactAccounting := exactAccounting
    currentInput := currentInput
    deletedIsAuxiliary := keyMember
    deletedIsMaximum := maximum
    finalRB := finalRB
    wholeKeys := wholeKeys
    event := event
    forcedRule := currentInput.force_first_boundary_rule event
    pushedEq := pushedEq
    afterBoundaryStates := remaining
    afterStatesEq := afterStatesEq
    deficitBlackHeight :=
      currentInput.first_boundary_deficit_height finalRB event
    c := c
    left := left
    right := right
    coreEq := coreEq
    leftShape := leftShape
    rightShape := rightShape
    finalTreeEq := finalEq
  }⟩

/-- Exact proof obligation for the first boundary propagation in Section
    4.3.  The two adjacent edges are the genuine `pushBlackRight` edge and
    the following, distinct, `redFocus` edge of one complete trace. -/
structure DeleteAuxFirstBoundary
    (height : Nat) (context : Context) (coreTree : Tree) (z : Rat)
    {before : Tree} {deletedKey : Rat} {after : Tree}
    (trace : DeleteTrace before deletedKey after) where
  currentAux : Tree
  beforeRB : RBTree before
  currentLocated : context.Locates before
    (.node .red z coreTree currentAux)
  currentAuxRB : RBLocal currentAux
  currentAuxBlackHeight : BlackHeight currentAux (height + 1)
  deletedIsAuxiliary : deletedKey ∈ currentAux.keys
  deletedIsMaximum :
    ∀ candidate ∈ currentAux.keys, candidate ≤ deletedKey
  deficit : Tree
  deficitBlackHeight : BlackHeight deficit height
  arrival : DeleteBoundaryConsumption trace
    (deleteAuxRightContext context z coreTree) deficit
  forcedRule : arrival.occurrence.rule = .pushBlackRight
  pushedEq : arrival.occurrence.next =
    deleteAuxFirstPushedState deletedKey z context coreTree deficit
  afterBoundaryStates : List DeleteState
  afterStatesEq : arrival.occurrence.afterStates =
    deleteAuxFirstExitState deletedKey z context coreTree deficit ::
      afterBoundaryStates
  redFocusTransition : DeleteBoundaryTransition .redFocus
    (deleteAuxFirstPushedState deletedKey z context coreTree deficit)
    (deleteAuxFirstExitState deletedKey z context coreTree deficit)
  fixupWithin : DeleteFixupWithin trace context
  resultLayout : DeleteAuxFLayout (height + 1) coreTree z deficit
    (.node .black z (coreTree.recolor .red) deficit)
  finalTreeEq : after =
    context.plug (.node .black z (coreTree.recolor .red) deficit)

/-- Exact current shape for the recursive manuscript transition. -/
def DeleteAuxRecursiveTree (z c : Rat) (left right auxTree : Tree) : Tree :=
  .node .black z (.node .red c left right) auxTree

/-- The literal recursive F-state, with an arbitrary accumulated outer
    context.  These fields are consequences of the first-boundary stage;
    they add no restriction to the original DeleteAux input. -/
structure DeleteAuxRecursiveInput (height : Nat) (whole : Tree)
    (context : Context) (z c : Rat)
    (left right auxTree : Tree) : Prop where
  globalRB : RBTree whole
  located : context.Locates whole
    (DeleteAuxRecursiveTree z c left right auxTree)
  leftShape : IsE height left
  rightShape : IsE height right
  auxBlackHeight : BlackHeight auxTree height

theorem DeleteAuxRecursiveInput.localRB
    {height : Nat} {whole : Tree} {context : Context}
    {z c : Rat} {left right auxTree : Tree}
    (input : DeleteAuxRecursiveInput height whole context z c
      left right auxTree) :
    RBLocal (DeleteAuxRecursiveTree z c left right auxTree) :=
  Context.Locates.localRB input.located input.globalRB

/-- An internal complete deletion leaves every literal F-frame unchanged,
    including the accumulated outer context. -/
theorem DeleteAuxRecursiveInput.of_noBoundaryResult
    {height : Nat} {whole after : Tree} {context : Context}
    {z c : Rat} {left right auxTree remaining : Tree}
    (input : DeleteAuxRecursiveInput height whole context z c
      left right auxTree)
    (afterRB : RBTree after)
    (finalEq : after = context.plug
      (DeleteAuxRecursiveTree z c left right remaining)) :
    DeleteAuxRecursiveInput height after context z c
      left right remaining := by
  let finalLocal := DeleteAuxRecursiveTree z c left right remaining
  have finalBST : BST (context.cursor.plug finalLocal) := by
    change BST (context.plug finalLocal)
    rw [← finalEq]
    exact afterRB.1.1
  have finalFits : Cursor.FitsAt context.cursor context.interval
      finalLocal :=
    Cursor.FitsAt.of_plugBST input.located.2 finalBST
  have finalLocated : context.Locates after finalLocal :=
    ⟨finalEq, finalFits⟩
  have finalLocalRB : RBLocal finalLocal :=
    Context.Locates.localRB finalLocated afterRB
  have remainingHeight : BlackHeight remaining height := by
    rcases finalLocalRB.2.2 with ⟨n, balanced⟩
    change BlackHeight
      (.node .black z (.node .red c left right) remaining) n
      at balanced
    cases balanced with
    | black siblingHeight remainingAt =>
        cases siblingHeight with
        | red leftAt rightAt =>
            have heightEq : height = _ :=
              BlackHeight.unique input.leftShape.blackHeight leftAt
            rw [heightEq]
            exact remainingAt
  exact ⟨afterRB, finalLocated, input.leftShape,
    input.rightShape, remainingHeight⟩

def deleteAuxRecursiveRightContext (context : Context) (z c : Rat)
    (left right : Tree) : Context :=
  { cursor :=
      Frame.right .black z (.node .red c left right) :: context.cursor
    interval := context.interval.rightOf z }

/-- The localized auxiliary subtree of a recursive F-state is itself
    locally red-black; this is derived from global legality. -/
theorem DeleteAuxRecursiveInput.auxRB
    {height : Nat} {whole : Tree} {context : Context}
    {z c : Rat} {left right auxTree : Tree}
    (input : DeleteAuxRecursiveInput height whole context z c
      left right auxTree) : RBLocal auxTree := by
  let boundary := deleteAuxRecursiveRightContext context z c left right
  have auxLocated : boundary.Locates whole auxTree := by
    constructor
    · simpa [boundary, deleteAuxRecursiveRightContext,
        DeleteAuxRecursiveTree, Context.plug, Cursor.plug,
        Frame.right, Frame.plug] using input.located.1
    · exact input.located.2.rightChild input.localRB.1
  exact Context.Locates.localRB auxLocated input.globalRB

def deleteAuxRecursiveBoundaryState (key z c : Rat)
    (context : Context) (left right deficit : Tree) : DeleteState :=
  ⟨key, deficit,
    Frame.right .black z (.node .red c left right) :: context.cursor,
    .fixup⟩

def deleteAuxAfterRedSiblingState (key z c : Rat)
    (context : Context) (left right deficit : Tree) : DeleteState :=
  ⟨key, deficit,
    Frame.right .red z right ::
      Frame.right .black c left :: context.cursor,
    .fixup⟩

def deleteAuxAfterPushState (key z c : Rat)
    (context : Context) (left right deficit : Tree) : DeleteState :=
  ⟨key, .node .red z (right.recolor .red) deficit,
    Frame.right .black c left :: context.cursor, .fixup⟩

def DeleteAuxRecursiveResult (z c : Rat)
    (left right deficit : Tree) : Tree :=
  .node .black c left
    (.node .black z (right.recolor .red) deficit)

def deleteAuxRecursiveExitState (key z c : Rat)
    (context : Context) (left right deficit : Tree) : DeleteState :=
  ⟨key, context.plug (DeleteAuxRecursiveResult z c left right deficit),
    [], .rootFinalize⟩

/-- The three local rules asserted by manuscript Section 4.4 are exact
    consecutive rule shapes in the implemented deletion semantics.  The
    separate trace obligation records that they really occur adjacently in
    one complete deletion. -/
theorem deleteAux_recursiveBoundary_transitions
    {height : Nat} {key z c : Rat} {context : Context}
    {left right deficit : Tree}
    (rightShape : IsE (height + 1) right)
    (deficitBlack : deficit.rootColor = .black) :
    DeleteBoundaryTransition .redSiblingRight
        (deleteAuxRecursiveBoundaryState key z c context
          left right deficit)
        (deleteAuxAfterRedSiblingState key z c context
          left right deficit) ∧
      DeleteBoundaryTransition .pushBlackRight
        (deleteAuxAfterRedSiblingState key z c context
          left right deficit)
        (deleteAuxAfterPushState key z c context
          left right deficit) ∧
      DeleteBoundaryTransition .redFocus
        (deleteAuxAfterPushState key z c context
          left right deficit)
        (deleteAuxRecursiveExitState key z c context
          left right deficit) := by
  cases rightShape with
  | @succ _ d rightLeft rightRight rightLeftShape rightRightShape =>
      refine ⟨?_, ?_, ?_⟩
      · simpa [deleteAuxRecursiveBoundaryState,
          deleteAuxAfterRedSiblingState] using
          (DeleteBoundaryTransition.redSiblingRight
            (key := key) (focus := deficit) (parentKey := z)
            (siblingKey := c) (siblingLeft := left)
            (siblingRight := Tree.node .black d rightLeft rightRight)
            (outer := context.cursor) deficitBlack)
      · simpa [deleteAuxAfterRedSiblingState,
          deleteAuxAfterPushState, Tree.recolor] using
          (DeleteBoundaryTransition.pushBlackRight
            (key := key) (focus := deficit) (parentColor := Color.red)
            (parentKey := z)
            (sibling := Tree.node .black d rightLeft rightRight)
            (outer := Frame.right .black c left :: context.cursor)
            deficitBlack rfl rightRightShape.rootBlack
              rightLeftShape.rootBlack)
      · simpa [deleteAuxAfterPushState,
          deleteAuxRecursiveExitState, DeleteAuxRecursiveResult,
          Context.plug, Frame.right, Frame.plug, Tree.recolor,
          Cursor.plug] using
          (DeleteBoundaryTransition.redFocus
            (key := key) (focusKey := z)
            (left := Tree.node .red d rightLeft rightRight)
            (right := deficit)
            (frame := Frame.right .black c left)
            (outer := context.cursor))

/-- At a positive recursive boundary the red left sibling is the original
    protected node `c`, so the first consuming rule is forced. -/
theorem force_deleteAux_recursiveBoundary_rule
    {height : Nat} {whole after : Tree} {context : Context}
    {z c key : Rat} {left right auxTree deficit : Tree}
    {trace : DeleteTrace whole key after}
    (leftShape : IsE (height + 1) left)
    (rightShape : IsE (height + 1) right)
    (event : DeleteBoundaryConsumption trace
      (deleteAuxRecursiveRightContext context z c left right) deficit) :
    event.occurrence.rule = .redSiblingRight := by
  cases event with
  | mk occurrence atBoundary focusBlack consumesFrame firstConsumption =>
      cases occurrence with
      | mk rule boundary next beforeStates afterStates decomposition transition =>
          have atCursor := atBoundary.2.2.1
          have atFocus := atBoundary.2.1
          have leftBlack := leftShape.rootBlack
          have rightBlack := rightShape.rootBlack
          cases transition <;>
            simp_all [deleteAuxRecursiveRightContext,
              Frame.left, Frame.right, Tree.rootColor] <;>
            try {
              change DeleteBoundaryRule.redFocus.ConsumesFrame at consumesFrame
              exact False.elim (consumesFrame.2 rfl)
            } <;>
            grind [Tree.rootColor]

/-- One genuine maximal auxiliary-key deletion from a recursive F-state.
    Internal completion re-establishes the same literal F-state; otherwise
    the first frame-consuming event stays in this very trace. -/
theorem DeleteAuxRecursiveInput.deleteMaximumProgress
    {height : Nat} {whole : Tree} {context : Context}
    {z c : Rat} {left right auxTree : Tree}
    (input : DeleteAuxRecursiveInput height whole context z c
      left right auxTree)
    (nonempty : auxTree ≠ .nil) :
    ∃ (key : Rat) (after : Tree) (trace : DeleteTrace whole key after),
      key ∈ auxTree.keys ∧
      (∀ candidate ∈ auxTree.keys, candidate ≤ key) ∧
      RBTree after ∧ BST after ∧
      whole.keys.Perm (key :: after.keys) ∧
      ((∃ remaining,
          after = context.plug
            (DeleteAuxRecursiveTree z c left right remaining) ∧
          auxTree.keys.Perm (key :: remaining.keys) ∧
          (∀ state ∈ trace.states,
            ¬ (state.cursor =
                (deleteAuxRecursiveRightContext context z c left right).cursor ∧
              state.phase = .fixup ∧
              state.focus.rootColor = .black)) ∧
          DeleteAuxRecursiveInput height after context z c
            left right remaining) ∨
        ∃ deficit, Nonempty
          (DeleteBoundaryConsumption trace
            (deleteAuxRecursiveRightContext context z c left right)
            deficit)) := by
  let boundary := deleteAuxRecursiveRightContext context z c left right
  have auxLocated : boundary.Locates whole auxTree := by
    constructor
    · simpa [boundary, deleteAuxRecursiveRightContext,
        DeleteAuxRecursiveTree, Context.plug, Cursor.plug,
        Frame.right, Frame.plug] using input.located.1
    · exact input.located.2.rightChild input.localRB.1
  have boundaryNonempty : boundary.cursor ≠ [] := by
    simp [boundary, deleteAuxRecursiveRightContext]
  rcases deleteMaximumAtLocatedBoundary input.globalRB auxLocated
      nonempty boundaryNonempty with
    ⟨key, after, trace, keyMember, maximum, afterRB, afterBST,
      wholeKeys, progress⟩
  rcases progress with internal | reached
  · rcases internal with ⟨remaining, boundaryEq, localKeys, never⟩
    have finalEq : after = context.plug
        (DeleteAuxRecursiveTree z c left right remaining) := by
      simpa [boundary, deleteAuxRecursiveRightContext,
        DeleteAuxRecursiveTree, Context.plug, Cursor.plug,
        Frame.right, Frame.plug] using boundaryEq
    have nextInput := input.of_noBoundaryResult afterRB finalEq
    exact ⟨key, after, trace, keyMember, maximum, afterRB, afterBST,
      wholeKeys, Or.inl ⟨remaining, finalEq, localKeys, never, nextInput⟩⟩
  · exact ⟨key, after, trace, keyMember, maximum, afterRB, afterBST,
      wholeKeys, Or.inr reached⟩

/-- No consuming recursive-boundary edge means all fixup states remain
    inside the accumulated outer context. -/
theorem DeleteAuxRecursiveInput.maximum_no_consumption_within
    {height : Nat} {whole after : Tree} {context : Context}
    {z c key : Rat} {left right auxTree : Tree}
    (input : DeleteAuxRecursiveInput height whole context z c
      left right auxTree)
    (keyMember : key ∈ auxTree.keys)
    (maximum : ∀ candidate ∈ auxTree.keys, candidate ≤ key)
    (trace : DeleteTrace whole key after)
    (never : ∀ state ∈ trace.states,
      ¬ (state.cursor =
        (deleteAuxRecursiveRightContext context z c left right).cursor ∧
        state.phase = .fixup ∧ state.focus.rootColor = .black)) :
    DeleteFixupWithin trace context := by
  let boundary := deleteAuxRecursiveRightContext context z c left right
  have auxLocated : boundary.Locates whole auxTree := by
    constructor
    · simpa [boundary, deleteAuxRecursiveRightContext,
        DeleteAuxRecursiveTree, Context.plug, Cursor.plug,
        Frame.right, Frame.plug] using input.located.1
    · exact input.located.2.rightChild input.localRB.1
  have boundaryNonempty : boundary.cursor ≠ [] := by
    simp [boundary, deleteAuxRecursiveRightContext]
  have within := delete_maximal_no_consumption_within
    input.globalRB auxLocated keyMember maximum boundaryNonempty
    trace never
  have outerWithin : Cursor.AtOrBelow context.cursor boundary.cursor := by
    exact (Cursor.AtOrBelow.refl context.cursor).cons
      (Frame.right .black z (.node .red c left right))
  intro state member phase
  exact outerWithin.trans (within state member phase)

/-- Positive recursive height rules out an exhausted auxiliary subtree. -/
theorem DeleteAuxRecursiveInput.positive_aux_nonempty
    {height : Nat} {whole : Tree} {context : Context}
    {z c : Rat} {left right auxTree : Tree}
    (input : DeleteAuxRecursiveInput height whole context z c
      left right auxTree)
    (positive : 0 < height) : auxTree ≠ .nil := by
  intro empty
  subst auxTree
  have zero : height = 0 :=
    BlackHeight.unique input.auxBlackHeight .nil
  omega

inductive DeleteAuxRecursiveMaximumIteration
    (height : Nat) (context : Context) (z c : Rat)
    (left right : Tree) :
    List Rat → Tree → Tree → Tree → Prop where
  | exhausted {whole auxTree : Tree}
      (input : DeleteAuxRecursiveInput height whole context z c left right auxTree)
      (auxEmpty : auxTree = .nil) :
      DeleteAuxRecursiveMaximumIteration height context z c left right
        [] whole auxTree whole
  | arrival {whole auxTree after : Tree} {key : Rat}
      {trace : DeleteTrace whole key after} {deficit : Tree}
      (input : DeleteAuxRecursiveInput height whole context z c left right auxTree)
      (keyMember : key ∈ auxTree.keys)
      (maximum : ∀ candidate ∈ auxTree.keys, candidate ≤ key)
      (afterRB : RBTree after) (afterBST : BST after)
      (wholeKeys : whole.keys.Perm (key :: after.keys))
      (reached : Nonempty (DeleteBoundaryConsumption trace
        (deleteAuxRecursiveRightContext context z c left right) deficit)) :
      DeleteAuxRecursiveMaximumIteration height context z c left right
        [key] whole auxTree after
  | cons {whole auxTree middle remaining finalWhole : Tree}
      {key : Rat} {keys : List Rat}
      (input : DeleteAuxRecursiveInput height whole context z c left right auxTree)
      (keyMember : key ∈ auxTree.keys)
      (maximum : ∀ candidate ∈ auxTree.keys, candidate ≤ key)
      (trace : DeleteTrace whole key middle)
      (middleRB : RBTree middle) (middleBST : BST middle)
      (wholeKeys : whole.keys.Perm (key :: middle.keys))
      (middleEq : middle =
        context.plug (DeleteAuxRecursiveTree z c left right remaining))
      (localKeys : auxTree.keys.Perm (key :: remaining.keys))
      (neverAtBoundary : ∀ state ∈ trace.states,
        ¬ (state.cursor =
          (deleteAuxRecursiveRightContext context z c left right).cursor ∧
          state.phase = .fixup ∧
          state.focus.rootColor = .black))
      (nextInput :
        DeleteAuxRecursiveInput height middle context z c left right remaining)
      (tail : DeleteAuxRecursiveMaximumIteration height context z c left right
        keys middle remaining finalWhole) :
      DeleteAuxRecursiveMaximumIteration height context z c left right
        (key :: keys) whole auxTree finalWhole

theorem DeleteAuxRecursiveMaximumIteration.deletedKeys_mem
    {height : Nat} {context : Context} {z c : Rat}
    {left right : Tree} {keys : List Rat}
    {whole auxTree finalWhole : Tree}
    (iteration : DeleteAuxRecursiveMaximumIteration height context z c left right
      keys whole auxTree finalWhole) :
    ∀ key ∈ keys, key ∈ auxTree.keys := by
  induction iteration with
  | exhausted => simp
  | @arrival whole auxTree after key trace deficit input keyMember maximum
      afterRB afterBST wholeKeys reached =>
      intro candidate member
      have equal : candidate = key := by simpa using member
      subst candidate
      exact keyMember
  | @cons whole auxTree middle remaining finalWhole key keys input
      keyMember maximum trace middleRB middleBST wholeKeys middleEq
      localKeys neverAtBoundary nextInput tail induction =>
      intro candidate member
      simp only [List.mem_cons] at member
      rcases member with rfl | later
      · exact keyMember
      · apply localKeys.mem_iff.mpr
        exact List.mem_cons_of_mem _ (induction candidate later)

theorem DeleteAuxRecursiveMaximumIteration.strictlyDescending
    {height : Nat} {context : Context} {z c : Rat}
    {left right : Tree} {keys : List Rat}
    {whole auxTree finalWhole : Tree}
    (iteration : DeleteAuxRecursiveMaximumIteration height context z c left right
      keys whole auxTree finalWhole) :
    StrictlyDescending keys := by
  induction iteration with
  | exhausted => simp [StrictlyDescending]
  | arrival => simp [StrictlyDescending]
  | @cons whole auxTree middle remaining finalWhole key keys input
      keyMember maximum trace middleRB middleBST wholeKeys middleEq
      localKeys neverAtBoundary nextInput tail induction =>
      simp only [StrictlyDescending, List.pairwise_cons]
      constructor
      · intro later laterMember
        have remainingMember :=
          tail.deletedKeys_mem later laterMember
        have targetNodup :=
          localKeys.nodup_iff.mp
            (RedBlackRat.Construction.BST.keys_nodup input.auxRB.1)
        have keyNotRemaining :=
          (List.nodup_cons.mp targetNodup).1
        have laterNe : later ≠ key := by
          intro equal
          subst later
          exact keyNotRemaining remainingMember
        have laterInAux : later ∈ auxTree.keys :=
          localKeys.mem_iff.mpr (List.mem_cons_of_mem key remainingMember)
        have laterLe := maximum later laterInAux
        grind
      · exact induction

/-- Exact terminal information for an iteration.  In the arrival branch,
    `prefix` contains exactly the earlier greatest-key deletions and `trace`
    is the real deletion whose first boundary occurrence is retained. -/
def DeleteAuxRecursiveIterationTerminal
    (height : Nat) (context : Context) (z c : Rat)
    (left right auxTree : Tree) (keys : List Rat)
    (finalWhole : Tree) : Prop :=
  (auxTree.keys.Perm keys ∧
    DeleteAuxRecursiveInput height finalWhole context z c left right .nil) ∨
  ∃ (prior : List Rat) (currentWhole currentAux : Tree) (key : Rat)
      (trace : DeleteTrace currentWhole key finalWhole) (deficit : Tree),
    keys = prior ++ [key] ∧
    auxTree.keys.Perm (prior ++ currentAux.keys) ∧
    auxTree.keys.Perm (keys ++ currentAux.keys.erase key) ∧
    DeleteAuxRecursiveInput height currentWhole context z c left right currentAux ∧
    key ∈ currentAux.keys ∧
    (∀ candidate ∈ currentAux.keys, candidate ≤ key) ∧
    RBTree finalWhole ∧ BST finalWhole ∧
    currentWhole.keys.Perm (key :: finalWhole.keys) ∧
    Nonempty (DeleteBoundaryConsumption trace
      (deleteAuxRecursiveRightContext context z c left right) deficit)

theorem DeleteAuxRecursiveMaximumIteration.terminal
    {height : Nat} {context : Context} {z c : Rat}
    {left right : Tree} {keys : List Rat}
    {whole auxTree finalWhole : Tree}
    (iteration : DeleteAuxRecursiveMaximumIteration height context z c left right
      keys whole auxTree finalWhole) :
    DeleteAuxRecursiveIterationTerminal height context z c left right auxTree
      keys finalWhole := by
  induction iteration with
  | @exhausted whole auxTree input auxEmpty =>
      subst auxTree
      exact Or.inl ⟨by simp [Tree.keys], input⟩
  | @arrival whole auxTree after key trace deficit input keyMember maximum
      afterRB afterBST wholeKeys reached =>
      have exactKeys :
          auxTree.keys.Perm ([key] ++ auxTree.keys.erase key) := by
        simpa using List.perm_cons_erase keyMember
      exact Or.inr ⟨[], whole, auxTree, key, trace, deficit,
        by simp, List.Perm.refl _, exactKeys, input, keyMember, maximum,
        afterRB, afterBST, wholeKeys, reached⟩
  | @cons whole auxTree middle remaining finalWhole key keys input
      keyMember maximum trace middleRB middleBST wholeKeys middleEq
      localKeys neverAtBoundary nextInput tail induction =>
      rcases induction with exhausted | arrival
      · rcases exhausted with ⟨remainingKeys, finalInput⟩
        exact Or.inl ⟨localKeys.trans (remainingKeys.cons key), finalInput⟩
      · rcases arrival with
          ⟨prior, currentWhole, currentAux, lastKey, lastTrace, deficit,
            keysEq, remainingKeys, exactRemaining, currentInput, lastMember,
            lastMaximum,
            finalRB, finalBST, finalKeys, reached⟩
        refine Or.inr ⟨key :: prior, currentWhole, currentAux, lastKey,
          lastTrace, deficit, ?_, ?_, ?_, currentInput, lastMember,
          lastMaximum,
          finalRB, finalBST, finalKeys, reached⟩
        · simpa [keysEq]
        · have combined := localKeys.trans (remainingKeys.cons key)
          simpa [List.append_assoc] using combined
        · have combinedExact := localKeys.trans (exactRemaining.cons key)
          simpa [List.append_assoc] using combinedExact

/-- Before a recursive boundary consumption, every earlier complete
    greatest-key deletion is a genuine local run. -/
theorem DeleteAuxRecursiveMaximumIteration.prefixRun_positive
    {height : Nat} {context : Context} {z c : Rat}
    {left right : Tree} {keys : List Rat}
    {whole auxTree finalWhole : Tree}
    (iteration : DeleteAuxRecursiveMaximumIteration height context z c
      left right keys whole auxTree finalWhole)
    (positive : 0 < height) :
    ∃ (prior : List Rat) (currentWhole currentAux : Tree) (key : Rat)
      (trace : DeleteTrace currentWhole key finalWhole) (deficit : Tree),
      keys = prior ++ [key] ∧
      LocalDeleteRun context prior whole currentWhole ∧
      auxTree.keys.Perm (prior ++ currentAux.keys) ∧
      auxTree.keys.Perm (keys ++ currentAux.keys.erase key) ∧
      DeleteAuxRecursiveInput height currentWhole context z c
        left right currentAux ∧
      key ∈ currentAux.keys ∧
      (∀ candidate ∈ currentAux.keys, candidate ≤ key) ∧
      RBTree finalWhole ∧
      currentWhole.keys.Perm (key :: finalWhole.keys) ∧
      Nonempty (DeleteBoundaryConsumption trace
        (deleteAuxRecursiveRightContext context z c left right) deficit) := by
  induction iteration with
  | exhausted input auxEmpty =>
      exact False.elim (input.positive_aux_nonempty positive auxEmpty)
  | @arrival whole auxTree after key trace deficit input keyMember maximum
      afterRB afterBST wholeKeys reached =>
      have exactKeys :
          auxTree.keys.Perm ([key] ++ auxTree.keys.erase key) := by
        simpa using List.perm_cons_erase keyMember
      exact ⟨[], whole, auxTree, key, trace, deficit,
        by simp, .nil input.globalRB, List.Perm.refl _, exactKeys,
        input, keyMember, maximum, afterRB, wholeKeys, reached⟩
  | @cons whole auxTree middle remaining finalWhole key keys input
      keyMember maximum trace middleRB middleBST wholeKeys middleEq
      localKeys neverAtBoundary nextInput tail induction =>
      rcases induction with
        ⟨prior, currentWhole, currentAux, lastKey, lastTrace, deficit,
          keysEq, tailRun, remainingKeys, exactRemaining, currentInput,
          lastMember, lastMaximum, finalRB, finalKeys, reached⟩
      have within : DeleteFixupWithin trace context :=
        input.maximum_no_consumption_within keyMember maximum
          trace neverAtBoundary
      refine ⟨key :: prior, currentWhole, currentAux, lastKey,
        lastTrace, deficit, ?_, ?_, ?_, ?_, currentInput, lastMember,
        lastMaximum, finalRB, finalKeys, reached⟩
      · simpa [keysEq]
      · exact LocalDeleteRun.cons input.globalRB trace within tailRun
      · have combined := localKeys.trans (remainingKeys.cons key)
        simpa [List.append_assoc] using combined
      · have combined := localKeys.trans (exactRemaining.cons key)
        simpa [List.append_assoc] using combined

/-- Well-founded iteration of `deleteMaximumProgress`.  The recursive call is
    justified by the exact local key permutation, hence the auxiliary-key
    length decreases by exactly one rather than by an external fuel. -/
theorem DeleteAuxRecursiveInput.iterateMaximum
    {height : Nat} {whole : Tree} {context : Context}
    {z c : Rat} {left right auxTree : Tree}
    (input : DeleteAuxRecursiveInput height whole context z c left right auxTree) :
    ∃ (keys : List Rat) (finalWhole : Tree),
      DeleteAuxRecursiveMaximumIteration height context z c left right
        keys whole auxTree finalWhole := by
  by_cases auxEmpty : auxTree = .nil
  · exact ⟨[], whole, .exhausted input auxEmpty⟩
  · rcases input.deleteMaximumProgress auxEmpty with
      ⟨key, after, trace, keyMember, maximum, afterRB, afterBST,
        wholeKeys, progress⟩
    rcases progress with internal | reached
    · rcases internal with ⟨remaining, afterEq, localKeys, neverAtBoundary, nextInput⟩
      have decrease : remaining.keys.length < auxTree.keys.length := by
        have lengthEq := localKeys.length_eq
        simp only [List.length_cons] at lengthEq
        omega
      rcases nextInput.iterateMaximum with ⟨keys, finalWhole, tail⟩
      exact ⟨key :: keys, finalWhole,
        .cons input keyMember maximum trace afterRB afterBST wholeKeys
          afterEq localKeys neverAtBoundary nextInput tail⟩
    · rcases reached with ⟨deficit, arrival⟩
      exact ⟨[key], after,
        .arrival input keyMember maximum afterRB afterBST wholeKeys arrival⟩
termination_by auxTree.keys.length

/-- Packaged finite progress: a strictly decreasing real deletion program,
    all of its complete traces, and the exact exhausted/first-engagement result. -/
theorem DeleteAuxRecursiveInput.iterateMaximumProgress
    {height : Nat} {whole : Tree} {context : Context}
    {z c : Rat} {left right auxTree : Tree}
    (input : DeleteAuxRecursiveInput height whole context z c left right auxTree) :
    ∃ (keys : List Rat) (finalWhole : Tree),
      StrictlyDescending keys ∧
      DeleteAuxRecursiveMaximumIteration height context z c left right
        keys whole auxTree finalWhole ∧
      DeleteAuxRecursiveIterationTerminal height context z c left right auxTree
        keys finalWhole := by
  rcases input.iterateMaximum with ⟨keys, finalWhole, iteration⟩
  exact ⟨keys, finalWhole, iteration.strictlyDescending,
    iteration, iteration.terminal⟩

/-- At positive height the real maximum-key iteration terminates at its
    first genuine boundary-consuming event, not at exhaustion. -/
theorem DeleteAuxRecursiveInput.iterateMaximumProgress_positive
    {height : Nat} {whole : Tree} {context : Context}
    {z c : Rat} {left right auxTree : Tree}
    (input : DeleteAuxRecursiveInput height whole context z c left right auxTree)
    (positive : 0 < height) :
    ∃ (keys : List Rat) (finalWhole : Tree),
      StrictlyDescending keys ∧
      DeleteAuxRecursiveMaximumIteration height context z c left right
        keys whole auxTree finalWhole ∧
      ∃ (prior : List Rat) (currentWhole currentAux : Tree) (key : Rat)
          (trace : DeleteTrace currentWhole key finalWhole) (deficit : Tree),
        keys = prior ++ [key] ∧
        auxTree.keys.Perm (prior ++ currentAux.keys) ∧
        auxTree.keys.Perm (keys ++ currentAux.keys.erase key) ∧
        DeleteAuxRecursiveInput height currentWhole context z c left right currentAux ∧
        key ∈ currentAux.keys ∧
        (∀ candidate ∈ currentAux.keys, candidate ≤ key) ∧
        RBTree finalWhole ∧ BST finalWhole ∧
        currentWhole.keys.Perm (key :: finalWhole.keys) ∧
        Nonempty (DeleteBoundaryConsumption trace
          (deleteAuxRecursiveRightContext context z c left right) deficit) := by
  rcases input.iterateMaximumProgress with
    ⟨keys, finalWhole, descending, iteration, terminal⟩
  rcases terminal with exhausted | consumed
  · exact False.elim ((exhausted.2.positive_aux_nonempty positive) rfl)
  · exact ⟨keys, finalWhole, descending, iteration, consumed⟩

/-- The actual first consuming recursive edge has the exact post-rotation
    state specified by the genuine red-sibling CLRS rule. -/
theorem DeleteAuxRecursiveInput.boundary_afterRedSibling
    {height : Nat} {whole after : Tree} {context : Context}
    {z c key : Rat} {left right auxTree deficit : Tree}
    {trace : DeleteTrace whole key after}
    (input : DeleteAuxRecursiveInput (height + 1) whole context z c
      left right auxTree)
    (event : DeleteBoundaryConsumption trace
      (deleteAuxRecursiveRightContext context z c left right) deficit) :
    event.occurrence.boundary =
      deleteAuxRecursiveBoundaryState key z c context
        left right deficit ∧
    event.occurrence.next =
      deleteAuxAfterRedSiblingState key z c context
        left right deficit := by
  have boundaryEq : event.occurrence.boundary =
      deleteAuxRecursiveBoundaryState key z c context
        left right deficit := by
    cases h : event.occurrence.boundary with
    | mk deleted focus cursor phase =>
        rcases event.atBoundary with ⟨hkey, hfocus, hcursor, hphase⟩
        simp only [h] at hkey hfocus hcursor hphase
        cases hkey; cases hfocus; cases hcursor; cases hphase
        rfl
  have deficitBlack : deficit.rootColor = .black := by
    rw [← event.atBoundary.2.1]
    exact event.focusBlack
  have expected := (deleteAux_recursiveBoundary_transitions
    (key := key) (z := z) (c := c) (context := context)
    (left := left) (right := right) (deficit := deficit)
    input.rightShape deficitBlack).1
  have expectedStep : DeleteStep event.occurrence.boundary
      (deleteAuxAfterRedSiblingState key z c context
        left right deficit) := by
    rw [boundaryEq]
    exact expected.toDeleteStep
  have nextEq := DeleteStep.deterministic
    event.occurrence.transition.toDeleteStep expectedStep
  exact ⟨boundaryEq, nextEq⟩

/-- Both subsequent repair edges really occur adjacent to the
    red-sibling edge in the same completed CLRS deletion trace. -/
theorem DeleteAuxRecursiveInput.boundary_nextTwo_adjacent
    {height : Nat} {whole after : Tree} {context : Context}
    {z c key : Rat} {left right auxTree deficit : Tree}
    {trace : DeleteTrace whole key after}
    (input : DeleteAuxRecursiveInput (height + 1) whole context z c
      left right auxTree)
    (event : DeleteBoundaryConsumption trace
      (deleteAuxRecursiveRightContext context z c left right) deficit) :
    ∃ remaining,
      event.occurrence.afterStates =
        deleteAuxAfterPushState key z c context left right deficit ::
        deleteAuxRecursiveExitState key z c context left right deficit ::
        remaining := by
  have nextEq := (input.boundary_afterRedSibling event).2
  have deficitBlack : deficit.rootColor = .black := by
    rw [← event.atBoundary.2.1]
    exact event.focusBlack
  rcases deleteAux_recursiveBoundary_transitions
      (key := key) (z := z) (c := c) (context := context)
      (left := left) (right := right) (deficit := deficit)
      input.rightShape deficitBlack with ⟨_, pushTransition, redTransition⟩
  have realChain : DeleteChain
      (deleteAuxAfterRedSiblingState key z c context
        left right deficit :: event.occurrence.afterStates) := by
    rw [← nextEq]
    exact event.occurrence.nextCompletion.chain
  have realEnds :
      (deleteAuxAfterRedSiblingState key z c context
        left right deficit :: event.occurrence.afterStates).getLast? =
        some (DeleteState.finished after key) := by
    rw [← nextEq]
    have traceEnds := trace.ends
    rw [event.occurrence.decomposition] at traceEnds
    simpa using traceEnds
  cases tailEq : event.occurrence.afterStates with
  | nil =>
      simp [tailEq, deleteAuxAfterRedSiblingState,
        DeleteState.finished] at realEnds
  | cons next rest =>
      have chain : DeleteChain
          (deleteAuxAfterRedSiblingState key z c context
            left right deficit :: next :: rest) := by
        simpa [tailEq] using realChain
      cases chain with
      | cons realStep nextChain =>
          have pushEq := DeleteStep.deterministic
            realStep pushTransition.toDeleteStep
          subst next
          cases restEq : rest with
          | nil =>
              simp [tailEq, restEq, deleteAuxAfterPushState,
                DeleteState.finished] at realEnds
          | cons next2 remaining =>
              have chain2 : DeleteChain
                  (deleteAuxAfterPushState key z c context
                    left right deficit :: next2 :: remaining) := by
                simpa [restEq] using nextChain
              cases chain2 with
              | cons realStep2 _ =>
                  have exitEq := DeleteStep.deterministic
                    realStep2 redTransition.toDeleteStep
                  subst next2
                  exact ⟨remaining, rfl⟩

/-- The completed real deletion ends in the literal rotated F-state;
    the global root-finalization recolor does not alter this black-rooted
    localized result, even under an accumulated outer context. -/
theorem DeleteAuxRecursiveInput.boundary_final_layout
    {height : Nat} {whole after : Tree} {context : Context}
    {z c key : Rat} {left right auxTree deficit : Tree}
    {trace : DeleteTrace whole key after}
    (input : DeleteAuxRecursiveInput (height + 1) whole context z c
      left right auxTree)
    (event : DeleteBoundaryConsumption trace
      (deleteAuxRecursiveRightContext context z c left right) deficit) :
    after = context.plug
      (DeleteAuxRecursiveResult z c left right deficit) := by
  have nextEq := (input.boundary_afterRedSibling event).2
  have deficitBlack : deficit.rootColor = .black := by
    rw [← event.atBoundary.2.1]
    exact event.focusBlack
  rcases deleteAux_recursiveBoundary_transitions
      (key := key) (z := z) (c := c) (context := context)
      (left := left) (right := right) (deficit := deficit)
      input.rightShape deficitBlack with ⟨_, pushTransition, redTransition⟩
  let finalTree : Tree := context.plug
    (DeleteAuxRecursiveResult z c left right deficit)
  have cursorRootBlack : Cursor.RootBlack context.cursor := by
    apply Cursor.rootBlack_of_plug
      (focus := DeleteAuxRecursiveTree z c left right auxTree)
    change (context.plug
      (DeleteAuxRecursiveTree z c left right auxTree)).rootColor = .black
    rw [← input.located.1]
    exact input.globalRB.2
  have finalRootBlack : finalTree.rootColor = .black := by
    apply cursorRootBlack.plug
    intro empty
    simp [finalTree, Context.plug, DeleteAuxRecursiveResult,
      Tree.rootColor]
  have finalRecolor : finalTree.recolor .black = finalTree :=
    Tree.recolor_black_eq_of_rootColor finalRootBlack
  have finalStep : DeleteStep
      (deleteAuxRecursiveExitState key z c context
        left right deficit)
      (DeleteState.finished finalTree key) := by
    have step := DeleteStep.finalizeRoot
      (key := key) (tree := finalTree)
    rw [finalRecolor] at step
    simpa [deleteAuxRecursiveExitState, finalTree,
      Context.plug, DeleteState.finished] using step
  let expectedCompletion : DeleteCompletion
      (deleteAuxAfterRedSiblingState key z c context
        left right deficit) :=
    (((DeleteCompletion.finished finalTree key).prepend finalStep).prepend
      redTransition.toDeleteStep).prepend pushTransition.toDeleteStep
  have realChain : DeleteChain
      (deleteAuxAfterRedSiblingState key z c context
        left right deficit :: event.occurrence.afterStates) := by
    rw [← nextEq]
    exact event.occurrence.nextCompletion.chain
  have realEnds :
      (deleteAuxAfterRedSiblingState key z c context
        left right deficit :: event.occurrence.afterStates).getLast? =
        some (DeleteState.finished after key) := by
    rw [← nextEq]
    have traceEnds := trace.ends
    rw [event.occurrence.decomposition] at traceEnds
    simpa using traceEnds
  exact DeleteChain.finished_unique realChain expectedCompletion.chain
    rfl rfl realEnds expectedCompletion.ends

/-- The recursive result keeps the original `c`, `z`, `d`, and all
    protected E-subtrees as literal nodes, not merely up to isomorphism. -/
theorem DeleteAuxRecursiveInput.boundary_literal_layout
    {height : Nat} {whole after : Tree} {context : Context}
    {z c key : Rat} {left right auxTree deficit : Tree}
    {trace : DeleteTrace whole key after}
    (input : DeleteAuxRecursiveInput (height + 1) whole context z c
      left right auxTree)
    (event : DeleteBoundaryConsumption trace
      (deleteAuxRecursiveRightContext context z c left right) deficit) :
    ∃ d rightLeft rightRight,
      right = .node .black d rightLeft rightRight ∧
      IsE height rightLeft ∧ IsE height rightRight ∧
      after = context.plug
        (.node .black c left
          (.node .black z
            (.node .red d rightLeft rightRight) deficit)) := by
  have finalEq := input.boundary_final_layout event
  cases input.rightShape with
  | @succ _ d rightLeft rightRight leftShape rightShape =>
      exact ⟨d, rightLeft, rightRight, rfl, leftShape, rightShape,
        by simpa [DeleteAuxRecursiveResult, Tree.recolor] using finalEq⟩

/-- In the completed recursive repair, the residual auxiliary region loses
    exactly one black level. -/
theorem DeleteAuxRecursiveInput.boundary_deficit_height
    {height : Nat} {whole after : Tree} {context : Context}
    {z c key : Rat} {left right auxTree deficit : Tree}
    {trace : DeleteTrace whole key after}
    (input : DeleteAuxRecursiveInput (height + 1) whole context z c
      left right auxTree)
    (afterRB : RBTree after)
    (event : DeleteBoundaryConsumption trace
      (deleteAuxRecursiveRightContext context z c left right) deficit) :
    BlackHeight deficit height := by
  rcases input.boundary_literal_layout event with
    ⟨d, rightLeft, rightRight, rightEq, rightLeftShape,
      rightRightShape, finalEq⟩
  subst right
  let finalLocal : Tree := .node .black c left
    (.node .black z (.node .red d rightLeft rightRight) deficit)
  have finalBST : BST (context.cursor.plug finalLocal) := by
    change BST (context.plug finalLocal)
    rw [← finalEq]
    exact afterRB.1.1
  have finalFits : Cursor.FitsAt context.cursor context.interval
      finalLocal :=
    Cursor.FitsAt.of_plugBST input.located.2 finalBST
  have finalLocated : context.Locates after finalLocal :=
    ⟨finalEq, finalFits⟩
  have finalRB : RBLocal finalLocal :=
    Context.Locates.localRB finalLocated afterRB
  rcases finalRB.2.2 with ⟨n, balanced⟩
  change BlackHeight
    (.node .black c left
      (.node .black z (.node .red d rightLeft rightRight) deficit)) n
    at balanced
  cases balanced with
  | black leftAt rightAt =>
      cases rightAt with
      | black siblingAt deficitAt =>
          cases siblingAt with
          | red rightLeftAt rightRightAt =>
              have heightEq : height = _ :=
                BlackHeight.unique rightLeftShape.blackHeight rightLeftAt
              rw [heightEq]
              exact deficitAt

/-- One complete recursive F-step: a finite decreasing deletion program
    followed by the first genuine red-sibling boundary consumption and its
    two adjacent repair edges, all under the original outer context. -/
structure DeleteAuxRecursiveStage
    (height : Nat) (whole : Tree) (context : Context)
    (z c : Rat) (left right auxTree : Tree) : Type where
  keys : List Rat
  finalWhole : Tree
  descending : StrictlyDescending keys
  iteration : DeleteAuxRecursiveMaximumIteration (height + 1)
    context z c left right keys whole auxTree finalWhole
  prior : List Rat
  currentWhole : Tree
  currentAux : Tree
  prefixRun : LocalDeleteRun context prior whole currentWhole
  deletedKey : Rat
  trace : DeleteTrace currentWhole deletedKey finalWhole
  deficit : Tree
  keysEq : keys = prior ++ [deletedKey]
  auxiliaryAccounting : auxTree.keys.Perm (prior ++ currentAux.keys)
  exactAccounting :
    auxTree.keys.Perm (keys ++ currentAux.keys.erase deletedKey)
  currentInput : DeleteAuxRecursiveInput (height + 1)
    currentWhole context z c left right currentAux
  deletedIsAuxiliary : deletedKey ∈ currentAux.keys
  deletedIsMaximum :
    ∀ candidate ∈ currentAux.keys, candidate ≤ deletedKey
  finalRB : RBTree finalWhole
  wholeKeys : currentWhole.keys.Perm (deletedKey :: finalWhole.keys)
  event : DeleteBoundaryConsumption trace
    (deleteAuxRecursiveRightContext context z c left right) deficit
  forcedRule : event.occurrence.rule = .redSiblingRight
  boundaryEq : event.occurrence.boundary =
    deleteAuxRecursiveBoundaryState deletedKey z c context
      left right deficit
  afterRedSiblingEq : event.occurrence.next =
    deleteAuxAfterRedSiblingState deletedKey z c context
      left right deficit
  remainingStates : List DeleteState
  afterStatesEq : event.occurrence.afterStates =
    deleteAuxAfterPushState deletedKey z c context left right deficit ::
    deleteAuxRecursiveExitState deletedKey z c context left right deficit ::
    remainingStates
  d : Rat
  rightLeft : Tree
  rightRight : Tree
  rightEq : right = .node .black d rightLeft rightRight
  rightLeftShape : IsE height rightLeft
  rightRightShape : IsE height rightRight
  deficitBlackHeight : BlackHeight deficit height
  finalTreeEq : finalWhole = context.plug
    (.node .black c left
      (.node .black z (.node .red d rightLeft rightRight) deficit))

/-- The consuming recursive trace stays inside its accumulated context:
    after the localized first-consumption prefix, the only fixup states are
    the genuine red-sibling and push-black intermediates. -/
theorem DeleteAuxRecursiveStage.lastTraceWithin
    {height : Nat} {whole : Tree} {context : Context}
    {z c : Rat} {left right auxTree : Tree}
    (stage : DeleteAuxRecursiveStage height whole context z c
      left right auxTree) :
    DeleteFixupWithin stage.trace context := by
  let boundary := deleteAuxRecursiveRightContext context z c left right
  have auxLocated : boundary.Locates stage.currentWhole
      stage.currentAux := by
    constructor
    · simpa [boundary, deleteAuxRecursiveRightContext,
        DeleteAuxRecursiveTree, Context.plug, Cursor.plug,
        Frame.right, Frame.plug] using
        stage.currentInput.located.1
    · exact stage.currentInput.located.2.rightChild
        stage.currentInput.localRB.1
  have boundaryNonempty : boundary.cursor ≠ [] := by
    simp [boundary, deleteAuxRecursiveRightContext]
  have prefixWithin := delete_maximal_consumption_prefix_within
    stage.currentInput.globalRB auxLocated stage.deletedIsAuxiliary
    stage.deletedIsMaximum boundaryNonempty stage.trace stage.event
  have suffixChain : DeleteChain
      (deleteAuxAfterRedSiblingState stage.deletedKey z c context
        left right stage.deficit ::
       deleteAuxAfterPushState stage.deletedKey z c context
        left right stage.deficit ::
       deleteAuxRecursiveExitState stage.deletedKey z c context
        left right stage.deficit :: stage.remainingStates) := by
    have chain : DeleteChain
        (stage.event.occurrence.next ::
          stage.event.occurrence.afterStates) :=
      stage.event.occurrence.nextCompletion.chain
    simpa only [stage.afterRedSiblingEq, stage.afterStatesEq]
      using chain
  have afterNoFixup :
      ∀ state ∈
        deleteAuxRecursiveExitState stage.deletedKey z c context
          left right stage.deficit :: stage.remainingStates,
        state.phase ≠ .fixup :=
    suffixChain.tail.tail.no_fixup_after_rootFinalize rfl rfl
  have outerWithin : Cursor.AtOrBelow context.cursor
      boundary.cursor := by
    exact (Cursor.AtOrBelow.refl context.cursor).cons
      (Frame.right .black z (.node .red c left right))
  intro state member phase
  rw [stage.event.occurrence.decomposition,
    stage.afterRedSiblingEq, stage.afterStatesEq] at member
  simp only [List.mem_append, List.mem_cons] at member
  rcases member with before | atBoundary | atRedSibling | atPush | afterPush
  · exact outerWithin.trans
      (prefixWithin state (by simp [before]) phase)
  · subst state
    exact outerWithin.trans (prefixWithin _ (by simp) phase)
  · subst state
    exact ((Cursor.AtOrBelow.refl context.cursor).cons
      (Frame.right .black c left)).cons
        (Frame.right .red z right)
  · subst state
    exact (Cursor.AtOrBelow.refl context.cursor).cons
      (Frame.right .black c left)
  · exact False.elim
      ((afterNoFixup state (by simpa using afterPush)) phase)

theorem DeleteAuxRecursiveStage.localRun
    {height : Nat} {whole : Tree} {context : Context}
    {z c : Rat} {left right auxTree : Tree}
    (stage : DeleteAuxRecursiveStage height whole context z c
      left right auxTree) :
    LocalDeleteRun context stage.keys whole stage.finalWhole := by
  have last : LocalDeleteRun context [stage.deletedKey]
      stage.currentWhole stage.finalWhole :=
    .cons stage.currentInput.globalRB stage.trace stage.lastTraceWithin
      (.nil stage.finalRB)
  rw [stage.keysEq]
  exact stage.prefixRun.append last

theorem DeleteAuxRecursiveStage.deficitKeys
    {height : Nat} {whole : Tree} {context : Context}
    {z c : Rat} {left right auxTree : Tree}
    (stage : DeleteAuxRecursiveStage height whole context z c
      left right auxTree) :
    stage.currentAux.keys.Perm
      (stage.deletedKey :: stage.deficit.keys) := by
  let beforeLocal := DeleteAuxRecursiveTree z c left right stage.currentAux
  let afterLocal := Tree.node .black c left
    (.node .black z (right.recolor .red) stage.deficit)
  have localPerm : beforeLocal.keys.Perm
      (stage.deletedKey :: afterLocal.keys) := by
    apply cursorPlug_deleteKey_cancel
    have keys := stage.wholeKeys
    rw [stage.currentInput.located.1, stage.finalTreeEq] at keys
    simpa [beforeLocal, afterLocal, Context.plug,
      stage.rightEq, Tree.recolor] using keys
  have rotatedKeys :
      (DeleteAuxRecursiveTree z c left right stage.deficit).keys.Perm
        afterLocal.keys := by
    simpa [DeleteAuxRecursiveTree, afterLocal, Tree.keys,
      Tree.recolor_keys] using
      (right_permKeys .black .red z c left right stage.deficit)
  have sameShape : beforeLocal.keys.Perm
      (stage.deletedKey ::
        (DeleteAuxRecursiveTree z c left right stage.deficit).keys) :=
    localPerm.trans (rotatedKeys.symm.cons stage.deletedKey)
  let fixedKeys := z :: (Tree.node .red c left right).keys
  have beforeEq : fixedKeys ++ stage.currentAux.keys =
      beforeLocal.keys := by
    simp [fixedKeys, beforeLocal, DeleteAuxRecursiveTree, Tree.keys]
  have afterEq :
      (DeleteAuxRecursiveTree z c left right stage.deficit).keys =
        fixedKeys ++ stage.deficit.keys := by
    simp [fixedKeys, DeleteAuxRecursiveTree, Tree.keys]
  have moved :
      (stage.deletedKey :: (fixedKeys ++ stage.deficit.keys)).Perm
        (fixedKeys ++ (stage.deletedKey :: stage.deficit.keys)) := by
    simpa [List.append_assoc] using
      (List.perm_append_comm
        (l₁ := [stage.deletedKey]) (l₂ := fixedKeys)).append_right
          stage.deficit.keys
  have normalized :
      (fixedKeys ++ stage.currentAux.keys).Perm
        (fixedKeys ++ (stage.deletedKey :: stage.deficit.keys)) :=
    (List.Perm.of_eq beforeEq).trans
      (sameShape.trans ((List.Perm.of_eq (congrArg
        (stage.deletedKey :: ·) afterEq)).trans moved))
  exact (List.perm_append_left_iff fixedKeys).mp normalized

theorem DeleteAuxRecursiveStage.allAuxKeys
    {height : Nat} {whole : Tree} {context : Context}
    {z c : Rat} {left right auxTree : Tree}
    (stage : DeleteAuxRecursiveStage height whole context z c
      left right auxTree) :
    auxTree.keys.Perm (stage.keys ++ stage.deficit.keys) := by
  have combined := stage.auxiliaryAccounting.trans
    (stage.deficitKeys.append_left stage.prior)
  simpa [stage.keysEq, List.append_assoc] using combined

/-- A composable, arbitrary-outer-context recursive boundary stage.
    No F₁ termination or DeleteAux height induction is used here. -/
theorem DeleteAuxRecursiveInput.exists_recursive_boundary_stage
    {height : Nat} {whole : Tree} {context : Context}
    {z c : Rat} {left right auxTree : Tree}
    (input : DeleteAuxRecursiveInput (height + 1) whole context z c
      left right auxTree) :
    Nonempty (DeleteAuxRecursiveStage height whole context z c
      left right auxTree) := by
  rcases input.iterateMaximum with ⟨keys, finalWhole, iteration⟩
  have descending := iteration.strictlyDescending
  rcases iteration.prefixRun_positive (by omega) with
    ⟨prior, currentWhole, currentAux, key, trace, deficit,
      keysEq, prefixRun, auxiliaryAccounting, exactAccounting,
      currentInput, keyMember, maximum, finalRB, wholeKeys,
      ⟨event⟩⟩
  have boundary := currentInput.boundary_afterRedSibling event
  rcases currentInput.boundary_nextTwo_adjacent event with
    ⟨remaining, afterStatesEq⟩
  rcases currentInput.boundary_literal_layout event with
    ⟨d, rightLeft, rightRight, rightEq, rightLeftShape,
      rightRightShape, finalEq⟩
  exact ⟨{
    keys := keys
    finalWhole := finalWhole
    descending := descending
    iteration := iteration
    prior := prior
    currentWhole := currentWhole
    currentAux := currentAux
    prefixRun := prefixRun
    deletedKey := key
    trace := trace
    deficit := deficit
    keysEq := keysEq
    auxiliaryAccounting := auxiliaryAccounting
    exactAccounting := exactAccounting
    currentInput := currentInput
    deletedIsAuxiliary := keyMember
    deletedIsMaximum := maximum
    finalRB := finalRB
    wholeKeys := wholeKeys
    event := event
    forcedRule := force_deleteAux_recursiveBoundary_rule
      (auxTree := currentAux)
      currentInput.leftShape currentInput.rightShape event
    boundaryEq := boundary.1
    afterRedSiblingEq := boundary.2
    remainingStates := remaining
    afterStatesEq := afterStatesEq
    d := d
    rightLeft := rightLeft
    rightRight := rightRight
    rightEq := rightEq
    rightLeftShape := rightLeftShape
    rightRightShape := rightRightShape
    deficitBlackHeight :=
      currentInput.boundary_deficit_height finalRB event
    finalTreeEq := finalEq
  }⟩

/-- The previous first-boundary stage is exactly a recursive F-input. -/
theorem DeleteAuxFirstStage.toRecursiveInput
    {height : Nat} {whole : Tree} {context : Context}
    {coreTree auxTree : Tree} {z : Rat} {core : ProtectedCore}
    (stage : DeleteAuxFirstStage height whole context
      coreTree auxTree z core) :
    DeleteAuxRecursiveInput height stage.finalWhole context
      z stage.c stage.left stage.right stage.deficit := by
  let finalLocal : Tree := .node .black z
    (.node .red stage.c stage.left stage.right) stage.deficit
  have finalBST : BST (context.cursor.plug finalLocal) := by
    change BST (context.plug finalLocal)
    rw [← stage.finalTreeEq]
    exact stage.finalRB.1.1
  have finalFits : Cursor.FitsAt context.cursor context.interval
      finalLocal :=
    Cursor.FitsAt.of_plugBST stage.currentInput.located.2 finalBST
  exact ⟨stage.finalRB, ⟨stage.finalTreeEq, finalFits⟩,
    stage.leftShape, stage.rightShape, stage.deficitBlackHeight⟩

/-- After the red-sibling rotation, the recursive F-subtree sits under
    the restored black original node `c`. -/
def deleteAuxLowerContext (context : Context) (c : Rat)
    (left : Tree) : Context :=
  { cursor := Frame.right .black c left :: context.cursor
    interval := context.interval.rightOf c }

/-- Every recursively accumulated context has a real black outer frame. -/
theorem deleteAuxLowerContext_nonempty
    (context : Context) (c : Rat) (left : Tree) :
    (deleteAuxLowerContext context c left).cursor ≠ [] := by
  simp [deleteAuxLowerContext]

/-- The literal recursive-stage result is a valid next F-input at one
    lower height, with the accumulated outer context retained. -/
theorem DeleteAuxRecursiveStage.toNextInput
    {height : Nat} {whole : Tree} {context : Context}
    {z c : Rat} {left right auxTree : Tree}
    (stage : DeleteAuxRecursiveStage height whole context z c
      left right auxTree) :
    DeleteAuxRecursiveInput height stage.finalWhole
      (deleteAuxLowerContext context c left) z stage.d
      stage.rightLeft stage.rightRight stage.deficit := by
  let finalLocal : Tree := .node .black c left
    (.node .black z
      (.node .red stage.d stage.rightLeft stage.rightRight)
      stage.deficit)
  have finalBST : BST (context.cursor.plug finalLocal) := by
    change BST (context.plug finalLocal)
    rw [← stage.finalTreeEq]
    exact stage.finalRB.1.1
  have outerFits : Cursor.FitsAt context.cursor context.interval
      finalLocal :=
    Cursor.FitsAt.of_plugBST stage.currentInput.located.2 finalBST
  have outerLocated : context.Locates stage.finalWhole finalLocal :=
    ⟨stage.finalTreeEq, outerFits⟩
  have finalLocalRB : RBLocal finalLocal :=
    Context.Locates.localRB outerLocated stage.finalRB
  have innerFits := outerFits.rightChild finalLocalRB.1
  have innerLocated : (deleteAuxLowerContext context c left).Locates
      stage.finalWhole
      (DeleteAuxRecursiveTree z stage.d
        stage.rightLeft stage.rightRight stage.deficit) := by
    constructor
    · simpa [deleteAuxLowerContext, DeleteAuxRecursiveTree,
        Context.plug, Cursor.plug, Frame.right, Frame.plug]
        using stage.finalTreeEq
    · simpa [deleteAuxLowerContext, DeleteAuxRecursiveTree]
        using innerFits
  exact ⟨stage.finalRB, innerLocated, stage.rightLeftShape,
    stage.rightRightShape, stage.deficitBlackHeight⟩

/-- Exact proof obligation for Section 4.4.  For `k = height + 2`, one
    boundary visit consists of three real adjacent CLRS edges:
    `redSiblingRight`, `pushBlackRight`, and `redFocus`.  The result contains
    a literal `F_(k-1)` in its right subtree. -/
structure DeleteAuxRecursiveBoundary
    (height : Nat) (context : Context) (z c : Rat)
    (left right currentAux : Tree)
    {before : Tree} {deletedKey : Rat} {after : Tree}
    (trace : DeleteTrace before deletedKey after) where
  leftShape : IsE (height + 1) left
  rightShape : IsE (height + 1) right
  beforeRB : RBTree before
  currentLocated : context.Locates before
    (DeleteAuxRecursiveTree z c left right currentAux)
  currentAuxRB : RBLocal currentAux
  currentAuxBlackHeight : BlackHeight currentAux (height + 1)
  deletedIsAuxiliary : deletedKey ∈ currentAux.keys
  deletedIsMaximum :
    ∀ candidate ∈ currentAux.keys, candidate ≤ deletedKey
  deficit : Tree
  deficitBlackHeight : BlackHeight deficit height
  arrival : DeleteBoundaryConsumption trace
    (deleteAuxRecursiveRightContext context z c left right) deficit
  forcedRedSibling : arrival.occurrence.rule = .redSiblingRight
  boundaryEq : arrival.occurrence.boundary =
    deleteAuxRecursiveBoundaryState deletedKey z c context
      left right deficit
  afterRedSiblingEq : arrival.occurrence.next =
    deleteAuxAfterRedSiblingState deletedKey z c context
      left right deficit
  afterPush : DeleteState
  exit : DeleteState
  remainingStates : List DeleteState
  afterStatesEq : arrival.occurrence.afterStates =
    afterPush :: exit :: remainingStates
  afterPushEq : afterPush =
    deleteAuxAfterPushState deletedKey z c context left right deficit
  exitEq : exit =
    deleteAuxRecursiveExitState deletedKey z c context left right deficit
  pushBlackTransition : DeleteBoundaryTransition .pushBlackRight
    (deleteAuxAfterRedSiblingState deletedKey z c context
      left right deficit)
    (deleteAuxAfterPushState deletedKey z c context left right deficit)
  redFocusTransition : DeleteBoundaryTransition .redFocus
    (deleteAuxAfterPushState deletedKey z c context left right deficit)
    (deleteAuxRecursiveExitState deletedKey z c context
      left right deficit)
  fixupWithin : DeleteFixupWithin trace context
  loweredLayout : DeleteAuxFLayout (height + 1) right z deficit
    (.node .black z (right.recolor .red) deficit)
  finalTreeEq : after = context.plug
    (DeleteAuxRecursiveResult z c left right deficit)

/-- The manuscript's `h = 0` shape consequence: the auxiliary subtree is
    forced to be NIL, so the only operation left is deletion of red `z`. -/
theorem DeleteAuxInput.zero_aux_eq_nil
    {whole : Tree} {context : Context} {coreTree auxTree : Tree}
    {z : Rat} {core : ProtectedCore}
    (input : DeleteAuxInput 0 whole context coreTree auxTree z core) :
    auxTree = .nil := by
  cases input.coreShape
  exact RedBlackRat.CLRS.RBLocal.red_nil_left_blackHeight_zero_right
    input.localRB input.auxBlackHeight

/-- The complete genuine `h = 0` deletion promised by Section 4.5. -/
theorem DeleteAuxInput.zero_delete
    {whole : Tree} {context : Context} {coreTree auxTree : Tree}
    {z : Rat} {core : ProtectedCore}
    (input : DeleteAuxInput 0 whole context coreTree auxTree z core) :
    Delete whole z (context.plug coreTree) := by
  have auxNil := input.zero_aux_eq_nil
  cases input.coreShape
  subst auxTree
  exact delete_located_redLeaf input.globalRB input.located

/-- The exact `h = 1` alternative for the remaining auxiliary subtree in
    `F_1(V)`: it is NIL or a single red leaf. -/
theorem DeleteAux.heightOne_aux_shape
    {auxTree : Tree} (valid : RBLocal auxTree)
    (height : BlackHeight auxTree 0) :
    auxTree = .nil ∨
      ∃ key, auxTree = .node .red key .nil .nil :=
  RedBlackRat.CLRS.RBLocal.blackHeight_zero_shape valid height

/-- A height-zero residual auxiliary subtree is NIL or one red leaf. -/
theorem DeleteAuxRecursiveInput.zero_aux_shape
    {whole : Tree} {context : Context} {z c : Rat}
    {left right auxTree : Tree}
    (input : DeleteAuxRecursiveInput 0 whole context z c
      left right auxTree) :
    auxTree = .nil ∨
      ∃ key, auxTree = .node .red key .nil .nil :=
  DeleteAux.heightOne_aux_shape input.auxRB input.auxBlackHeight

/-- When V is NIL, genuine CLRS deletion transplants the original red c
    for black z and consumes the deficit by redFocus. -/
theorem DeleteAuxRecursiveInput.zero_nil_delete_z
    {whole : Tree} {context : Context} {z c : Rat}
    (input : DeleteAuxRecursiveInput 0 whole context z c
      .nil .nil .nil)
    (nonroot : context.cursor ≠ []) :
    ∃ trace : DeleteTrace whole z
        (context.plug (.node .black c .nil .nil)),
      RBTree (context.plug (.node .black c .nil .nil)) ∧
      BST (context.plug (.node .black c .nil .nil)) ∧
      whole.keys.Perm
        (z :: (context.plug (.node .black c .nil .nil)).keys) := by
  have located : context.Locates whole
      (.node .black z (.node .red c .nil .nil) .nil) := by
    simpa [DeleteAuxRecursiveTree] using input.located
  rcases delete_located_black_with_redLeft_complete_correct
      input.globalRB located nonroot with
    ⟨⟨trace⟩, finalRB, finalBST, finalKeys⟩
  exact ⟨trace, finalRB, finalBST, finalKeys⟩

/-- If V is a red auxiliary leaf, its real deletion leaves the literal
    black-z/red-c configuration needed for the final z deletion. -/
theorem DeleteAuxRecursiveInput.zero_red_leaf_delete
    {whole : Tree} {context : Context} {z c key : Rat}
    (input : DeleteAuxRecursiveInput 0 whole context z c
      .nil .nil (.node .red key .nil .nil)) :
    ∃ trace : DeleteTrace whole key
        (context.plug (DeleteAuxRecursiveTree z c .nil .nil .nil)),
      RBTree (context.plug
        (DeleteAuxRecursiveTree z c .nil .nil .nil)) ∧
      DeleteAuxRecursiveInput 0
        (context.plug (DeleteAuxRecursiveTree z c .nil .nil .nil))
        context z c .nil .nil .nil := by
  let boundary := deleteAuxRecursiveRightContext
    context z c .nil .nil
  have auxLocated : boundary.Locates whole
      (.node .red key .nil .nil) := by
    constructor
    · simpa [boundary, deleteAuxRecursiveRightContext,
        DeleteAuxRecursiveTree, Context.plug, Cursor.plug,
        Frame.right, Frame.plug] using input.located.1
    · exact input.located.2.rightChild input.localRB.1
  rcases delete_located_redLeaf_complete_correct
      input.globalRB auxLocated with
    ⟨⟨trace⟩, middleRB, middleBST, middleKeys⟩
  have middleEq : boundary.plug (.nil : Tree) =
      context.plug (DeleteAuxRecursiveTree z c .nil .nil .nil) := by
    simp [boundary, deleteAuxRecursiveRightContext,
      DeleteAuxRecursiveTree, Context.plug, Cursor.plug,
      Frame.right, Frame.plug]
  have nextInput := input.of_noBoundaryResult middleRB middleEq
  rw [middleEq] at trace middleRB
  exact ⟨trace, middleRB, nextInput⟩

/-- The F₁ deletion of z has exactly one fixup state, at z's original
    cursor; the genuine red-focus step consumes it there. -/
theorem DeleteAuxRecursiveInput.zero_nil_delete_z_within
    {whole : Tree} {context : Context} {z c : Rat}
    (input : DeleteAuxRecursiveInput 0 whole context z c
      .nil .nil .nil)
    (nonroot : context.cursor ≠ []) :
    ∃ trace : DeleteTrace whole z
        (context.plug (.node .black c .nil .nil)),
      DeleteFixupWithin trace context ∧
      RBTree (context.plug (.node .black c .nil .nil)) := by
  rcases input.zero_nil_delete_z nonroot with
    ⟨trace, finalRB, finalBST, finalKeys⟩
  have located : context.Locates whole
      (.node .black z (.node .red c .nil .nil) .nil) := by
    simpa [DeleteAuxRecursiveTree] using input.located
  rcases delete_located_black_with_redLeft_fixup_cursor
      input.globalRB located nonroot with
    ⟨canonical, canonicalWithin⟩
  have statesEq := trace.states_unique canonical
  refine ⟨trace, ?_, finalRB⟩
  intro state member phase
  have cursorEq := canonicalWithin state (by
    rw [← statesEq]
    exact member) phase
  rw [cursorEq]
  exact Cursor.AtOrBelow.refl _

/-- Removing the optional red auxiliary leaf creates no fixup state, hence
    automatically stays inside every caller context. -/
theorem DeleteAuxRecursiveInput.zero_red_leaf_delete_within
    {whole : Tree} {context : Context} {z c key : Rat}
    (input : DeleteAuxRecursiveInput 0 whole context z c
      .nil .nil (.node .red key .nil .nil)) :
    ∃ trace : DeleteTrace whole key
        (context.plug (DeleteAuxRecursiveTree z c .nil .nil .nil)),
      RBTree (context.plug
        (DeleteAuxRecursiveTree z c .nil .nil .nil)) ∧
      DeleteAuxRecursiveInput 0
        (context.plug (DeleteAuxRecursiveTree z c .nil .nil .nil))
        context z c .nil .nil .nil ∧
      DeleteFixupWithin trace context := by
  rcases input.zero_red_leaf_delete with
    ⟨trace, middleRB, nextInput⟩
  let boundary := deleteAuxRecursiveRightContext
    context z c .nil .nil
  have auxLocated : boundary.Locates whole
      (.node .red key .nil .nil) := by
    constructor
    · simpa [boundary, deleteAuxRecursiveRightContext,
        DeleteAuxRecursiveTree, Context.plug, Cursor.plug,
        Frame.right, Frame.plug] using input.located.1
    · exact input.located.2.rightChild input.localRB.1
  rcases delete_located_redLeaf_no_fixup input.globalRB auxLocated with
    ⟨canonical, noFixup⟩
  have statesEq := trace.states_unique canonical
  refine ⟨trace, middleRB, nextInput, ?_⟩
  intro state member phase
  exact False.elim ((noFixup state (by
    rw [← statesEq]
    exact member)) phase)

/-- The F₁ terminal program is either just z, or the one red auxiliary
    leaf followed by z. Every operation retains a complete real trace. -/
structure DeleteAuxFOneTerminal (whole : Tree) (context : Context)
    (z c : Rat) (auxTree : Tree) : Type where
  auxProgram : List Rat
  middleWhole : Tree
  auxiliaryCase :
    (auxProgram = [] ∧ auxTree = .nil ∧ middleWhole = whole) ∨
    ∃ (key : Rat) (trace : DeleteTrace whole key middleWhole),
      auxProgram = [key] ∧
      auxTree = .node .red key .nil .nil ∧
      RBTree middleWhole
  auxiliaryKeysExact : auxProgram.Perm auxTree.keys
  descending : StrictlyDescending auxProgram
  middleRB : RBTree middleWhole
  auxRun : LocalDeleteRun context auxProgram whole middleWhole
  finalTrace : DeleteTrace middleWhole z
    (context.plug (.node .black c .nil .nil))
  finalWithin : DeleteFixupWithin finalTrace context
  finalRB : RBTree (context.plug (.node .black c .nil .nil))

/-- Complete genuine F₁ terminal execution under a non-root context.
    The non-root fact follows from the original red-z DeleteAux input and
    remains true under every accumulated black frame. -/
theorem DeleteAuxRecursiveInput.exists_zero_terminal
    {whole : Tree} {context : Context} {z c : Rat}
    {left right auxTree : Tree}
    (input : DeleteAuxRecursiveInput 0 whole context z c
      left right auxTree)
    (nonroot : context.cursor ≠ []) :
    Nonempty (DeleteAuxFOneTerminal whole context z c auxTree) := by
  cases input.leftShape
  cases input.rightShape
  rcases input.zero_aux_shape with empty | ⟨key, redLeaf⟩
  · subst auxTree
    rcases input.zero_nil_delete_z_within nonroot with
      ⟨trace, finalWithin, finalRB⟩
    exact ⟨{
      auxProgram := []
      middleWhole := whole
      auxiliaryCase := Or.inl ⟨rfl, rfl, rfl⟩
      auxiliaryKeysExact := by simp [Tree.keys]
      descending := by simp [StrictlyDescending]
      middleRB := input.globalRB
      auxRun := .nil input.globalRB
      finalTrace := trace
      finalWithin := finalWithin
      finalRB := finalRB
    }⟩
  · subst auxTree
    rcases input.zero_red_leaf_delete_within with
      ⟨auxTrace, middleRB, nextInput, auxWithin⟩
    rcases nextInput.zero_nil_delete_z_within nonroot with
      ⟨zTrace, finalWithin, finalRB⟩
    exact ⟨{
      auxProgram := [key]
      middleWhole := context.plug
        (DeleteAuxRecursiveTree z c .nil .nil .nil)
      auxiliaryCase := Or.inr
        ⟨key, auxTrace, rfl, rfl, middleRB⟩
      auxiliaryKeysExact := by simp [Tree.keys]
      descending := by simp [StrictlyDescending]
      middleRB := middleRB
      auxRun := .cons input.globalRB auxTrace auxWithin (.nil middleRB)
      finalTrace := zTrace
      finalWithin := finalWithin
      finalRB := finalRB
    }⟩
/-- The F₁ terminal witness is itself a composable local run: optional
    red-leaf deletion, then black-z deletion with the real red-focus exit. -/
theorem DeleteAuxFOneTerminal.localRun
    {whole : Tree} {context : Context} {z c : Rat} {auxTree : Tree}
    (terminal : DeleteAuxFOneTerminal whole context z c auxTree) :
    LocalDeleteRun context (terminal.auxProgram ++ [z]) whole
      (context.plug (.node .black c .nil .nil)) := by
  have last : LocalDeleteRun context [z] terminal.middleWhole
      (context.plug (.node .black c .nil .nil)) :=
    .cons terminal.middleRB terminal.finalTrace terminal.finalWithin
      (.nil terminal.finalRB)
  exact terminal.auxRun.append last

/-- A decreasing prefix ending at a pivot remains decreasing when every
    later key is below that pivot. -/
theorem StrictlyDescending.append_after_pivot
    {prior tail : List Rat} {pivot : Rat}
    (prefixDescending : StrictlyDescending (prior ++ [pivot]))
    (suffix : StrictlyDescending tail)
    (below : ∀ key ∈ tail, key < pivot) :
    StrictlyDescending ((prior ++ [pivot]) ++ tail) := by
  apply List.pairwise_append.mpr
  refine ⟨prefixDescending, suffix, ?_⟩
  intro earlier earlierMem later laterMem
  rcases List.mem_append.mp earlierMem with priorMem | pivotMem
  · have cross := (List.pairwise_append.mp prefixDescending).2.2
      earlier priorMem pivot (by simp)
    have lower := below later laterMem
    grind
  · simp only [List.mem_singleton] at pivotMem
    subst earlier
    exact below later laterMem

/-- After a consuming maximal-key deletion, all remaining auxiliary keys
    are strictly below the deleted key. -/
theorem DeleteAuxFirstStage.deficitBelowDeleted
    {height : Nat} {whole : Tree} {context : Context}
    {coreTree auxTree : Tree} {z : Rat} {core : ProtectedCore}
    (stage : DeleteAuxFirstStage height whole context
      coreTree auxTree z core) :
    ∀ key ∈ stage.deficit.keys, key < stage.deletedKey := by
  have targetNodup := stage.deficitKeys.nodup_iff.mp
    (BST.keys_nodup stage.currentInput.auxRB.1)
  have notDeleted := (List.nodup_cons.mp targetNodup).1
  intro key member
  have inCurrent : key ∈ stage.currentAux.keys :=
    stage.deficitKeys.mem_iff.mpr (List.mem_cons_of_mem _ member)
  have le := stage.deletedIsMaximum key inCurrent
  have ne : key ≠ stage.deletedKey := by
    intro eq
    subst key
    exact notDeleted member
  grind

theorem DeleteAuxRecursiveStage.deficitBelowDeleted
    {height : Nat} {whole : Tree} {context : Context}
    {z c : Rat} {left right auxTree : Tree}
    (stage : DeleteAuxRecursiveStage height whole context z c
      left right auxTree) :
    ∀ key ∈ stage.deficit.keys, key < stage.deletedKey := by
  have targetNodup := stage.deficitKeys.nodup_iff.mp
    (BST.keys_nodup stage.currentInput.auxRB.1)
  have notDeleted := (List.nodup_cons.mp targetNodup).1
  intro key member
  have inCurrent : key ∈ stage.currentAux.keys :=
    stage.deficitKeys.mem_iff.mpr (List.mem_cons_of_mem _ member)
  have le := stage.deletedIsMaximum key inCurrent
  have ne : key ≠ stage.deletedKey := by
    intro eq
    subst key
    exact notDeleted member
  grind

/-- Complete the residual F-state under any accumulated outer context. -/
structure DeleteAuxRecursiveCompletion (whole : Tree) (context : Context)
    (z c : Rat) (left right auxTree : Tree) where
  auxProgram : List Rat
  keysExact : auxProgram.Perm auxTree.keys
  descending : StrictlyDescending auxProgram
  run : LocalDeleteRun context (auxProgram ++ [z]) whole
    (context.plug (.node .black c left right))
  finalRB : RBTree (context.plug (.node .black c left right))

theorem DeleteAuxRecursiveInput.exists_complete
    {height : Nat} {whole : Tree} {context : Context} {z c : Rat}
    {left right auxTree : Tree}
    (input : DeleteAuxRecursiveInput height whole context z c
      left right auxTree) (nonroot : context.cursor ≠ []) :
    Nonempty (DeleteAuxRecursiveCompletion whole context z c
      left right auxTree) := by
  induction height generalizing whole context z c left right auxTree with
  | zero =>
      rcases input.exists_zero_terminal nonroot with ⟨terminal⟩
      cases input.leftShape
      cases input.rightShape
      exact ⟨{
        auxProgram := terminal.auxProgram
        keysExact := terminal.auxiliaryKeysExact
        descending := terminal.descending
        run := terminal.localRun
        finalRB := terminal.finalRB
      }⟩

  | succ height ih =>
      rcases input.exists_recursive_boundary_stage with ⟨stage⟩
      have nextInput := stage.toNextInput
      have nextNonroot :
          (deleteAuxLowerContext context c left).cursor ≠ [] :=
        deleteAuxLowerContext_nonempty context c left
      rcases ih nextInput nextNonroot with ⟨tail⟩
      have tailBelow :
          ∀ key ∈ tail.auxProgram, key < stage.deletedKey := by
        intro key member
        exact stage.deficitBelowDeleted key
          (tail.keysExact.mem_iff.mp member)
      have allDescending :
          StrictlyDescending (stage.keys ++ tail.auxProgram) := by
        rw [stage.keysEq]
        exact StrictlyDescending.append_after_pivot
          (by simpa [stage.keysEq] using stage.descending)
          tail.descending tailBelow
      have allKeys : (stage.keys ++ tail.auxProgram).Perm
          auxTree.keys := by
        exact ((stage.allAuxKeys.trans
          (tail.keysExact.symm.append_left stage.keys))).symm
      have finalEq :
          (deleteAuxLowerContext context c left).plug
            (.node .black stage.d stage.rightLeft stage.rightRight) =
          context.plug (.node .black c left right) := by
        simp [deleteAuxLowerContext, Context.plug, Cursor.plug,
          Frame.plug, Frame.right, stage.rightEq]
      have tailRun : LocalDeleteRun context
          (tail.auxProgram ++ [z]) stage.finalWhole
          (context.plug (.node .black c left right)) := by
        rw [← finalEq]
        exact tail.run.of_outer
          ((Cursor.AtOrBelow.refl context.cursor).cons
            (Frame.right .black c left))
      have fullRun : LocalDeleteRun context
          ((stage.keys ++ tail.auxProgram) ++ [z]) whole
          (context.plug (.node .black c left right)) := by
        simpa [List.append_assoc] using stage.localRun.append tailRun
      exact ⟨{
        auxProgram := stage.keys ++ tail.auxProgram
        keysExact := allKeys
        descending := allDescending
        run := fullRun
        finalRB := by simpa [finalEq] using tail.finalRB
      }⟩

theorem Tree.keys_length_eq_nodeCount (tree : Tree) :
    tree.keys.length = tree.nodeCount := by
  induction tree with
  | nil => rfl
  | node color key left right leftIH rightIH =>
      simp [Tree.keys, Tree.nodeCount, leftIH, rightIH]
      omega

theorem Cursor.hasEdge_plug {cursor : Cursor} {focus : Tree}
    {edge : Edge} (member : focus.HasEdge edge) :
    (cursor.plug focus).HasEdge edge := by
  induction cursor generalizing focus with
  | nil => exact member
  | cons frame outer ih =>
      apply ih
      cases frame with
      | mk side color key sibling =>
          cases side with
          | left => exact Or.inr (Or.inl member)
          | right => exact Or.inr (Or.inr member)

theorem ProtectedCore.holds_plug {core : ProtectedCore}
    {cursor : Cursor} {focus : Tree}
    (holds : core.Holds focus) : core.Holds (cursor.plug focus) := by
  constructor
  · intro key member
    exact Cursor.key_mem_plug (holds.1 key member)
  · intro edge member
    exact Cursor.hasEdge_plug (holds.2 edge member)

theorem ProtectedCore.holds_node_left {core : ProtectedCore}
    {color : Color} {key : Rat} {left right : Tree}
    (holds : core.Holds left) :
    core.Holds (.node color key left right) := by
  constructor
  · intro protectedKey member
    simp only [Tree.Contains, Tree.keys, List.mem_cons, List.mem_append]
    exact Or.inr (Or.inl (holds.1 protectedKey member))
  · intro edge member
    exact Or.inr (Or.inl (holds.2 edge member))

theorem DeleteAuxInput.protectedEndpoints
    {height : Nat} {whole : Tree} {context : Context}
    {coreTree auxTree : Tree} {z : Rat} {core : ProtectedCore}
    (input : DeleteAuxInput height whole context coreTree auxTree z core) :
    core.HoldsAtEndpoints whole (context.plug coreTree) := by
  constructor
  · rw [input.located.1]
    exact ProtectedCore.holds_plug
      (ProtectedCore.holds_node_left input.protectedHolds)
  · exact ProtectedCore.holds_plug input.protectedHolds

/-- The manuscript's complete auxiliary deletion, obtained solely by
    composing genuine first, recursive, and F₁ terminal deletion runs. -/
theorem DeleteAuxInput.exists_witness
    {height : Nat} {whole : Tree} {context : Context}
    {coreTree auxTree : Tree} {z : Rat} {core : ProtectedCore}
    (input : DeleteAuxInput height whole context coreTree auxTree z core) :
    Nonempty (DeleteAuxWitness height whole context coreTree
      auxTree z core) := by
  cases height with
  | zero =>
      have auxNil := input.zero_aux_eq_nil
      cases input.coreShape
      subst auxTree
      rcases delete_located_redLeaf_no_fixup input.globalRB
        input.located with ⟨trace, noFixup⟩
      rcases delete_located_redLeaf_complete_correct
        input.globalRB input.located with
        ⟨_, finalRB, _, _⟩
      have within : DeleteFixupWithin trace context := by
        intro state member phase
        exact False.elim ((noFixup state member) phase)
      exact ⟨{
        program := [z]
        orderedProgram := ⟨[], by simp [Tree.keys],
          by simp [StrictlyDescending], rfl⟩
        run := .cons input.globalRB trace within (.nil finalRB)
        finalRB := finalRB
        finalLocated := ⟨rfl,
          Cursor.FitsAt.of_plugBST input.located.2 finalRB.1.1⟩
        protectedAtEndpoints := input.protectedEndpoints
        operationCount := by simp [Tree.nodeCount]
      }⟩
  | succ height =>
      rcases input.exists_first_boundary_stage with ⟨stage⟩
      have nonroot : context.cursor ≠ [] := by
        rcases input.hasBlackParent with ⟨frame, outer, eq, _⟩
        simp [eq]
      rcases stage.toRecursiveInput.exists_complete nonroot with ⟨tail⟩
      have tailBelow :
          ∀ key ∈ tail.auxProgram, key < stage.deletedKey := by
        intro key member
        exact stage.deficitBelowDeleted key
          (tail.keysExact.mem_iff.mp member)
      have descending :
          StrictlyDescending (stage.keys ++ tail.auxProgram) := by
        rw [stage.keysEq]
        exact StrictlyDescending.append_after_pivot
          (by simpa [stage.keysEq] using stage.descending)
          tail.descending tailBelow
      have keysExact : (stage.keys ++ tail.auxProgram).Perm
          auxTree.keys :=
        (stage.allAuxKeys.trans
          (tail.keysExact.symm.append_left stage.keys)).symm
      have finalRB : RBTree (context.plug coreTree) := by
        rw [stage.coreEq]
        exact tail.finalRB
      have run : LocalDeleteRun context
          ((stage.keys ++ tail.auxProgram) ++ [z]) whole
          (context.plug coreTree) := by
        simpa only [stage.coreEq, List.append_assoc] using
          stage.localRun.append tail.run
      exact ⟨{
        program := (stage.keys ++ tail.auxProgram) ++ [z]
        orderedProgram := ⟨stage.keys ++ tail.auxProgram,
          keysExact, descending, rfl⟩
        run := run
        finalRB := finalRB
        finalLocated := ⟨rfl,
          Cursor.FitsAt.of_plugBST input.located.2 finalRB.1.1⟩
        protectedAtEndpoints := input.protectedEndpoints
        operationCount := by
          have count : stage.keys.length + tail.auxProgram.length =
              auxTree.nodeCount := by
            calc
              _ = (stage.keys ++ tail.auxProgram).length := by simp
              _ = auxTree.keys.length := keysExact.length_eq
              _ = auxTree.nodeCount := Tree.keys_length_eq_nodeCount auxTree
          simp only [List.length_append, List.length_singleton]
          omega
      }⟩

theorem deleteAuxStatement_correct : DeleteAuxStatement := by
  intro height whole context coreTree auxTree z core input
  exact input.exists_witness


/-- Regression for the height-one boundary distinction: deleting auxiliary
    maximum 4 leaves black auxiliary node 3. The red focus at the z-right
    cursor is a genuine internal completion, not boundary consumption. -/
private def boundaryRegressionCore : Tree := .node .black 1 .nil .nil
private def boundaryRegressionLeft : Tree := .node .black (-1) .nil .nil
private def boundaryRegressionAux4 : Tree :=
  .node .black 4 (.node .red 3 .nil .nil) .nil
private def boundaryRegressionWhole4 : Tree :=
  .node .black 0 boundaryRegressionLeft
    (.node .red 2 boundaryRegressionCore boundaryRegressionAux4)
private def boundaryRegressionWhole3 : Tree :=
  .node .black 0 boundaryRegressionLeft
    (.node .red 2 boundaryRegressionCore
      (.node .black 3 .nil .nil))
private def boundaryRegressionWhole2 : Tree :=
  .node .black 0 boundaryRegressionLeft
    (.node .black 2 (.node .red 1 .nil .nil) .nil)
private def boundaryRegressionContext : Context :=
  ⟨[Frame.right .red 2 boundaryRegressionCore,
    Frame.right .black 0 boundaryRegressionLeft], .unbounded⟩

private theorem boundaryRegressionWhole4_RB :
    RBTree boundaryRegressionWhole4 := by
  refine ⟨⟨?_, ?_, 2, ?_⟩, rfl⟩
  · simp [boundaryRegressionWhole4, boundaryRegressionLeft,
      boundaryRegressionCore, boundaryRegressionAux4, BST, Tree.keys]
    <;> decide
  · simp [boundaryRegressionWhole4, boundaryRegressionLeft,
      boundaryRegressionCore, boundaryRegressionAux4,
      RedChildrenBlack, Tree.rootColor]
  · exact BlackHeight.black
      (BlackHeight.black BlackHeight.nil BlackHeight.nil)
      (BlackHeight.red
        (BlackHeight.black BlackHeight.nil BlackHeight.nil)
        (BlackHeight.black
          (BlackHeight.red BlackHeight.nil BlackHeight.nil)
          BlackHeight.nil))
private def boundaryRegressionTrace4 :
    DeleteTrace boundaryRegressionWhole4 4 boundaryRegressionWhole3 := by
  refine
    { states := [
        DeleteState.start boundaryRegressionWhole4 4,
        ⟨4, .node .red 2 boundaryRegressionCore boundaryRegressionAux4,
          [Frame.right .black 0 boundaryRegressionLeft], .search⟩,
        ⟨4, boundaryRegressionAux4, boundaryRegressionContext.cursor, .search⟩,
        ⟨4, .node .red 3 .nil .nil, boundaryRegressionContext.cursor, .fixup⟩,
        ⟨4, boundaryRegressionWhole3, [], .rootFinalize⟩,
        DeleteState.finished boundaryRegressionWhole3 4],
      chain := ?_, begins := rfl, ends := rfl }
  apply DeleteChain.cons (DeleteStep.descendRight (by decide))
  apply DeleteChain.cons (DeleteStep.descendRight (by decide))
  apply DeleteChain.cons DeleteStep.eraseNoRightBlack
  apply DeleteChain.cons DeleteStep.fixupRed
  apply DeleteChain.cons DeleteStep.finalizeRoot
  exact DeleteChain.singleton _

private theorem boundaryRegression_four_internal :
    ∀ state ∈ boundaryRegressionTrace4.states,
      ¬ (state.cursor = boundaryRegressionContext.cursor ∧
        state.phase = .fixup ∧ state.focus.rootColor = .black) := by
  intro state member
  simp [boundaryRegressionTrace4, boundaryRegressionContext] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [boundaryRegressionContext, boundaryRegressionWhole4,
    boundaryRegressionWhole3, boundaryRegressionAux4, boundaryRegressionCore,
    boundaryRegressionLeft, DeleteState.start, DeleteState.finished,
    Tree.rootColor]

private theorem boundaryRegression_four_A :
    ∃ trace : DeleteTrace boundaryRegressionWhole4 4
        boundaryRegressionWhole3,
      (∀ state ∈ trace.states,
        ¬ (state.cursor = boundaryRegressionContext.cursor ∧
          state.phase = .fixup ∧ state.focus.rootColor = .black)) ∧
      boundaryRegressionWhole3 =
        .node .black 0 boundaryRegressionLeft
          (.node .red 2 boundaryRegressionCore
            (.node .black 3 .nil .nil)) := by
  exact ⟨boundaryRegressionTrace4,
    boundaryRegression_four_internal, rfl⟩
private def boundaryRegressionTrace3 :
    DeleteTrace boundaryRegressionWhole3 3 boundaryRegressionWhole2 := by
  refine
    { states := [
        DeleteState.start boundaryRegressionWhole3 3,
        ⟨3, .node .red 2 boundaryRegressionCore
          (.node .black 3 .nil .nil),
          [Frame.right .black 0 boundaryRegressionLeft], .search⟩,
        ⟨3, .node .black 3 .nil .nil,
          boundaryRegressionContext.cursor, .search⟩,
        ⟨3, .nil, boundaryRegressionContext.cursor, .fixup⟩,
        ⟨3, .node .red 2 (.node .red 1 .nil .nil) .nil,
          [Frame.right .black 0 boundaryRegressionLeft], .fixup⟩,
        ⟨3, boundaryRegressionWhole2, [], .rootFinalize⟩,
        DeleteState.finished boundaryRegressionWhole2 3],
      chain := ?_, begins := rfl, ends := rfl }
  apply DeleteChain.cons (DeleteStep.descendRight (by decide))
  apply DeleteChain.cons (DeleteStep.descendRight (by decide))
  apply DeleteChain.cons DeleteStep.eraseNoLeftBlack
  apply DeleteChain.cons (DeleteStep.blackSiblingChildrenBlackRight
    rfl rfl rfl rfl)
  apply DeleteChain.cons DeleteStep.fixupRed
  apply DeleteChain.cons DeleteStep.finalizeRoot
  exact DeleteChain.singleton _

private theorem boundaryRegression_three_push :
    DeleteBoundaryTransition .pushBlackRight
      ⟨3, .nil, boundaryRegressionContext.cursor, .fixup⟩
      ⟨3, .node .red 2 (.node .red 1 .nil .nil) .nil,
        [Frame.right .black 0 boundaryRegressionLeft], .fixup⟩ := by
  exact DeleteBoundaryTransition.pushBlackRight rfl rfl rfl rfl

private theorem boundaryRegression_three_first_push :
    ∃ event : DeleteBoundaryConsumption boundaryRegressionTrace3
        boundaryRegressionContext .nil,
      event.occurrence.rule = .pushBlackRight := by
  let occurrence : DeleteBoundaryOccurrence boundaryRegressionTrace3 :=
    { rule := .pushBlackRight
      boundary := ⟨3, .nil, boundaryRegressionContext.cursor, .fixup⟩
      next := ⟨3, .node .red 2 (.node .red 1 .nil .nil) .nil,
        [Frame.right .black 0 boundaryRegressionLeft], .fixup⟩
      beforeStates := [
        DeleteState.start boundaryRegressionWhole3 3,
        ⟨3, .node .red 2 boundaryRegressionCore
          (.node .black 3 .nil .nil),
          [Frame.right .black 0 boundaryRegressionLeft], .search⟩,
        ⟨3, .node .black 3 .nil .nil,
          boundaryRegressionContext.cursor, .search⟩]
      afterStates := [
        ⟨3, boundaryRegressionWhole2, [], .rootFinalize⟩,
        DeleteState.finished boundaryRegressionWhole2 3]
      decomposition := rfl
      transition := boundaryRegression_three_push }
  refine ⟨{
    occurrence := occurrence
    atBoundary := ⟨rfl, rfl, rfl, rfl⟩
    focusBlack := rfl
    consumesFrame := ⟨by decide, by decide⟩
    firstConsumption := ?_ }, rfl⟩
  intro state member
  simp only [occurrence, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  all_goals simp [DeleteState.start]

end RedBlackRat.Construction
