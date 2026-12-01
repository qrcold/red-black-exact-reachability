import RedBlackRat.Construction.Specs
import RedBlackRat.CLRS.InsertCorrect

namespace RedBlackRat.Construction

open RedBlackRat
open RedBlackRat.CLRS

private def ratLE (left right : Rat) : Bool := decide (left ≤ right)

/-- A permutation-equivalent supply whose keys are sorted increasingly. -/
def RightAuxSupply.sorted
    {interval : KeyInterval} {whole subtree : Tree} {count : Nat}
    (supply : RightAuxSupply interval whole subtree count) :
    RightAuxSupply interval whole subtree count :=
  { keys := supply.keys.mergeSort ratLE
    length_eq := by simpa using supply.length_eq
    nodup := (List.mergeSort_perm supply.keys ratLE).nodup_iff.mpr
      supply.nodup
    fresh := by
      intro key member
      exact supply.fresh key (List.mem_mergeSort.mp member)
    within := by
      intro key member
      exact supply.within key (List.mem_mergeSort.mp member)
    rightOfSubtree := by
      intro oldKey oldMember newKey newMember
      exact supply.rightOfSubtree oldKey oldMember newKey
        (List.mem_mergeSort.mp newMember) }

theorem RightAuxSupply.sorted_perm
    {interval : KeyInterval} {whole subtree : Tree} {count : Nat}
    (supply : RightAuxSupply interval whole subtree count) :
    supply.sorted.keys.Perm supply.keys :=
  List.mergeSort_perm supply.keys ratLE

theorem RightAuxSupply.sorted_pairwise
    {interval : KeyInterval} {whole subtree : Tree} {count : Nat}
    (supply : RightAuxSupply interval whole subtree count) :
    supply.sorted.keys.Pairwise (fun left right => left ≤ right) := by
  change (supply.keys.mergeSort ratLE).Pairwise
    (fun left right => left ≤ right)
  have sorted := List.pairwise_mergeSort
    (le := ratLE)
    (by
      intro first second third firstSecond secondThird
      simp only [ratLE, decide_eq_true_eq] at firstSecond secondThird ⊢
      grind)
    (by
      intro first second
      simp only [ratLE, Bool.or_eq_true, decide_eq_true_eq]
      grind)
    supply.keys
  simpa [ratLE] using sorted

/-- The sorted supply is strictly increasing; `Nodup` rules out equality in
    the nondecreasing order returned by `mergeSort`. -/
theorem RightAuxSupply.sorted_strictPairwise
    {interval : KeyInterval} {whole subtree : Tree} {count : Nat}
    (supply : RightAuxSupply interval whole subtree count) :
    supply.sorted.keys.Pairwise (fun left right => left < right) := by
  exact List.Pairwise.imp₂
    (fun _ _ lessOrEqual notEqual => by grind)
    supply.sorted_pairwise supply.sorted.nodup

def RightAuxSupply.firstHalf
    {interval : KeyInterval} {whole subtree : Tree} {height : Nat}
    (supply : RightAuxSupply interval whole subtree (2 ^ (height + 1))) :
    RightAuxSupply interval whole subtree (2 ^ height) :=
  { keys := supply.sorted.keys.take (2 ^ height)
    length_eq := by
      rw [List.length_take, supply.sorted.length_eq, Nat.pow_succ]
      omega
    nodup := supply.sorted.nodup.take
    fresh := by
      intro key member
      exact supply.sorted.fresh key (List.mem_of_mem_take member)
    within := by
      intro key member
      exact supply.sorted.within key (List.mem_of_mem_take member)
    rightOfSubtree := by
      intro oldKey oldMember newKey newMember
      exact supply.sorted.rightOfSubtree oldKey oldMember newKey
        (List.mem_of_mem_take newMember) }

def RightAuxSupply.secondHalf
    {interval : KeyInterval} {whole subtree : Tree} {height : Nat}
    (supply : RightAuxSupply interval whole subtree (2 ^ (height + 1))) :
    RightAuxSupply interval whole subtree (2 ^ height) :=
  { keys := supply.sorted.keys.drop (2 ^ height)
    length_eq := by
      rw [List.length_drop, supply.sorted.length_eq, Nat.pow_succ]
      omega
    nodup := supply.sorted.nodup.drop
    fresh := by
      intro key member
      exact supply.sorted.fresh key (List.mem_of_mem_drop member)
    within := by
      intro key member
      exact supply.sorted.within key (List.mem_of_mem_drop member)
    rightOfSubtree := by
      intro oldKey oldMember newKey newMember
      exact supply.sorted.rightOfSubtree oldKey oldMember newKey
        (List.mem_of_mem_drop newMember) }

theorem RightAuxSupply.halves_perm
    {interval : KeyInterval} {whole subtree : Tree} {height : Nat}
    (supply : RightAuxSupply interval whole subtree (2 ^ (height + 1))) :
    ((supply.firstHalf.keys ++ supply.secondHalf.keys).Perm supply.keys) := by
  rw [show supply.firstHalf.keys =
      supply.sorted.keys.take (2 ^ height) by rfl,
    show supply.secondHalf.keys =
      supply.sorted.keys.drop (2 ^ height) by rfl,
    List.take_append_drop]
  exact supply.sorted_perm

theorem RightAuxSupply.firstHalf_lt_secondHalf
    {interval : KeyInterval} {whole subtree : Tree} {height : Nat}
    (supply : RightAuxSupply interval whole subtree (2 ^ (height + 1))) :
    ∀ lowerKey ∈ supply.firstHalf.keys,
      ∀ upperKey ∈ supply.secondHalf.keys, lowerKey < upperKey := by
  intro lowerKey lowerMember upperKey upperMember
  change lowerKey ∈ supply.sorted.keys.take (2 ^ height) at lowerMember
  change upperKey ∈ supply.sorted.keys.drop (2 ^ height) at upperMember
  have lowerLeUpper :=
    supply.sorted_pairwise.rel_of_mem_take_of_mem_drop
      lowerMember upperMember
  have lowerNeUpper :=
    supply.sorted.nodup.rel_of_mem_take_of_mem_drop
      lowerMember upperMember
  grind

/-- The lower `2 ^ height - 1` keys used by the recursive `A_height` call. -/
def RightAuxSupply.aFirstPart
    {interval : KeyInterval} {whole subtree : Tree} {height : Nat}
    (supply : RightAuxSupply interval whole subtree
      (2 ^ (height + 1) - 1)) :
    RightAuxSupply interval whole subtree (2 ^ height - 1) :=
  { keys := supply.sorted.keys.take (2 ^ height - 1)
    length_eq := by
      rw [List.length_take, supply.sorted.length_eq, Nat.pow_succ]
      omega
    nodup := supply.sorted.nodup.take
    fresh := by
      intro key member
      exact supply.sorted.fresh key (List.mem_of_mem_take member)
    within := by
      intro key member
      exact supply.sorted.within key (List.mem_of_mem_take member)
    rightOfSubtree := by
      intro oldKey oldMember newKey newMember
      exact supply.sorted.rightOfSubtree oldKey oldMember newKey
        (List.mem_of_mem_take newMember) }

/-- The upper `2 ^ height` keys used by the following `B_height` call. -/
def RightAuxSupply.aSecondPart
    {interval : KeyInterval} {whole subtree : Tree} {height : Nat}
    (supply : RightAuxSupply interval whole subtree
      (2 ^ (height + 1) - 1)) :
    RightAuxSupply interval whole subtree (2 ^ height) :=
  { keys := supply.sorted.keys.drop (2 ^ height - 1)
    length_eq := by
      rw [List.length_drop, supply.sorted.length_eq, Nat.pow_succ]
      have powerPos : 0 < 2 ^ height := Nat.pow_pos (by decide)
      omega
    nodup := supply.sorted.nodup.drop
    fresh := by
      intro key member
      exact supply.sorted.fresh key (List.mem_of_mem_drop member)
    within := by
      intro key member
      exact supply.sorted.within key (List.mem_of_mem_drop member)
    rightOfSubtree := by
      intro oldKey oldMember newKey newMember
      exact supply.sorted.rightOfSubtree oldKey oldMember newKey
        (List.mem_of_mem_drop newMember) }

theorem RightAuxSupply.aParts_perm
    {interval : KeyInterval} {whole subtree : Tree} {height : Nat}
    (supply : RightAuxSupply interval whole subtree
      (2 ^ (height + 1) - 1)) :
    (supply.aFirstPart.keys ++ supply.aSecondPart.keys).Perm supply.keys := by
  rw [show supply.aFirstPart.keys =
      supply.sorted.keys.take (2 ^ height - 1) by rfl,
    show supply.aSecondPart.keys =
      supply.sorted.keys.drop (2 ^ height - 1) by rfl,
    List.take_append_drop]
  exact supply.sorted_perm

theorem RightAuxSupply.aFirstPart_lt_aSecondPart
    {interval : KeyInterval} {whole subtree : Tree} {height : Nat}
    (supply : RightAuxSupply interval whole subtree
      (2 ^ (height + 1) - 1)) :
    ∀ lowerKey ∈ supply.aFirstPart.keys,
      ∀ upperKey ∈ supply.aSecondPart.keys, lowerKey < upperKey := by
  intro lowerKey lowerMember upperKey upperMember
  change lowerKey ∈ supply.sorted.keys.take (2 ^ height - 1) at lowerMember
  change upperKey ∈ supply.sorted.keys.drop (2 ^ height - 1) at upperMember
  have lowerLeUpper :=
    supply.sorted_pairwise.rel_of_mem_take_of_mem_drop
      lowerMember upperMember
  have lowerNeUpper :=
    supply.sorted.nodup.rel_of_mem_take_of_mem_drop
      lowerMember upperMember
  grind

def RightAuxSupply.restrict
    {sourceInterval targetInterval : KeyInterval}
    {whole sourceSubtree targetSubtree : Tree} {count : Nat}
    (supply : RightAuxSupply sourceInterval whole sourceSubtree count)
    (within : KeysFit targetInterval supply.keys)
    (rightOfTarget :
      ∀ oldKey ∈ targetSubtree.keys, ∀ newKey ∈ supply.keys,
        oldKey < newKey) :
    RightAuxSupply targetInterval whole targetSubtree count :=
  { keys := supply.keys
    length_eq := supply.length_eq
    nodup := supply.nodup
    fresh := supply.fresh
    within := within
    rightOfSubtree := rightOfTarget }

theorem IsU.existsIdentityDecomposition
    {height : Nat} {tree : Tree}
    (shape : IsU height tree) (ordered : BST tree) :
    ∃ coreTree globalAux,
      IsE height coreTree ∧
      AIdentityLayout height coreTree globalAux tree ∧
      KeysSubset coreTree.keys tree.keys ∧
      KeysDisjoint coreTree.keys globalAux ∧
      KeysSubset globalAux tree.keys ∧
      KeysSubset tree.keys (coreTree.keys ++ globalAux) := by
  cases shape with
  | zero =>
      exact ⟨.nil, [], IsE.zero, ⟨rfl, rfl⟩,
        by simp [KeysSubset, Tree.keys],
        by simp [KeysDisjoint, Tree.keys],
        by simp [KeysSubset, Tree.keys],
        by simp [KeysSubset, Tree.keys]⟩
  | @succ height rootKey redKey left redLeft redRight
      leftE redLeftE redRightU =>
      let coreTree := Tree.node .black rootKey left redLeft
      let globalAux := redKey :: redRight.keys
      rcases ordered with
        ⟨leftBST, rightBST, leftLtRoot, rightGtRoot⟩
      rcases rightBST with
        ⟨redLeftBST, redRightBST, redLeftLtRed, redRightGtRed⟩
      have rootLtRed : rootKey < redKey :=
        rightGtRoot redKey (by simp [Tree.keys])
      refine ⟨coreTree, globalAux, IsE.succ leftE redLeftE,
        ?_, ?_, ?_, ?_, ?_⟩
      · exact ⟨rootKey, left, redLeft, redKey, redRight,
          rfl, rfl, leftE, redLeftE, redRightU,
          by simp [globalAux], by
            intro key member
            simpa [globalAux] using
              (show key = redKey ∨ key ∈ redRight.keys from Or.inr member)⟩
      · intro key member
        simp only [coreTree, Tree.keys, List.mem_cons,
          List.mem_append] at member ⊢
        rcases member with equal | inChildren
        · exact Or.inl equal
        · rcases inChildren with inLeft | inRedLeft
          · exact Or.inr (Or.inl inLeft)
          · exact Or.inr (Or.inr (Or.inr (Or.inl inRedLeft)))
      · intro key coreMember auxMember
        simp only [coreTree, Tree.keys, List.mem_cons,
          List.mem_append] at coreMember
        simp only [globalAux, List.mem_cons] at auxMember
        have coreLtRed : key < redKey := by
          rcases coreMember with equal | inChildren
          · subst key
            exact rootLtRed
          · rcases inChildren with inLeft | inRedLeft
            · have keyLtRoot := leftLtRoot key inLeft
              grind
            · exact redLeftLtRed key inRedLeft
        rcases auxMember with equal | inRedRight
        · subst key
          grind
        · have redLtCore := redRightGtRed key inRedRight
          grind
      · intro key member
        simp only [globalAux, List.mem_cons] at member
        simp only [Tree.keys, List.mem_cons, List.mem_append]
        rcases member with equal | inRedRight
        · exact Or.inr (Or.inr (Or.inl equal))
        · exact Or.inr (Or.inr (Or.inr (Or.inr inRedRight)))
      · intro key member
        simp only [Tree.keys, coreTree, globalAux, List.mem_cons,
          List.mem_append] at member ⊢
        rcases member with equal | inRest
        · exact Or.inl (Or.inl equal)
        · rcases inRest with inLeft | inRight
          · exact Or.inl (Or.inr (Or.inl inLeft))
          · rcases inRight with equal | inRedChildren
            · exact Or.inr (Or.inl equal)
            · rcases inRedChildren with inRedLeft | inRedRight
              · exact Or.inl (Or.inr (Or.inr inRedLeft))
              · exact Or.inr (Or.inr inRedRight)

structure AInput (height : Nat) (whole subtree : Tree) (context : Context)
    (core : ProtectedCore) : Prop extends
    LocalInput whole subtree context core where
  shape : IsE height subtree
  protectedCoversInput : core.keys.Perm subtree.keys

structure AWitness (height : Nat) (whole subtree : Tree) (context : Context)
    (core : ProtectedCore)
    (supply : RightAuxSupply context.interval whole subtree
      (2 ^ height - 1)) where
  finalWhole : Tree
  finalSubtree : Tree
  program : List Rat
  run : RBInsertRun program whole finalWhole
  usesSupply : ProgramUses supply program
  operationCount : program.length = 2 ^ height - 1
  finalRB : RBTree finalWhole
  finalLocated : context.Locates finalWhole finalSubtree
  finalBST : BST finalSubtree
  finalShape : IsU height finalSubtree
  finalIdentityLayout :
    AIdentityLayout height subtree supply.keys finalSubtree
  protectedKeysPreserved : core.KeysPreserved subtree finalSubtree
  originalRootKey : subtree.rootKey = finalSubtree.rootKey
  originalRootBlack : finalSubtree = .nil ∨ finalSubtree.rootColor = .black
  exactLocalKeys : finalSubtree.keys.Perm (subtree.keys ++ program)

/-- The unproved A_h obligation.  This definition asserts no theorem and
    introduces no axiom. -/
def AStatement : Prop :=
  ∀ (height : Nat) (whole subtree : Tree) (context : Context)
    (core : ProtectedCore)
    (supply : RightAuxSupply context.interval whole subtree
      (2 ^ height - 1)),
    AInput height whole subtree context core →
    Nonempty (AWitness height whole subtree context core supply)

/-- The height-zero branch of `AStatement`. -/
theorem aStatement_zero
    (whole subtree : Tree) (context : Context) (core : ProtectedCore)
    (supply : RightAuxSupply context.interval whole subtree (2 ^ 0 - 1))
    (input : AInput 0 whole subtree context core) :
    Nonempty (AWitness 0 whole subtree context core supply) := by
  cases input.shape
  have supplyLength : supply.keys.length = 0 := by
    simpa using supply.length_eq
  have supplyKeys : supply.keys = [] := by
    cases keysEq : supply.keys with
    | nil => rfl
    | cons key keys => simp [keysEq] at supplyLength
  refine ⟨{
    finalWhole := whole
    finalSubtree := .nil
    program := []
    run := RBInsertRun.nil input.globalRB
    usesSupply := by simp [ProgramUses, supplyKeys]
    operationCount := by simp
    finalRB := input.globalRB
    finalLocated := input.located
    finalBST := input.localBST
    finalShape := IsU.zero
    finalIdentityLayout := ⟨rfl, rfl⟩
    protectedKeysPreserved :=
      ⟨input.protectedKeysPresent, input.protectedKeysPresent⟩
    originalRootKey := rfl
    originalRootBlack := Or.inl rfl
    exactLocalKeys := by simp [Tree.keys]
  }⟩

structure BInput (height : Nat) (whole subtree : Tree) (context : Context)
    (coreTree : Tree) (core : ProtectedCore) (globalAux : List Rat) : Prop extends
    LocalInput whole subtree context core where
  shape : IsU height subtree
  coreShape : IsE height coreTree
  inputIdentityLayout :
    AIdentityLayout height coreTree globalAux subtree
  protectedCoversCore : core.keys.Perm coreTree.keys
  protectedAuxDisjoint : KeysDisjoint core.keys globalAux
  inputClassified : KeysSubset subtree.keys (core.keys ++ globalAux)

/-- B returns both a pending local boundary and the completed global insertion.
    These are intentionally distinct objects. -/
structure BWitness (height : Nat) (whole subtree : Tree) (context : Context)
    (coreTree : Tree) (core : ProtectedCore) (globalAux : List Rat)
    (supply : RightAuxSupply context.interval whole subtree
      (2 ^ height)) where
  prefixProgram : List Rat
  lastKey : Rat
  beforeLast : Tree
  finalWhole : Tree
  prefixRun : RBInsertRun prefixProgram whole beforeLast
  beforeLastRB : RBTree beforeLast
  lastTrace : InsertTrace beforeLast lastKey finalWhole
  finalRB : RBTree finalWhole
  usesSupply : ProgramUses supply (prefixProgram ++ [lastKey])
  operationCount : prefixProgram.length + 1 = 2 ^ height

  boundarySubtree : Tree
  boundaryState : InsertState
  nextState : InsertState
  boundaryOccurrence : BoundaryOccurrence lastTrace
  boundaryState_eq : boundaryOccurrence.boundary = boundaryState
  nextState_eq : boundaryOccurrence.next = nextState
  atBoundary : AtLocalBoundary context boundarySubtree lastKey boundaryState
  boundaryShape :
    BLocalResult height coreTree (globalAux ++ supply.keys) boundarySubtree
  boundaryBST : BST boundarySubtree
  boundaryFits : Fits context.interval boundarySubtree
  protectedAtBoundary : core.KeysHold boundarySubtree
  exactBoundaryKeys :
    boundarySubtree.keys.Perm (subtree.keys ++ prefixProgram ++ [lastKey])

/-- The unproved B_h obligation.  Its boundary event is part of the final
    insertion's real trace, and that trace continues to `finalWhole`. -/
def BStatement : Prop :=
  ∀ (height : Nat) (whole subtree : Tree) (context : Context)
    (coreTree : Tree) (core : ProtectedCore) (globalAux : List Rat)
    (supply : RightAuxSupply context.interval whole subtree
      (2 ^ height)),
    BInput height whole subtree context coreTree core globalAux →
    Nonempty
      (BWitness height whole subtree context coreTree core globalAux supply)

/-- The height-zero branch of `BStatement`. -/
theorem bStatement_zero
    (whole subtree : Tree) (context : Context)
    (coreTree : Tree) (core : ProtectedCore) (globalAux : List Rat)
    (supply : RightAuxSupply context.interval whole subtree (2 ^ 0))
    (input : BInput 0 whole subtree context coreTree core globalAux) :
    Nonempty
      (BWitness 0 whole subtree context coreTree core globalAux supply) := by
  cases input.shape
  cases input.coreShape
  have supplyLength : supply.keys.length = 1 := by
    simpa using supply.length_eq
  cases keysEq : supply.keys with
  | nil =>
      simp [keysEq] at supplyLength
  | cons lastKey rest =>
      cases restEq : rest with
      | cons second tail =>
          simp [keysEq, restEq] at supplyLength
      | nil =>
          have supplyKeys : supply.keys = [lastKey] := by
            simpa [restEq] using keysEq
          have lastMember : lastKey ∈ supply.keys := by
            simp [supplyKeys]
          have lastFresh : lastKey ∉ whole.keys :=
            supply.fresh lastKey lastMember
          have lastFits : context.interval.Contains lastKey :=
            supply.within lastKey lastMember
          rcases exists_insertTrace_with_located_nil_boundary
              input.globalRB input.located lastFits lastFresh with
            ⟨finalWhole, trace, occurrence, boundaryEq⟩
          refine ⟨{
            prefixProgram := []
            lastKey := lastKey
            beforeLast := whole
            finalWhole := finalWhole
            prefixRun := RBInsertRun.nil input.globalRB
            beforeLastRB := input.globalRB
            lastTrace := trace
            finalRB := trace.preservesRBTree input.globalRB
            usesSupply := ?_
            operationCount := by simp
            boundarySubtree := .node .red lastKey .nil .nil
            boundaryState :=
              ⟨lastKey, .node .red lastKey .nil .nil,
                context.cursor, .fixup⟩
            nextState := occurrence.next
            boundaryOccurrence := occurrence
            boundaryState_eq := boundaryEq
            nextState_eq := rfl
            atBoundary := ?_
            boundaryShape := ?_
            boundaryBST := ?_
            boundaryFits := ?_
            protectedAtBoundary := ?_
            exactBoundaryKeys := ?_
          }⟩
          · simp [ProgramUses, supplyKeys]
          · exact ⟨rfl, rfl, rfl, rfl⟩
          · refine ⟨lastKey, .nil, rfl, IsE.zero, IsU.zero, ?_, ?_⟩
            · simp [supplyKeys]
            · intro key member
              simp [Tree.keys] at member
          · simp [BST, Tree.keys]
          · exact Fits.node lastFits
              (by simp [Fits, Tree.keys])
              (by simp [Fits, Tree.keys])
          · intro key member
            have absent := input.protectedKeysPresent key member
            simp [Tree.Contains, Tree.keys] at absent
          · simp [Tree.keys]

theorem BoundaryTransition.force_rrRight
    {key : Rat} {focus : Tree} {parentKey : Rat} {parentLeft : Tree}
    {grandKey : Rat} {uncle : Tree} {outer : Cursor}
    {rule : BoundaryRule} {after : InsertState}
    (transition : BoundaryTransition rule
      ⟨key, focus,
        Frame.right .red parentKey parentLeft ::
        Frame.right .black grandKey uncle :: outer, .fixup⟩ after)
    (uncleBlack : uncle.rootColor = .black) :
    rule = .rrRight ∧
      after =
        ⟨key, focus,
          Frame.right .black parentKey
            (.node .red grandKey uncle parentLeft) :: outer, .fixup⟩ := by
  cases transition <;> simp_all [Frame.right, Tree.rootColor]

theorem BoundaryTransition.force_uncleRedRight
    {key : Rat} {focus : Tree} {parentKey : Rat} {parentLeft : Tree}
    {grandKey : Rat} {uncle : Tree} {outer : Cursor}
    {rule : BoundaryRule} {after : InsertState}
    (transition : BoundaryTransition rule
      ⟨key, focus,
        Frame.right .red parentKey parentLeft ::
        Frame.right .black grandKey uncle :: outer, .fixup⟩ after)
    (focusRed : focus.rootColor = .red)
    (uncleRed : uncle.rootColor = .red) :
    rule = .uncleRedRight ∧
      after =
        ⟨key,
          .node .red grandKey
            (uncle.recolor .black)
            ((Tree.node .red parentKey parentLeft focus).recolor .black),
          outer, .fixup⟩ := by
  cases transition <;>
    simp_all [Frame.right, Frame.plug, Tree.rootColor]

theorem BoundaryTransition.force_blackParent
    {key : Rat} {focus : Tree} {parentKey : Rat} {parentLeft : Tree}
    {outer : Cursor} {rule : BoundaryRule} {after : InsertState}
    (transition : BoundaryTransition rule
      ⟨key, focus,
        Frame.right .black parentKey parentLeft :: outer, .fixup⟩ after) :
    rule = .blackParent ∧
      after =
        ⟨key,
          Cursor.plug outer
            (.node .black parentKey parentLeft focus),
          [], .rootFinalize⟩ := by
  cases transition <;>
    simp_all [Frame.right, Frame.plug, Tree.rootColor]

/-- The result of the first recursive `B_height` call inside the successor
    construction, including the genuine outer `rrRight` boundary step. -/
structure BSuccFirstStage
    (height : Nat) (whole subtree : Tree) (context : Context)
    (coreTree : Tree) (core : ProtectedCore) (globalAux : List Rat)
    (supply : RightAuxSupply context.interval whole subtree
      (2 ^ (height + 1))) where
  rootKey : Rat
  left : Tree
  right : Tree
  auxiliaryRoot : Rat
  innerSubtree : Tree
  coreTree_eq : coreTree = .node .black rootKey left right
  subtree_eq : subtree = .node .black rootKey left
    (.node .red auxiliaryRoot right innerSubtree)
  leftShape : IsE height left
  rightShape : IsE height right
  innerShape : IsU height innerSubtree
  outerLocated : context.Locates whole subtree
  auxiliaryRoot_mem_globalAux : auxiliaryRoot ∈ globalAux
  innerKeys_globalAux : KeysSubset innerSubtree.keys globalAux
  protectedCoversCore : core.keys.Perm coreTree.keys

  firstContext : Context
  firstCoreTree : Tree
  firstCore : ProtectedCore
  firstGlobalAux : List Rat
  firstContext_cursor_eq : firstContext.cursor =
    Frame.right .red auxiliaryRoot right ::
    Frame.right .black rootKey left :: context.cursor
  firstContext_interval_eq : firstContext.interval =
    (context.interval.rightOf rootKey).rightOf auxiliaryRoot
  firstGlobalAuxPresent :
    KeysSubset firstGlobalAux innerSubtree.keys
  firstSupply : RightAuxSupply firstContext.interval whole innerSubtree
    (2 ^ height)
  secondSupply : RightAuxSupply firstContext.interval whole innerSubtree
    (2 ^ height)
  supplyPartition :
    (firstSupply.keys ++ secondSupply.keys).Perm supply.keys
  supplyOrdered :
    ∀ lowerKey ∈ firstSupply.keys,
      ∀ upperKey ∈ secondSupply.keys, lowerKey < upperKey
  firstInput : BInput height whole innerSubtree firstContext
    firstCoreTree firstCore firstGlobalAux
  firstWitness : BWitness height whole innerSubtree firstContext
    firstCoreTree firstCore firstGlobalAux firstSupply

  rrTransition : BoundaryTransition .rrRight
    firstWitness.boundaryOccurrence.boundary
    ⟨firstWitness.lastKey, firstWitness.boundarySubtree,
      Frame.right .black auxiliaryRoot
        (.node .red rootKey left right) :: context.cursor, .fixup⟩
  rrNext_eq : firstWitness.boundaryOccurrence.next =
    ⟨firstWitness.lastKey, firstWitness.boundarySubtree,
      Frame.right .black auxiliaryRoot
        (.node .red rootKey left right) :: context.cursor, .fixup⟩

/-- The first, and only the first, recursive call in the successor branch of
    `BStatement`.  The second recursive call is intentionally not started. -/
theorem bStatement_succ_firstStage
    (height : Nat)
    (ih :
      ∀ (recursiveWhole recursiveSubtree : Tree)
        (recursiveContext : Context) (recursiveCoreTree : Tree)
        (recursiveCore : ProtectedCore) (recursiveGlobalAux : List Rat)
        (recursiveSupply : RightAuxSupply recursiveContext.interval
          recursiveWhole recursiveSubtree (2 ^ height)),
        BInput height recursiveWhole recursiveSubtree recursiveContext
          recursiveCoreTree recursiveCore recursiveGlobalAux →
        Nonempty (BWitness height recursiveWhole recursiveSubtree
          recursiveContext recursiveCoreTree recursiveCore
          recursiveGlobalAux recursiveSupply))
    (whole subtree : Tree) (context : Context)
    (coreTree : Tree) (core : ProtectedCore) (globalAux : List Rat)
    (supply : RightAuxSupply context.interval whole subtree
      (2 ^ (height + 1)))
    (input : BInput (height + 1) whole subtree context
      coreTree core globalAux) :
    Nonempty (BSuccFirstStage height whole subtree context
      coreTree core globalAux supply) := by
  rcases input.inputIdentityLayout with
    ⟨rootKey, left, right, auxiliaryRoot, innerSubtree,
      coreTreeEq, subtreeEq, leftShape, rightShape, innerShape,
      auxiliaryRootMember, innerKeysAux⟩
  subst coreTree
  subst subtree
  have rightBST : BST (.node .red auxiliaryRoot right innerSubtree) :=
    input.localBST.2.1
  have innerBST : BST innerSubtree := rightBST.2.1
  rcases IsU.existsIdentityDecomposition innerShape innerBST with
    ⟨firstCoreTree, firstGlobalAux, firstCoreShape,
      firstIdentity, firstCorePresent, firstDisjoint,
      firstGlobalAuxPresent, firstClassified⟩
  let firstContext : Context :=
    { cursor :=
        Frame.right .red auxiliaryRoot right ::
        Frame.right .black rootKey left :: context.cursor
      interval :=
        (context.interval.rightOf rootKey).rightOf auxiliaryRoot }
  have rightLocated :=
    Cursor.FitsAt.rightChild input.located.2 input.localBST
  have innerLocalized :=
    Cursor.FitsAt.rightChild rightLocated rightBST
  have firstLocated : firstContext.Locates whole innerSubtree := by
    constructor
    · simpa [firstContext, Context.plug, Cursor.plug,
        Frame.right, Frame.plug] using input.located.1
    · simpa [firstContext] using innerLocalized
  let outerFirst := supply.firstHalf
  let outerSecond := supply.secondHalf
  have auxiliaryRootInSubtree :
      auxiliaryRoot ∈
        (Tree.node .black rootKey left
          (Tree.node .red auxiliaryRoot right innerSubtree)).keys := by
    simp [Tree.keys]
  have firstWithin : KeysFit firstContext.interval outerFirst.keys := by
    intro key member
    have outerFits := outerFirst.within key member
    have auxiliaryRootLt := outerFirst.rightOfSubtree auxiliaryRoot
      auxiliaryRootInSubtree key member
    exact ⟨auxiliaryRootLt, outerFits.2⟩
  have secondWithin : KeysFit firstContext.interval outerSecond.keys := by
    intro key member
    have outerFits := outerSecond.within key member
    have auxiliaryRootLt := outerSecond.rightOfSubtree auxiliaryRoot
      auxiliaryRootInSubtree key member
    exact ⟨auxiliaryRootLt, outerFits.2⟩
  have firstRight :
      ∀ oldKey ∈ innerSubtree.keys, ∀ newKey ∈ outerFirst.keys,
        oldKey < newKey := by
    intro oldKey oldMember newKey newMember
    exact outerFirst.rightOfSubtree oldKey
      (by simp [Tree.keys, oldMember]) newKey newMember
  have secondRight :
      ∀ oldKey ∈ innerSubtree.keys, ∀ newKey ∈ outerSecond.keys,
        oldKey < newKey := by
    intro oldKey oldMember newKey newMember
    exact outerSecond.rightOfSubtree oldKey
      (by simp [Tree.keys, oldMember]) newKey newMember
  let firstSupply := outerFirst.restrict firstWithin firstRight
  let secondSupply := outerSecond.restrict secondWithin secondRight
  have supplyPartition :
      (firstSupply.keys ++ secondSupply.keys).Perm supply.keys := by
    simpa [firstSupply, secondSupply, RightAuxSupply.restrict,
      outerFirst, outerSecond] using supply.halves_perm
  have supplyOrdered :
      ∀ lowerKey ∈ firstSupply.keys,
        ∀ upperKey ∈ secondSupply.keys, lowerKey < upperKey := by
    simpa [firstSupply, secondSupply, RightAuxSupply.restrict,
      outerFirst, outerSecond] using supply.firstHalf_lt_secondHalf
  let firstCore : ProtectedCore :=
    { keys := firstCoreTree.keys
      edges := [] }
  have firstInput : BInput height whole innerSubtree firstContext
      firstCoreTree firstCore firstGlobalAux :=
    { globalRB := input.globalRB
      located := firstLocated
      localBST := innerBST
      intervalValid := firstLocated.intervalValid
      protectedKeysPresent := by
        intro key member
        exact firstCorePresent key member
      shape := innerShape
      coreShape := firstCoreShape
      inputIdentityLayout := firstIdentity
      protectedCoversCore := List.Perm.refl _
      protectedAuxDisjoint := firstDisjoint
      inputClassified := firstClassified }
  rcases ih whole innerSubtree firstContext firstCoreTree firstCore
      firstGlobalAux firstSupply firstInput with ⟨firstWitness⟩
  have boundaryStateEq : firstWitness.boundaryState =
      ⟨firstWitness.lastKey, firstWitness.boundarySubtree,
        firstContext.cursor, .fixup⟩ := by
    rcases firstWitness.atBoundary with
      ⟨keyEq, focusEq, cursorEq, phaseEq⟩
    cases stateEq : firstWitness.boundaryState with
    | mk insertedKey focus cursor phase =>
        simp only [stateEq] at keyEq focusEq cursorEq phaseEq
        subst insertedKey
        subst focus
        subst cursor
        subst phase
        rfl
  have occurrenceBoundaryEq : firstWitness.boundaryOccurrence.boundary =
      ⟨firstWitness.lastKey, firstWitness.boundarySubtree,
        Frame.right .red auxiliaryRoot right ::
        Frame.right .black rootKey left :: context.cursor, .fixup⟩ := by
    simpa [firstContext] using
      firstWitness.boundaryState_eq.trans boundaryStateEq
  have transition := firstWitness.boundaryOccurrence.transition
  rw [occurrenceBoundaryEq] at transition
  rcases BoundaryTransition.force_rrRight transition leftShape.rootBlack with
    ⟨ruleEq, nextEq⟩
  have rrTransition : BoundaryTransition .rrRight
      firstWitness.boundaryOccurrence.boundary
      ⟨firstWitness.lastKey, firstWitness.boundarySubtree,
        Frame.right .black auxiliaryRoot
          (.node .red rootKey left right) :: context.cursor, .fixup⟩ := by
    simpa [occurrenceBoundaryEq, ruleEq, nextEq] using
      firstWitness.boundaryOccurrence.transition
  refine ⟨{
    rootKey := rootKey
    left := left
    right := right
    auxiliaryRoot := auxiliaryRoot
    innerSubtree := innerSubtree
    coreTree_eq := rfl
    subtree_eq := rfl
    leftShape := leftShape
    rightShape := rightShape
    innerShape := innerShape
    outerLocated := input.located
    auxiliaryRoot_mem_globalAux := auxiliaryRootMember
    innerKeys_globalAux := innerKeysAux
    protectedCoversCore := input.protectedCoversCore
    firstContext := firstContext
    firstCoreTree := firstCoreTree
    firstCore := firstCore
    firstGlobalAux := firstGlobalAux
    firstContext_cursor_eq := rfl
    firstContext_interval_eq := rfl
    firstGlobalAuxPresent := firstGlobalAuxPresent
    firstSupply := firstSupply
    secondSupply := secondSupply
    supplyPartition := supplyPartition
    supplyOrdered := supplyOrdered
    firstInput := firstInput
    firstWitness := firstWitness
    rrTransition := rrTransition
    rrNext_eq := nextEq
  }⟩

/-- The unused ordered upper half remains fresh after the first recursive
    insertion program, which uses exactly the lower half. -/
theorem BSuccFirstStage.secondSupply_fresh_final
    {height : Nat} {whole subtree : Tree} {context : Context}
    {coreTree : Tree} {core : ProtectedCore} {globalAux : List Rat}
    {supply : RightAuxSupply context.interval whole subtree
      (2 ^ (height + 1))}
    (stage : BSuccFirstStage height whole subtree context
      coreTree core globalAux supply) :
    ∀ key ∈ stage.secondSupply.keys,
      key ∉ stage.firstWitness.finalWhole.keys := by
  intro key upperMember finalMember
  have keyNotFirst : key ∉ stage.firstSupply.keys := by
    intro lowerMember
    have impossible :=
      stage.supplyOrdered key lowerMember key upperMember
    grind
  have keyNotProgram :
      key ∉ stage.firstWitness.prefixProgram ++
        [stage.firstWitness.lastKey] := by
    intro programMember
    exact keyNotFirst
      (stage.firstWitness.usesSupply.mem_iff.mp programMember)
  have keyNotWhole : key ∉ whole.keys :=
    stage.secondSupply.fresh key upperMember
  have finalMember' :=
    stage.firstWitness.lastTrace.keysPerm.mem_iff.mp finalMember
  simp only [List.mem_cons] at finalMember'
  rcases finalMember' with lastKeyEq | beforeLastMember
  · apply keyNotProgram
    simp [lastKeyEq]
  · rcases (stage.firstWitness.prefixRun.mem_final_iff key).mp
        beforeLastMember with prefixMember | wholeMember
    · exact keyNotProgram (List.mem_append_left _ prefixMember)
    · exact keyNotWhole wholeMember

/-- Determinism of the real trace suffix identifies the first recursive
    insertion's final tree with the tree exposed by the outer `rrRight`. -/
theorem BSuccFirstStage.finalWhole_eq_rotated
    {height : Nat} {whole subtree : Tree} {context : Context}
    {coreTree : Tree} {core : ProtectedCore} {globalAux : List Rat}
    {supply : RightAuxSupply context.interval whole subtree
      (2 ^ (height + 1))}
    (stage : BSuccFirstStage height whole subtree context
      coreTree core globalAux supply) :
    stage.firstWitness.finalWhole =
      context.plug
        (.node .black stage.auxiliaryRoot
          (.node .red stage.rootKey stage.left stage.right)
          stage.firstWitness.boundarySubtree) := by
  let rotated :=
    Tree.node .black stage.auxiliaryRoot
      (.node .red stage.rootKey stage.left stage.right)
      stage.firstWitness.boundarySubtree
  let rebuilt := context.plug rotated
  have outerRootBlack : Cursor.RootBlack context.cursor := by
    have wholeRootBlack : whole.rootColor = .black :=
      stage.firstInput.globalRB.2
    rw [stage.firstInput.located.1] at wholeRootBlack
    have firstCursorRootBlack :
        Cursor.RootBlack stage.firstContext.cursor :=
      Cursor.rootBlack_of_plug (by
        simpa [Context.plug] using wholeRootBlack)
    rw [stage.firstContext_cursor_eq] at firstCursorRootBlack
    exact firstCursorRootBlack.dropTwo
  have rebuiltRootBlack : rebuilt.rootColor = .black := by
    apply outerRootBlack.plug
    intro cursorEmpty
    rfl
  have rebuiltRecolor : rebuilt.recolor .black = rebuilt :=
    Tree.recolor_black_eq_of_rootColor rebuiltRootBlack
  have finalizeStep : InsertStep
      ⟨stage.firstWitness.lastKey, rebuilt, [], .rootFinalize⟩
      (InsertState.finished rebuilt stage.firstWitness.lastKey) := by
    simpa [InsertState.finished, rebuiltRecolor] using
      (InsertStep.finalizeRoot
        (key := stage.firstWitness.lastKey) (tree := rebuilt))
  have parentStep : InsertStep
      ⟨stage.firstWitness.lastKey, stage.firstWitness.boundarySubtree,
        Frame.right .black stage.auxiliaryRoot
          (.node .red stage.rootKey stage.left stage.right) ::
          context.cursor, .fixup⟩
      ⟨stage.firstWitness.lastKey, rebuilt, [], .rootFinalize⟩ := by
    simpa [rebuilt, rotated, Context.plug, Frame.right, Frame.plug] using
      (InsertStep.parentBlack
        (key := stage.firstWitness.lastKey)
        (focus := stage.firstWitness.boundarySubtree)
        (side := .right)
        (parentKey := stage.auxiliaryRoot)
        (sibling := .node .red stage.rootKey stage.left stage.right)
        (outer := context.cursor))
  have canonicalChain : InsertChain
      [⟨stage.firstWitness.lastKey, stage.firstWitness.boundarySubtree,
          Frame.right .black stage.auxiliaryRoot
            (.node .red stage.rootKey stage.left stage.right) ::
            context.cursor, .fixup⟩,
        ⟨stage.firstWitness.lastKey, rebuilt, [], .rootFinalize⟩,
        InsertState.finished rebuilt stage.firstWitness.lastKey] :=
    InsertChain.cons parentStep
      (InsertChain.cons finalizeStep (InsertChain.singleton _))
  let actualCompletion :=
    stage.firstWitness.boundaryOccurrence.nextCompletion
  have actualChain := actualCompletion.chain
  change InsertChain
    (stage.firstWitness.boundaryOccurrence.next ::
      stage.firstWitness.boundaryOccurrence.afterStates) at actualChain
  rw [stage.rrNext_eq] at actualChain
  have actualEnds := actualCompletion.ends
  change
    (stage.firstWitness.boundaryOccurrence.next ::
      stage.firstWitness.boundaryOccurrence.afterStates).getLast? =
      some (InsertState.finished stage.firstWitness.finalWhole
        stage.firstWitness.boundaryOccurrence.next.insertedKey) at actualEnds
  rw [stage.rrNext_eq] at actualEnds
  have finalEq : stage.firstWitness.finalWhole = rebuilt :=
    InsertChain.finished_unique actualChain canonicalChain
      rfl rfl actualEnds rfl
  simpa [rebuilt, rotated] using finalEq

/-- The second recursive `B_height` call after the first insertion has fully
    completed.  No claim about consuming its boundary is made here. -/
structure BSuccSecondStage
    (height : Nat) (whole subtree : Tree) (context : Context)
    (coreTree : Tree) (core : ProtectedCore) (globalAux : List Rat)
    (supply : RightAuxSupply context.interval whole subtree
      (2 ^ (height + 1)))
    (firstStage : BSuccFirstStage height whole subtree context
      coreTree core globalAux supply) where
  boundaryRoot : Rat
  secondSubtree : Tree
  boundarySubtree_eq : firstStage.firstWitness.boundarySubtree =
    .node .red boundaryRoot firstStage.firstCoreTree secondSubtree
  secondSubtreeShape : IsU height secondSubtree
  finalWhole_eq : firstStage.firstWitness.finalWhole =
    context.plug
      (.node .black firstStage.auxiliaryRoot
        (.node .red firstStage.rootKey firstStage.left firstStage.right)
        (.node .red boundaryRoot firstStage.firstCoreTree secondSubtree))

  secondContext : Context
  secondContext_cursor_eq : secondContext.cursor =
    Frame.right .red boundaryRoot firstStage.firstCoreTree ::
    Frame.right .black firstStage.auxiliaryRoot
      (.node .red firstStage.rootKey firstStage.left firstStage.right) ::
    context.cursor
  secondContext_interval_eq : secondContext.interval =
    (context.interval.rightOf firstStage.auxiliaryRoot).rightOf boundaryRoot
  secondCoreTree : Tree
  secondCore : ProtectedCore
  secondGlobalAux : List Rat
  secondSupply : RightAuxSupply secondContext.interval
    firstStage.firstWitness.finalWhole secondSubtree (2 ^ height)
  secondSupply_keys_eq :
    secondSupply.keys = firstStage.secondSupply.keys
  secondInput : BInput height firstStage.firstWitness.finalWhole
    secondSubtree secondContext secondCoreTree secondCore secondGlobalAux
  secondWitness : BWitness height firstStage.firstWitness.finalWhole
    secondSubtree secondContext secondCoreTree secondCore secondGlobalAux
    secondSupply

/-- Instantiate exactly the second recursive call in the successor branch.
    The resulting boundary is intentionally left untouched. -/
theorem bStatement_succ_secondStage
    (height : Nat)
    (ih :
      ∀ (recursiveWhole recursiveSubtree : Tree)
        (recursiveContext : Context) (recursiveCoreTree : Tree)
        (recursiveCore : ProtectedCore) (recursiveGlobalAux : List Rat)
        (recursiveSupply : RightAuxSupply recursiveContext.interval
          recursiveWhole recursiveSubtree (2 ^ height)),
        BInput height recursiveWhole recursiveSubtree recursiveContext
          recursiveCoreTree recursiveCore recursiveGlobalAux →
        Nonempty (BWitness height recursiveWhole recursiveSubtree
          recursiveContext recursiveCoreTree recursiveCore
          recursiveGlobalAux recursiveSupply))
    {whole subtree : Tree} {context : Context}
    {coreTree : Tree} {core : ProtectedCore} {globalAux : List Rat}
    {supply : RightAuxSupply context.interval whole subtree
      (2 ^ (height + 1))}
    (firstStage : BSuccFirstStage height whole subtree context
      coreTree core globalAux supply) :
    Nonempty (BSuccSecondStage height whole subtree context
      coreTree core globalAux supply firstStage) := by
  rcases firstStage.firstWitness.boundaryShape with
    ⟨boundaryRoot, secondSubtree, boundarySubtreeEq,
      firstBoundaryCoreShape, secondSubtreeShape,
      boundaryRootMember, secondKeysEarlier⟩
  have finalWholeEq := firstStage.finalWhole_eq_rotated
  rw [boundarySubtreeEq] at finalWholeEq
  have finalBST : BST firstStage.firstWitness.finalWhole :=
    firstStage.firstWitness.finalRB.1.1
  rw [finalWholeEq] at finalBST
  have rotatedBST : BST
      (.node .black firstStage.auxiliaryRoot
        (.node .red firstStage.rootKey firstStage.left firstStage.right)
        (.node .red boundaryRoot firstStage.firstCoreTree secondSubtree)) :=
    Cursor.bst_focus (cursor := context.cursor) finalBST
  have boundaryBST :
      BST (.node .red boundaryRoot firstStage.firstCoreTree secondSubtree) :=
    rotatedBST.2.1
  have secondBST : BST secondSubtree := boundaryBST.2.1
  have auxiliaryRootMember : firstStage.auxiliaryRoot ∈ subtree.keys := by
    have shapedMember : firstStage.auxiliaryRoot ∈
        (Tree.node .black firstStage.rootKey firstStage.left
          (.node .red firstStage.auxiliaryRoot firstStage.right
            firstStage.innerSubtree)).keys := by
      simp [Tree.keys]
    have keysEq := congrArg Tree.keys firstStage.subtree_eq
    exact keysEq.symm ▸ shapedMember
  have auxiliaryRootFits :
      context.interval.Contains firstStage.auxiliaryRoot :=
    firstStage.outerLocated.fits firstStage.auxiliaryRoot
      auxiliaryRootMember
  have boundaryFitsOuter :
      Fits context.interval
        (.node .red boundaryRoot firstStage.firstCoreTree secondSubtree) := by
    intro key member
    have nested := firstStage.firstWitness.boundaryFits key (by
      simpa [boundarySubtreeEq] using member)
    rw [firstStage.firstContext_interval_eq] at nested
    exact ⟨auxiliaryRootFits.1.trans nested.1, nested.2⟩
  have leftBranchSubset : KeysSubset
      (Tree.node .red firstStage.rootKey firstStage.left
        firstStage.right).keys
      subtree.keys := by
    intro key member
    have shapedMember : key ∈
        (Tree.node .black firstStage.rootKey firstStage.left
          (.node .red firstStage.auxiliaryRoot firstStage.right
            firstStage.innerSubtree)).keys := by
      simp only [Tree.keys, List.mem_cons, List.mem_append] at member ⊢
      rcases member with equal | inLeft | inRight
      · exact Or.inl equal
      · exact Or.inr (Or.inl inLeft)
      · exact Or.inr (Or.inr (Or.inr (Or.inl inRight)))
    have keysEq := congrArg Tree.keys firstStage.subtree_eq
    exact keysEq.symm ▸ shapedMember
  have rotatedFits : Fits context.interval
      (.node .black firstStage.auxiliaryRoot
        (.node .red firstStage.rootKey firstStage.left firstStage.right)
        (.node .red boundaryRoot firstStage.firstCoreTree secondSubtree)) := by
    intro key member
    simp only [Tree.keys, List.mem_cons, List.mem_append] at member
    rcases member with equal | inLeft | inBoundary
    · subst key
      exact auxiliaryRootFits
    · exact firstStage.outerLocated.fits key
        (leftBranchSubset key (by
          simpa only [Tree.keys, List.mem_cons, List.mem_append] using inLeft))
    · exact boundaryFitsOuter key (by
        simpa only [Tree.keys, List.mem_cons, List.mem_append] using inBoundary)
  have rotatedLocalized : Cursor.FitsAt context.cursor context.interval
      (.node .black firstStage.auxiliaryRoot
        (.node .red firstStage.rootKey firstStage.left firstStage.right)
        (.node .red boundaryRoot firstStage.firstCoreTree secondSubtree)) :=
    firstStage.outerLocated.2.replace rotatedFits
  have boundaryLocalized :=
    Cursor.FitsAt.rightChild rotatedLocalized rotatedBST
  have secondLocalized :=
    Cursor.FitsAt.rightChild boundaryLocalized boundaryBST
  let secondContext : Context :=
    { cursor :=
        Frame.right .red boundaryRoot firstStage.firstCoreTree ::
        Frame.right .black firstStage.auxiliaryRoot
          (.node .red firstStage.rootKey firstStage.left firstStage.right) ::
        context.cursor
      interval :=
        (context.interval.rightOf firstStage.auxiliaryRoot).rightOf
          boundaryRoot }
  have secondLocated : secondContext.Locates
      firstStage.firstWitness.finalWhole secondSubtree := by
    constructor
    · simpa [secondContext, Context.plug, Cursor.plug,
        Frame.right, Frame.plug] using finalWholeEq
    · simpa [secondContext] using secondLocalized
  have earlierLtSecond :
      ∀ oldKey ∈ firstStage.firstGlobalAux ++ firstStage.firstSupply.keys,
        ∀ newKey ∈ firstStage.secondSupply.keys, oldKey < newKey := by
    intro oldKey oldMember newKey newMember
    rcases List.mem_append.mp oldMember with globalMember | lowerMember
    · exact firstStage.secondSupply.rightOfSubtree oldKey
        (firstStage.firstGlobalAuxPresent oldKey globalMember)
        newKey newMember
    · exact firstStage.supplyOrdered oldKey lowerMember newKey newMember
  have secondWithin :
      KeysFit secondContext.interval firstStage.secondSupply.keys := by
    intro key member
    have oldWithin := firstStage.secondSupply.within key member
    rw [firstStage.firstContext_interval_eq] at oldWithin
    have boundaryLt := earlierLtSecond boundaryRoot boundaryRootMember
      key member
    exact ⟨boundaryLt, oldWithin.2⟩
  have secondRight :
      ∀ oldKey ∈ secondSubtree.keys,
        ∀ newKey ∈ firstStage.secondSupply.keys, oldKey < newKey := by
    intro oldKey oldMember newKey newMember
    exact earlierLtSecond oldKey (secondKeysEarlier oldKey oldMember)
      newKey newMember
  let secondSupply : RightAuxSupply secondContext.interval
      firstStage.firstWitness.finalWhole secondSubtree (2 ^ height) :=
    { keys := firstStage.secondSupply.keys
      length_eq := firstStage.secondSupply.length_eq
      nodup := firstStage.secondSupply.nodup
      fresh := firstStage.secondSupply_fresh_final
      within := secondWithin
      rightOfSubtree := secondRight }
  rcases IsU.existsIdentityDecomposition secondSubtreeShape secondBST with
    ⟨secondCoreTree, secondGlobalAux, secondCoreShape,
      secondIdentity, secondCorePresent, secondDisjoint,
      secondGlobalAuxPresent, secondClassified⟩
  let secondCore : ProtectedCore :=
    { keys := secondCoreTree.keys
      edges := [] }
  have secondInput : BInput height firstStage.firstWitness.finalWhole
      secondSubtree secondContext secondCoreTree secondCore
      secondGlobalAux :=
    { globalRB := firstStage.firstWitness.finalRB
      located := secondLocated
      localBST := secondBST
      intervalValid := secondLocated.intervalValid
      protectedKeysPresent := by
        intro key member
        exact secondCorePresent key member
      shape := secondSubtreeShape
      coreShape := secondCoreShape
      inputIdentityLayout := secondIdentity
      protectedCoversCore := List.Perm.refl _
      protectedAuxDisjoint := secondDisjoint
      inputClassified := secondClassified }
  rcases ih firstStage.firstWitness.finalWhole secondSubtree secondContext
      secondCoreTree secondCore secondGlobalAux secondSupply secondInput with
    ⟨secondWitness⟩
  exact ⟨{
    boundaryRoot := boundaryRoot
    secondSubtree := secondSubtree
    boundarySubtree_eq := boundarySubtreeEq
    secondSubtreeShape := secondSubtreeShape
    finalWhole_eq := finalWholeEq
    secondContext := secondContext
    secondContext_cursor_eq := rfl
    secondContext_interval_eq := rfl
    secondCoreTree := secondCoreTree
    secondCore := secondCore
    secondGlobalAux := secondGlobalAux
    secondSupply := secondSupply
    secondSupply_keys_eq := rfl
    secondInput := secondInput
    secondWitness := secondWitness
  }⟩

/-- The second recursive boundary is consumed by the genuine uncle-red step,
    and the immediately following genuine trace event is promoted to the
    pending boundary required by the outer call. -/
structure BSuccBoundaryLift
    (height : Nat) (whole subtree : Tree) (context : Context)
    (coreTree : Tree) (core : ProtectedCore) (globalAux : List Rat)
    (supply : RightAuxSupply context.interval whole subtree
      (2 ^ (height + 1)))
    (firstStage : BSuccFirstStage height whole subtree context
      coreTree core globalAux supply)
    (secondStage : BSuccSecondStage height whole subtree context
      coreTree core globalAux supply firstStage) where
  recursiveBoundaryRoot : Rat
  recursiveBoundaryRight : Tree
  recursiveBoundary_eq : secondStage.secondWitness.boundarySubtree =
    .node .red recursiveBoundaryRoot secondStage.secondCoreTree
      recursiveBoundaryRight
  uncleTransition : BoundaryTransition .uncleRedRight
    secondStage.secondWitness.boundaryOccurrence.boundary
    secondStage.secondWitness.boundaryOccurrence.next

  boundarySubtree : Tree
  boundarySubtree_eq : boundarySubtree =
    .node .red firstStage.auxiliaryRoot coreTree
      (.node .black secondStage.boundaryRoot firstStage.firstCoreTree
        secondStage.secondWitness.boundarySubtree)
  boundaryState : InsertState
  boundaryState_eq : boundaryState =
    ⟨secondStage.secondWitness.lastKey, boundarySubtree,
      context.cursor, .fixup⟩
  uncleNext_eq : secondStage.secondWitness.boundaryOccurrence.next =
    boundaryState

  boundaryOccurrence :
    BoundaryOccurrence secondStage.secondWitness.lastTrace
  occurrence_boundary_eq : boundaryOccurrence.boundary = boundaryState
  atBoundary : AtLocalBoundary context boundarySubtree
    secondStage.secondWitness.lastKey boundaryState
  boundaryShape : BLocalResult (height + 1) coreTree
    (globalAux ++ supply.keys) boundarySubtree
  boundaryBST : BST boundarySubtree
  boundaryFits : Fits context.interval boundarySubtree
  protectedAtBoundary : core.KeysHold boundarySubtree
  exactBoundaryKeys : boundarySubtree.keys.Perm
    (subtree.keys ++
      (firstStage.firstWitness.prefixProgram ++
        [firstStage.firstWitness.lastKey] ++
        secondStage.secondWitness.prefixProgram) ++
      [secondStage.secondWitness.lastKey])
  combinedUses : ProgramUses supply
    ((firstStage.firstWitness.prefixProgram ++
      [firstStage.firstWitness.lastKey]) ++
      (secondStage.secondWitness.prefixProgram ++
        [secondStage.secondWitness.lastKey]))

theorem bStatement_succ_boundaryLift
    {height : Nat} {whole subtree : Tree} {context : Context}
    {coreTree : Tree} {core : ProtectedCore} {globalAux : List Rat}
    {supply : RightAuxSupply context.interval whole subtree
      (2 ^ (height + 1))}
    {firstStage : BSuccFirstStage height whole subtree context
      coreTree core globalAux supply}
    (secondStage : BSuccSecondStage height whole subtree context
      coreTree core globalAux supply firstStage) :
    Nonempty (BSuccBoundaryLift height whole subtree context
      coreTree core globalAux supply firstStage secondStage) := by
  rcases secondStage.secondWitness.boundaryShape with
    ⟨recursiveBoundaryRoot, recursiveBoundaryRight,
      recursiveBoundaryEq, secondCoreShape, recursiveRightShape,
      recursiveRootMember, recursiveRightKeys⟩
  have recursiveFocusRed :
      secondStage.secondWitness.boundarySubtree.rootColor = .red := by
    rw [recursiveBoundaryEq]
    rfl
  have recursiveBoundaryStateEq :
      secondStage.secondWitness.boundaryState =
        ⟨secondStage.secondWitness.lastKey,
          secondStage.secondWitness.boundarySubtree,
          secondStage.secondContext.cursor, .fixup⟩ := by
    rcases secondStage.secondWitness.atBoundary with
      ⟨keyEq, focusEq, cursorEq, phaseEq⟩
    cases stateEq : secondStage.secondWitness.boundaryState with
    | mk insertedKey focus cursor phase =>
        simp only [stateEq] at keyEq focusEq cursorEq phaseEq
        subst insertedKey
        subst focus
        subst cursor
        subst phase
        rfl
  have occurrenceBoundaryEq :
      secondStage.secondWitness.boundaryOccurrence.boundary =
        ⟨secondStage.secondWitness.lastKey,
          secondStage.secondWitness.boundarySubtree,
          Frame.right .red secondStage.boundaryRoot
              firstStage.firstCoreTree ::
            Frame.right .black firstStage.auxiliaryRoot
              (.node .red firstStage.rootKey firstStage.left
                firstStage.right) :: context.cursor,
          .fixup⟩ := by
    have exactState :=
      secondStage.secondWitness.boundaryState_eq.trans
        recursiveBoundaryStateEq
    simpa [secondStage.secondContext_cursor_eq] using exactState
  have transition :=
    secondStage.secondWitness.boundaryOccurrence.transition
  rw [occurrenceBoundaryEq] at transition
  rcases BoundaryTransition.force_uncleRedRight transition
      recursiveFocusRed (by rfl) with ⟨ruleEq, nextEq⟩
  let boundarySubtree :=
    Tree.node .red firstStage.auxiliaryRoot coreTree
      (.node .black secondStage.boundaryRoot firstStage.firstCoreTree
        secondStage.secondWitness.boundarySubtree)
  let boundaryState : InsertState :=
    ⟨secondStage.secondWitness.lastKey, boundarySubtree,
      context.cursor, .fixup⟩
  have uncleNextEq :
      secondStage.secondWitness.boundaryOccurrence.next = boundaryState := by
    simpa [boundaryState, boundarySubtree, firstStage.coreTree_eq,
      Tree.recolor, Frame.right, Frame.plug] using nextEq
  have uncleTransition : BoundaryTransition .uncleRedRight
      secondStage.secondWitness.boundaryOccurrence.boundary
      secondStage.secondWitness.boundaryOccurrence.next := by
    simpa [occurrenceBoundaryEq, ruleEq, uncleNextEq] using
      secondStage.secondWitness.boundaryOccurrence.transition
  rcases secondStage.secondWitness.boundaryOccurrence.promoteNext
      (by simpa [uncleNextEq, boundaryState]) with
    ⟨boundaryOccurrence, promotedBoundaryEq⟩
  have occurrenceBoundaryStateEq :
      boundaryOccurrence.boundary = boundaryState :=
    promotedBoundaryEq.trans uncleNextEq
  have outerCoreShape : IsE (height + 1) coreTree := by
    rw [firstStage.coreTree_eq]
    exact IsE.succ firstStage.leftShape firstStage.rightShape
  have outerRightShape : IsU (height + 1)
      (.node .black secondStage.boundaryRoot firstStage.firstCoreTree
        secondStage.secondWitness.boundarySubtree) := by
    rw [recursiveBoundaryEq]
    exact IsU.succ firstStage.firstInput.coreShape
      secondCoreShape recursiveRightShape
  have firstProgramToSupply : KeysSubset
      (firstStage.firstWitness.prefixProgram ++
        [firstStage.firstWitness.lastKey]) supply.keys := by
    intro key member
    have firstMember :=
      firstStage.firstWitness.usesSupply.mem_iff.mp member
    exact firstStage.supplyPartition.mem_iff.mp
      (List.mem_append_left _ firstMember)
  have secondProgramToSupply : KeysSubset
      (secondStage.secondWitness.prefixProgram ++
        [secondStage.secondWitness.lastKey]) supply.keys := by
    intro key member
    have secondMember :=
      secondStage.secondWitness.usesSupply.mem_iff.mp member
    rw [secondStage.secondSupply_keys_eq] at secondMember
    exact firstStage.supplyPartition.mem_iff.mp
      (List.mem_append_right _ secondMember)
  have combinedUses : ProgramUses supply
      ((firstStage.firstWitness.prefixProgram ++
        [firstStage.firstWitness.lastKey]) ++
        (secondStage.secondWitness.prefixProgram ++
          [secondStage.secondWitness.lastKey])) := by
    exact (firstStage.firstWitness.usesSupply.append
      secondStage.secondWitness.usesSupply).trans (by
        rw [secondStage.secondSupply_keys_eq]
        exact firstStage.supplyPartition)
  have firstBoundaryClassified : KeysSubset
      firstStage.firstWitness.boundarySubtree.keys
      (globalAux ++ supply.keys) := by
    intro key member
    have source :=
      firstStage.firstWitness.exactBoundaryKeys.mem_iff.mp member
    have split : key ∈ firstStage.innerSubtree.keys ∨
        key ∈ firstStage.firstWitness.prefixProgram ++
          [firstStage.firstWitness.lastKey] := by
      simpa only [List.mem_append, or_assoc] using source
    rcases split with originalMember | programMember
    · exact List.mem_append_left _
        (firstStage.innerKeys_globalAux key originalMember)
    · exact List.mem_append_right _
        (firstProgramToSupply key programMember)
  have secondSubtreeClassified : KeysSubset secondStage.secondSubtree.keys
      (globalAux ++ supply.keys) := by
    intro key member
    apply firstBoundaryClassified key
    rw [secondStage.boundarySubtree_eq]
    simp [Tree.keys, member]
  have secondBoundaryClassified : KeysSubset
      secondStage.secondWitness.boundarySubtree.keys
      (globalAux ++ supply.keys) := by
    intro key member
    have source :=
      secondStage.secondWitness.exactBoundaryKeys.mem_iff.mp member
    have split : key ∈ secondStage.secondSubtree.keys ∨
        key ∈ secondStage.secondWitness.prefixProgram ++
          [secondStage.secondWitness.lastKey] := by
      simpa only [List.mem_append, or_assoc] using source
    rcases split with originalMember | programMember
    · exact secondSubtreeClassified key originalMember
    · exact List.mem_append_right _
        (secondProgramToSupply key programMember)
  have outerRightKeys : KeysSubset
      (Tree.node .black secondStage.boundaryRoot
        firstStage.firstCoreTree
        secondStage.secondWitness.boundarySubtree).keys
      (globalAux ++ supply.keys) := by
    intro key member
    simp only [Tree.keys, List.mem_cons, List.mem_append] at member
    rcases member with equal | inFirstCore | inSecondBoundary
    · apply firstBoundaryClassified key
      rw [secondStage.boundarySubtree_eq]
      simp [Tree.keys, equal]
    · apply firstBoundaryClassified key
      rw [secondStage.boundarySubtree_eq]
      simp [Tree.keys, inFirstCore]
    · exact secondBoundaryClassified key (by
        simpa only [Tree.keys, List.mem_cons, List.mem_append] using
          inSecondBoundary)
  have firstExact : firstStage.firstWitness.boundarySubtree.keys.Perm
      (firstStage.innerSubtree.keys ++
        (firstStage.firstWitness.prefixProgram ++
          [firstStage.firstWitness.lastKey])) := by
    simpa only [List.append_assoc] using
      firstStage.firstWitness.exactBoundaryKeys
  have firstParentExact :=
    Frame.right_plug_append_perm
      (color := .red) (parentKey := firstStage.auxiliaryRoot)
      (left := firstStage.right) firstExact
  have firstExpanded :=
    Frame.right_plug_append_perm
      (color := .black) (parentKey := firstStage.rootKey)
      (left := firstStage.left) firstParentExact
  have rotationPerm :
      (Tree.node .black firstStage.rootKey firstStage.left
        (.node .red firstStage.auxiliaryRoot firstStage.right
          firstStage.firstWitness.boundarySubtree)).keys.Perm
      (Tree.node .black firstStage.auxiliaryRoot
        (.node .red firstStage.rootKey firstStage.left firstStage.right)
        firstStage.firstWitness.boundarySubtree).keys := by
    simpa only [Tree.keys] using
      (left_permKeys .red .black firstStage.rootKey
        firstStage.auxiliaryRoot firstStage.left firstStage.right
        firstStage.firstWitness.boundarySubtree)
  have originalKeysEq := congrArg Tree.keys firstStage.subtree_eq
  have firstRotatedExact :
      (Tree.node .black firstStage.auxiliaryRoot
        (.node .red firstStage.rootKey firstStage.left firstStage.right)
        firstStage.firstWitness.boundarySubtree).keys.Perm
      (subtree.keys ++
        (firstStage.firstWitness.prefixProgram ++
          [firstStage.firstWitness.lastKey])) := by
    refine rotationPerm.symm.trans (firstExpanded.trans ?_)
    exact (List.Perm.of_eq originalKeysEq.symm).append_right _
  have secondExact :
      secondStage.secondWitness.boundarySubtree.keys.Perm
      (secondStage.secondSubtree.keys ++
        (secondStage.secondWitness.prefixProgram ++
          [secondStage.secondWitness.lastKey])) := by
    simpa only [List.append_assoc] using
      secondStage.secondWitness.exactBoundaryKeys
  have secondParentExact :=
    Frame.right_plug_append_perm
      (color := .red) (parentKey := secondStage.boundaryRoot)
      (left := firstStage.firstCoreTree) secondExact
  have secondExpanded :=
    Frame.right_plug_append_perm
      (color := .black) (parentKey := firstStage.auxiliaryRoot)
      (left := .node .red firstStage.rootKey firstStage.left
        firstStage.right) secondParentExact
  have secondBaseKeysEq :
      (Tree.node .black firstStage.auxiliaryRoot
        (.node .red firstStage.rootKey firstStage.left firstStage.right)
        (.node .red secondStage.boundaryRoot firstStage.firstCoreTree
          secondStage.secondSubtree)).keys =
      (Tree.node .black firstStage.auxiliaryRoot
        (.node .red firstStage.rootKey firstStage.left firstStage.right)
        firstStage.firstWitness.boundarySubtree).keys := by
    rw [secondStage.boundarySubtree_eq]
  have secondBaseKeysEqFrame :
      (((Frame.right .black firstStage.auxiliaryRoot
          (.node .red firstStage.rootKey firstStage.left
            firstStage.right)).plug
        ((Frame.right .red secondStage.boundaryRoot
          firstStage.firstCoreTree).plug secondStage.secondSubtree)).keys) =
      (Tree.node .black firstStage.auxiliaryRoot
        (.node .red firstStage.rootKey firstStage.left firstStage.right)
        firstStage.firstWitness.boundarySubtree).keys := by
    simpa [Frame.right, Frame.plug] using secondBaseKeysEq
  have exactBoundaryKeys : boundarySubtree.keys.Perm
      (subtree.keys ++
        (firstStage.firstWitness.prefixProgram ++
          [firstStage.firstWitness.lastKey] ++
          secondStage.secondWitness.prefixProgram) ++
        [secondStage.secondWitness.lastKey]) := by
    have combined := secondExpanded.trans
      (((List.Perm.of_eq secondBaseKeysEqFrame).append_right
        (secondStage.secondWitness.prefixProgram ++
          [secondStage.secondWitness.lastKey])).trans
        (firstRotatedExact.append_right
          (secondStage.secondWitness.prefixProgram ++
            [secondStage.secondWitness.lastKey])))
    simpa only [boundarySubtree, firstStage.coreTree_eq,
      secondStage.boundarySubtree_eq, Frame.right, Frame.plug,
      Tree.keys, List.append_assoc] using combined
  have secondStartBST : BST
      (secondStage.secondContext.cursor.plug secondStage.secondSubtree) := by
    have initial := secondStage.secondInput.globalRB.1.1
    rw [secondStage.secondInput.located.1] at initial
    simpa [Context.plug] using initial
  have wholeAtBoundaryBST :=
    secondStage.secondInput.located.2.replaceBST
      secondStartBST
      secondStage.secondWitness.boundaryBST
      secondStage.secondWitness.boundaryFits
  have grandBST : BST
      (.node .black firstStage.auxiliaryRoot
        (.node .red firstStage.rootKey firstStage.left firstStage.right)
        (.node .red secondStage.boundaryRoot firstStage.firstCoreTree
          secondStage.secondWitness.boundarySubtree)) := by
    apply Cursor.bst_focus (cursor := context.cursor)
    simpa [secondStage.secondContext_cursor_eq, Cursor.plug,
      Frame.right, Frame.plug] using wholeAtBoundaryBST
  have boundaryBST : BST boundarySubtree := by
    rcases grandBST with
      ⟨uncleBST, parentBST, uncleLtRoot, parentGtRoot⟩
    have coreBST : BST coreTree := by
      rw [firstStage.coreTree_eq]
      exact BST.recolor uncleBST .black
    have parentBlackBST : BST
        (.node .black secondStage.boundaryRoot firstStage.firstCoreTree
          secondStage.secondWitness.boundarySubtree) :=
      BST.recolor parentBST .black
    refine ⟨coreBST, parentBlackBST, ?_, ?_⟩
    · simpa [firstStage.coreTree_eq, Tree.keys] using uncleLtRoot
    · simpa [Tree.keys] using parentGtRoot
  have boundaryFits : Fits context.interval boundarySubtree := by
    intro key member
    have source := exactBoundaryKeys.mem_iff.mp member
    have split : key ∈ subtree.keys ∨
        key ∈
          ((firstStage.firstWitness.prefixProgram ++
            [firstStage.firstWitness.lastKey]) ++
            (secondStage.secondWitness.prefixProgram ++
              [secondStage.secondWitness.lastKey])) := by
      simpa only [List.mem_append, or_assoc] using source
    rcases split with originalMember | programMember
    · exact firstStage.outerLocated.fits key originalMember
    · exact supply.within key (combinedUses.mem_iff.mp programMember)
  have protectedAtBoundary : core.KeysHold boundarySubtree := by
    intro key member
    have coreMember := firstStage.protectedCoversCore.mem_iff.mp member
    simp [boundarySubtree, Tree.Contains, Tree.keys, coreMember]
  refine ⟨{
    recursiveBoundaryRoot := recursiveBoundaryRoot
    recursiveBoundaryRight := recursiveBoundaryRight
    recursiveBoundary_eq := recursiveBoundaryEq
    uncleTransition := uncleTransition
    boundarySubtree := boundarySubtree
    boundarySubtree_eq := rfl
    boundaryState := boundaryState
    boundaryState_eq := rfl
    uncleNext_eq := uncleNextEq
    boundaryOccurrence := boundaryOccurrence
    occurrence_boundary_eq := occurrenceBoundaryStateEq
    atBoundary := by
      exact ⟨rfl, rfl, rfl, rfl⟩
    boundaryShape := by
      exact ⟨firstStage.auxiliaryRoot,
        .node .black secondStage.boundaryRoot firstStage.firstCoreTree
          secondStage.secondWitness.boundarySubtree,
        rfl, outerCoreShape, outerRightShape,
        List.mem_append_left _ firstStage.auxiliaryRoot_mem_globalAux,
        outerRightKeys⟩
    boundaryBST := boundaryBST
    boundaryFits := boundaryFits
    protectedAtBoundary := protectedAtBoundary
    exactBoundaryKeys := exactBoundaryKeys
    combinedUses := combinedUses
  }⟩

/-- The complete successor branch of `BStatement`. -/
theorem bStatement_succ
    (height : Nat)
    (ih :
      ∀ (recursiveWhole recursiveSubtree : Tree)
        (recursiveContext : Context) (recursiveCoreTree : Tree)
        (recursiveCore : ProtectedCore) (recursiveGlobalAux : List Rat)
        (recursiveSupply : RightAuxSupply recursiveContext.interval
          recursiveWhole recursiveSubtree (2 ^ height)),
        BInput height recursiveWhole recursiveSubtree recursiveContext
          recursiveCoreTree recursiveCore recursiveGlobalAux →
        Nonempty (BWitness height recursiveWhole recursiveSubtree
          recursiveContext recursiveCoreTree recursiveCore
          recursiveGlobalAux recursiveSupply))
    (whole subtree : Tree) (context : Context)
    (coreTree : Tree) (core : ProtectedCore) (globalAux : List Rat)
    (supply : RightAuxSupply context.interval whole subtree
      (2 ^ (height + 1)))
    (input : BInput (height + 1) whole subtree context
      coreTree core globalAux) :
    Nonempty (BWitness (height + 1) whole subtree context
      coreTree core globalAux supply) := by
  rcases bStatement_succ_firstStage height ih whole subtree context
      coreTree core globalAux supply input with ⟨firstStage⟩
  rcases bStatement_succ_secondStage height ih firstStage with
    ⟨secondStage⟩
  rcases bStatement_succ_boundaryLift secondStage with ⟨boundaryLift⟩
  have firstLastRun : RBInsertRun [firstStage.firstWitness.lastKey]
      firstStage.firstWitness.beforeLast
      firstStage.firstWitness.finalWhole :=
    RBInsertRun.cons firstStage.firstWitness.beforeLastRB
      ⟨firstStage.firstWitness.lastTrace⟩
      firstStage.firstWitness.finalRB
      (RBInsertRun.nil firstStage.firstWitness.finalRB)
  have firstCompleteRun : RBInsertRun
      (firstStage.firstWitness.prefixProgram ++
        [firstStage.firstWitness.lastKey])
      whole firstStage.firstWitness.finalWhole :=
    firstStage.firstWitness.prefixRun.append firstLastRun
  have combinedPrefixRun : RBInsertRun
      ((firstStage.firstWitness.prefixProgram ++
        [firstStage.firstWitness.lastKey]) ++
        secondStage.secondWitness.prefixProgram)
      whole secondStage.secondWitness.beforeLast :=
    firstCompleteRun.append secondStage.secondWitness.prefixRun
  refine ⟨{
    prefixProgram :=
      (firstStage.firstWitness.prefixProgram ++
        [firstStage.firstWitness.lastKey]) ++
      secondStage.secondWitness.prefixProgram
    lastKey := secondStage.secondWitness.lastKey
    beforeLast := secondStage.secondWitness.beforeLast
    finalWhole := secondStage.secondWitness.finalWhole
    prefixRun := combinedPrefixRun
    beforeLastRB := secondStage.secondWitness.beforeLastRB
    lastTrace := secondStage.secondWitness.lastTrace
    finalRB := secondStage.secondWitness.finalRB
    usesSupply := by
      simpa only [List.append_assoc] using boundaryLift.combinedUses
    operationCount := by
      have firstCount := firstStage.firstWitness.operationCount
      have secondCount := secondStage.secondWitness.operationCount
      simp only [List.length_append, List.length_singleton]
      rw [Nat.pow_succ]
      omega
    boundarySubtree := boundaryLift.boundarySubtree
    boundaryState := boundaryLift.boundaryState
    nextState := boundaryLift.boundaryOccurrence.next
    boundaryOccurrence := boundaryLift.boundaryOccurrence
    boundaryState_eq := boundaryLift.occurrence_boundary_eq
    nextState_eq := rfl
    atBoundary := boundaryLift.atBoundary
    boundaryShape := boundaryLift.boundaryShape
    boundaryBST := boundaryLift.boundaryBST
    boundaryFits := boundaryLift.boundaryFits
    protectedAtBoundary := boundaryLift.protectedAtBoundary
    exactBoundaryKeys := boundaryLift.exactBoundaryKeys
  }⟩

theorem bStatement_correct : BStatement := by
  intro height
  induction height with
  | zero =>
      intro whole subtree context coreTree core globalAux supply input
      exact bStatement_zero whole subtree context coreTree core globalAux
        supply input
  | succ height induction =>
      intro whole subtree context coreTree core globalAux supply input
      exact bStatement_succ height induction whole subtree context
        coreTree core globalAux supply input

/-- The successor branch of `AStatement`: recursively build `U_height` in
    the right child, run `B_height` there, and consume its pending boundary
    with the genuine black-parent CLRS step. -/
theorem aStatement_succ
    (height : Nat)
    (ih :
      ∀ (recursiveWhole recursiveSubtree : Tree)
        (recursiveContext : Context) (recursiveCore : ProtectedCore)
        (recursiveSupply : RightAuxSupply recursiveContext.interval
          recursiveWhole recursiveSubtree (2 ^ height - 1)),
        AInput height recursiveWhole recursiveSubtree recursiveContext
          recursiveCore →
        Nonempty (AWitness height recursiveWhole recursiveSubtree
          recursiveContext recursiveCore recursiveSupply))
    (whole subtree : Tree) (context : Context) (core : ProtectedCore)
    (supply : RightAuxSupply context.interval whole subtree
      (2 ^ (height + 1) - 1))
    (input : AInput (height + 1) whole subtree context core) :
    Nonempty (AWitness (height + 1) whole subtree context core supply) := by
  cases input.shape with
  | @succ _ rootKey left right leftShape rightShape =>
      let innerContext : Context :=
        { cursor := Frame.right .black rootKey left :: context.cursor
          interval := context.interval.rightOf rootKey }
      have innerLocalized :=
        Cursor.FitsAt.rightChild input.located.2 input.localBST
      have innerLocated : innerContext.Locates whole right := by
        constructor
        · simpa [innerContext, Context.plug, Cursor.plug,
            Frame.right, Frame.plug] using input.located.1
        · simpa [innerContext] using innerLocalized
      have rightBST : BST right := input.localBST.2.1
      let firstPart := supply.aFirstPart
      let secondPart := supply.aSecondPart
      have rootMember : rootKey ∈
          (Tree.node .black rootKey left right).keys := by
        simp [Tree.keys]
      have firstWithin : KeysFit innerContext.interval firstPart.keys := by
        intro key member
        have outerFits := firstPart.within key member
        have rootLt := firstPart.rightOfSubtree rootKey rootMember key member
        exact ⟨rootLt, outerFits.2⟩
      have secondWithin : KeysFit innerContext.interval secondPart.keys := by
        intro key member
        have outerFits := secondPart.within key member
        have rootLt := secondPart.rightOfSubtree rootKey rootMember key member
        exact ⟨rootLt, outerFits.2⟩
      have firstRight :
          ∀ oldKey ∈ right.keys, ∀ newKey ∈ firstPart.keys,
            oldKey < newKey := by
        intro oldKey oldMember newKey newMember
        exact firstPart.rightOfSubtree oldKey
          (by simp [Tree.keys, oldMember]) newKey newMember
      have secondRight :
          ∀ oldKey ∈ right.keys, ∀ newKey ∈ secondPart.keys,
            oldKey < newKey := by
        intro oldKey oldMember newKey newMember
        exact secondPart.rightOfSubtree oldKey
          (by simp [Tree.keys, oldMember]) newKey newMember
      let firstSupply := firstPart.restrict firstWithin firstRight
      let secondSupplyBefore :=
        secondPart.restrict secondWithin secondRight
      have supplyPartition :
          (firstSupply.keys ++ secondSupplyBefore.keys).Perm supply.keys := by
        simpa [firstSupply, secondSupplyBefore, RightAuxSupply.restrict,
          firstPart, secondPart] using supply.aParts_perm
      have supplyOrdered :
          ∀ lowerKey ∈ firstSupply.keys,
            ∀ upperKey ∈ secondSupplyBefore.keys,
              lowerKey < upperKey := by
        simpa [firstSupply, secondSupplyBefore, RightAuxSupply.restrict,
          firstPart, secondPart] using
          supply.aFirstPart_lt_aSecondPart
      let recursiveCore : ProtectedCore :=
        { keys := right.keys
          edges := [] }
      have recursiveInput : AInput height whole right innerContext
          recursiveCore :=
        { globalRB := input.globalRB
          located := innerLocated
          localBST := rightBST
          intervalValid := innerLocated.intervalValid
          protectedKeysPresent := by
            intro key member
            exact member
          shape := rightShape
          protectedCoversInput := List.Perm.refl _ }
      rcases ih whole right innerContext recursiveCore firstSupply
          recursiveInput with ⟨firstWitness⟩
      have secondFreshFinal :
          ∀ key ∈ secondSupplyBefore.keys,
            key ∉ firstWitness.finalWhole.keys := by
        intro key upperMember finalMember
        rcases (firstWitness.run.mem_final_iff key).mp finalMember with
          programMember | wholeMember
        · have lowerMember :=
            firstWitness.usesSupply.mem_iff.mp programMember
          have impossible := supplyOrdered key lowerMember key upperMember
          grind
        · exact secondSupplyBefore.fresh key upperMember wholeMember
      have secondRightFinal :
          ∀ oldKey ∈ firstWitness.finalSubtree.keys,
            ∀ newKey ∈ secondSupplyBefore.keys, oldKey < newKey := by
        intro oldKey oldMember newKey newMember
        have source := firstWitness.exactLocalKeys.mem_iff.mp oldMember
        rcases List.mem_append.mp source with originalMember | programMember
        · exact secondSupplyBefore.rightOfSubtree oldKey originalMember
            newKey newMember
        · exact supplyOrdered oldKey
            (firstWitness.usesSupply.mem_iff.mp programMember)
            newKey newMember
      let secondSupply : RightAuxSupply innerContext.interval
          firstWitness.finalWhole firstWitness.finalSubtree (2 ^ height) :=
        { keys := secondSupplyBefore.keys
          length_eq := secondSupplyBefore.length_eq
          nodup := secondSupplyBefore.nodup
          fresh := secondFreshFinal
          within := secondSupplyBefore.within
          rightOfSubtree := secondRightFinal }
      have protectedAuxDisjoint :
          KeysDisjoint right.keys firstSupply.keys := by
        intro key coreMember auxMember
        exact firstSupply.fresh key auxMember
          (innerLocated.key_mem_whole coreMember)
      have inputClassified : KeysSubset firstWitness.finalSubtree.keys
          (right.keys ++ firstSupply.keys) := by
        intro key member
        have source := firstWitness.exactLocalKeys.mem_iff.mp member
        rcases List.mem_append.mp source with originalMember | programMember
        · exact List.mem_append_left _ originalMember
        · exact List.mem_append_right _
            (firstWitness.usesSupply.mem_iff.mp programMember)
      have secondInput : BInput height firstWitness.finalWhole
          firstWitness.finalSubtree innerContext right recursiveCore
          firstSupply.keys :=
        { globalRB := firstWitness.finalRB
          located := firstWitness.finalLocated
          localBST := firstWitness.finalBST
          intervalValid := firstWitness.finalLocated.intervalValid
          protectedKeysPresent := firstWitness.protectedKeysPreserved.2
          shape := firstWitness.finalShape
          coreShape := rightShape
          inputIdentityLayout := firstWitness.finalIdentityLayout
          protectedCoversCore := List.Perm.refl _
          protectedAuxDisjoint := protectedAuxDisjoint
          inputClassified := inputClassified }
      rcases bStatement_correct height firstWitness.finalWhole
          firstWitness.finalSubtree innerContext right recursiveCore
          firstSupply.keys secondSupply secondInput with ⟨secondWitness⟩
      rcases secondWitness.boundaryShape with
        ⟨auxiliaryRoot, auxiliaryRight, boundarySubtreeEq,
          boundaryCoreShape, auxiliaryRightShape,
          auxiliaryRootMember, auxiliaryRightKeys⟩
      have boundaryStateEq : secondWitness.boundaryState =
          ⟨secondWitness.lastKey, secondWitness.boundarySubtree,
            innerContext.cursor, .fixup⟩ := by
        rcases secondWitness.atBoundary with
          ⟨keyEq, focusEq, cursorEq, phaseEq⟩
        cases stateEq : secondWitness.boundaryState with
        | mk insertedKey focus cursor phase =>
            simp only [stateEq] at keyEq focusEq cursorEq phaseEq
            subst insertedKey
            subst focus
            subst cursor
            subst phase
            rfl
      have occurrenceBoundaryEq :
          secondWitness.boundaryOccurrence.boundary =
            ⟨secondWitness.lastKey, secondWitness.boundarySubtree,
              Frame.right .black rootKey left :: context.cursor,
              .fixup⟩ := by
        simpa [innerContext] using
          secondWitness.boundaryState_eq.trans boundaryStateEq
      have transition := secondWitness.boundaryOccurrence.transition
      rw [occurrenceBoundaryEq] at transition
      rcases BoundaryTransition.force_blackParent transition with
        ⟨ruleEq, blackNextEq⟩
      let finalSubtree :=
        Tree.node .black rootKey left secondWitness.boundarySubtree
      let rebuilt := context.plug finalSubtree
      have occurrenceNextEq : secondWitness.boundaryOccurrence.next =
          ⟨secondWitness.lastKey, rebuilt, [], .rootFinalize⟩ := by
        simpa [rebuilt, finalSubtree, Context.plug, Frame.right,
          Frame.plug] using blackNextEq
      have blackParentTransition : BoundaryTransition .blackParent
          secondWitness.boundaryOccurrence.boundary
          secondWitness.boundaryOccurrence.next := by
        simpa [occurrenceBoundaryEq, ruleEq, occurrenceNextEq] using
          secondWitness.boundaryOccurrence.transition
      have outerRootBlack : Cursor.RootBlack context.cursor := by
        have wholeRootBlack : whole.rootColor = .black := input.globalRB.2
        rw [input.located.1] at wholeRootBlack
        exact Cursor.rootBlack_of_plug (by
          simpa [Context.plug] using wholeRootBlack)
      have rebuiltRootBlack : rebuilt.rootColor = .black := by
        apply outerRootBlack.plug
        intro cursorEmpty
        rfl
      have rebuiltRecolor : rebuilt.recolor .black = rebuilt :=
        Tree.recolor_black_eq_of_rootColor rebuiltRootBlack
      have finalizeStep : InsertStep
          ⟨secondWitness.lastKey, rebuilt, [], .rootFinalize⟩
          (InsertState.finished rebuilt secondWitness.lastKey) := by
        simpa [InsertState.finished, rebuiltRecolor] using
          (InsertStep.finalizeRoot
            (key := secondWitness.lastKey) (tree := rebuilt))
      have canonicalChain : InsertChain
          [⟨secondWitness.lastKey, rebuilt, [], .rootFinalize⟩,
            InsertState.finished rebuilt secondWitness.lastKey] :=
        InsertChain.cons finalizeStep (InsertChain.singleton _)
      let actualCompletion :=
        secondWitness.boundaryOccurrence.nextCompletion
      have actualChain := actualCompletion.chain
      change InsertChain
        (secondWitness.boundaryOccurrence.next ::
          secondWitness.boundaryOccurrence.afterStates) at actualChain
      rw [occurrenceNextEq] at actualChain
      have actualEnds := actualCompletion.ends
      change
        (secondWitness.boundaryOccurrence.next ::
          secondWitness.boundaryOccurrence.afterStates).getLast? =
          some (InsertState.finished secondWitness.finalWhole
            secondWitness.boundaryOccurrence.next.insertedKey) at actualEnds
      rw [occurrenceNextEq] at actualEnds
      have finalWholeEq : secondWitness.finalWhole = rebuilt :=
        InsertChain.finished_unique actualChain canonicalChain
          rfl rfl actualEnds rfl
      have rootFits : context.interval.Contains rootKey :=
        input.located.fits rootKey (by simp [Tree.keys])
      have leftFits : Fits (context.interval.leftOf rootKey) left := by
        intro key member
        have outerFits := input.located.fits key
          (by simp [Tree.keys, member])
        exact ⟨outerFits.1, input.localBST.2.2.1 key member⟩
      have boundaryFits : Fits (context.interval.rightOf rootKey)
          secondWitness.boundarySubtree := by
        simpa [innerContext] using secondWitness.boundaryFits
      have finalFits : Fits context.interval finalSubtree := by
        exact Fits.node rootFits leftFits boundaryFits
      have finalLocated : context.Locates secondWitness.finalWhole
          finalSubtree := by
        exact ⟨finalWholeEq, input.located.2.replace finalFits⟩
      have finalBST : BST finalSubtree :=
        finalLocated.localBST secondWitness.finalRB.1.1
      have auxiliaryMembers : auxiliaryRoot ∈
          firstSupply.keys ++ secondSupplyBefore.keys := by
        simpa [secondSupply] using auxiliaryRootMember
      have auxiliaryRootInSupply : auxiliaryRoot ∈ supply.keys :=
        supplyPartition.mem_iff.mp auxiliaryMembers
      have auxiliaryRightInSupply :
          KeysSubset auxiliaryRight.keys supply.keys := by
        intro key member
        apply supplyPartition.mem_iff.mp
        have classified := auxiliaryRightKeys key member
        simpa [secondSupply] using classified
      have finalShape : IsU (height + 1) finalSubtree := by
        unfold finalSubtree
        rw [boundarySubtreeEq]
        exact IsU.succ leftShape boundaryCoreShape auxiliaryRightShape
      have finalIdentity : AIdentityLayout (height + 1)
          (.node .black rootKey left right) supply.keys finalSubtree := by
        exact ⟨rootKey, left, right, auxiliaryRoot, auxiliaryRight,
          rfl, by simp [finalSubtree, boundarySubtreeEq],
          leftShape, rightShape, auxiliaryRightShape,
          auxiliaryRootInSupply, auxiliaryRightInSupply⟩
      let secondProgram : List Rat :=
        secondWitness.prefixProgram ++ [secondWitness.lastKey]
      have combinedUses : ProgramUses supply
          (firstWitness.program ++ secondProgram) := by
        have combined := (firstWitness.usesSupply.append
          secondWitness.usesSupply).trans (by
            simpa [secondSupply] using supplyPartition)
        simpa [ProgramUses, secondProgram] using combined
      have secondExact : secondWitness.boundarySubtree.keys.Perm
          (firstWitness.finalSubtree.keys ++ secondProgram) := by
        simpa [secondProgram, List.append_assoc] using
          secondWitness.exactBoundaryKeys
      have expandedSecond :=
        Frame.right_plug_append_perm
          (color := .black) (parentKey := rootKey) (left := left)
          secondExact
      have expandedFirst :=
        Frame.right_plug_append_perm
          (color := .black) (parentKey := rootKey) (left := left)
          firstWitness.exactLocalKeys
      have exactLocalKeys : finalSubtree.keys.Perm
          ((Tree.node .black rootKey left right).keys ++
            (firstWitness.program ++ secondProgram)) := by
        have combined := expandedSecond.trans
          (expandedFirst.append_right secondProgram)
        simpa [finalSubtree, secondProgram, Frame.right, Frame.plug,
          List.append_assoc] using combined
      have protectedFinal : core.KeysHold finalSubtree := by
        intro key member
        have originalMember := input.protectedCoversInput.mem_iff.mp member
        exact exactLocalKeys.mem_iff.mpr
          (List.mem_append_left _ originalMember)
      have lastRun : RBInsertRun [secondWitness.lastKey]
          secondWitness.beforeLast secondWitness.finalWhole :=
        RBInsertRun.cons secondWitness.beforeLastRB
          ⟨secondWitness.lastTrace⟩ secondWitness.finalRB
          (RBInsertRun.nil secondWitness.finalRB)
      have secondRun : RBInsertRun secondProgram
          firstWitness.finalWhole secondWitness.finalWhole := by
        simpa [secondProgram] using
          secondWitness.prefixRun.append lastRun
      have combinedRun : RBInsertRun
          (firstWitness.program ++ secondProgram)
          whole secondWitness.finalWhole :=
        firstWitness.run.append secondRun
      refine ⟨{
        finalWhole := secondWitness.finalWhole
        finalSubtree := finalSubtree
        program := firstWitness.program ++ secondProgram
        run := combinedRun
        usesSupply := combinedUses
        operationCount := by
          have firstCount := firstWitness.operationCount
          have secondCount := secondWitness.operationCount
          have secondProgramCount : secondProgram.length = 2 ^ height := by
            simpa [secondProgram] using secondCount
          simp only [List.length_append]
          rw [firstCount, secondProgramCount, Nat.pow_succ]
          have powerPos : 0 < 2 ^ height := Nat.pow_pos (by decide)
          omega
        finalRB := secondWitness.finalRB
        finalLocated := finalLocated
        finalBST := finalBST
        finalShape := finalShape
        finalIdentityLayout := finalIdentity
        protectedKeysPreserved :=
          ⟨input.protectedKeysPresent, protectedFinal⟩
        originalRootKey := rfl
        originalRootBlack := Or.inr rfl
        exactLocalKeys := exactLocalKeys
      }⟩

theorem aStatement_correct : AStatement := by
  intro height
  induction height with
  | zero =>
      intro whole subtree context core supply input
      exact aStatement_zero whole subtree context core supply input
  | succ height induction =>
      intro whole subtree context core supply input
      exact aStatement_succ height induction whole subtree context core
        supply input

end RedBlackRat.Construction
