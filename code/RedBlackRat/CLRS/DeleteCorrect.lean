import RedBlackRat.CLRS.Delete
import RedBlackRat.CLRS.InsertCorrect

namespace RedBlackRat.CLRS

theorem Cursor.plug_append (inner outer : Cursor) (focus : Tree) :
    Cursor.plug (inner ++ outer) focus =
      Cursor.plug outer (Cursor.plug inner focus) := by
  induction inner generalizing focus with
  | nil => rfl
  | cons frame rest induction =>
      simpa [Cursor.plug] using induction (frame.plug focus)

structure DeleteCompletion (state : DeleteState) where
  after : Tree
  tail : List DeleteState
  chain : DeleteChain (state :: tail)
  ends :
    (state :: tail).getLast? =
      some (DeleteState.finished after state.deletedKey)

def DeleteCompletion.finished (tree : Tree) (key : Rat) :
    DeleteCompletion (DeleteState.finished tree key) :=
  ⟨tree, [], .singleton _, rfl⟩

def DeleteCompletion.prepend {before after : DeleteState}
    (completion : DeleteCompletion after)
    (step : DeleteStep before after) :
    DeleteCompletion before := by
  refine ⟨completion.after, after :: completion.tail,
    .cons step completion.chain, ?_⟩
  simpa [step.deletedKey_eq] using completion.ends

/-- Turn a completion starting at a genuine deletion start state into the
    public complete-trace relation. -/
def DeleteCompletion.toTrace {tree : Tree} {key : Rat}
    (completion : DeleteCompletion (DeleteState.start tree key)) :
    DeleteTrace tree key completion.after :=
  { states := DeleteState.start tree key :: completion.tail
    chain := completion.chain
    begins := rfl
    ends := completion.ends }

theorem DeleteStep.deterministic
    {before after₁ after₂ : DeleteState}
    (first : DeleteStep before after₁)
    (second : DeleteStep before after₂) :
    after₁ = after₂ := by
  cases first <;> cases second <;>
    simp_all [Tree.rootColor, Tree.left, Tree.right] <;> grind

theorem DeleteStep.before_ne_done
    {before after : DeleteState} (step : DeleteStep before after) :
    before.phase ≠ .done := by
  intro done
  cases step <;> cases done

/-- A genuine deletion step cannot return to ordinary BST search after
    leaving it. -/
theorem DeleteStep.before_search_of_after_search
    {before after : DeleteState} (step : DeleteStep before after)
    (afterSearch : after.phase = .search) :
    before.phase = .search := by
  cases step <;> cases afterSearch <;> rfl

theorem DeleteChain.tail
    {first second : DeleteState} {rest : List DeleteState}
    (chain : DeleteChain (first :: second :: rest)) :
    DeleteChain (second :: rest) := by
  cases chain with
  | cons _ tailChain => exact tailChain

theorem DeleteChain.dropPrefix
    {leadingStates : List DeleteState} {first : DeleteState}
    {rest : List DeleteState}
    (chain : DeleteChain (leadingStates ++ first :: rest)) :
    DeleteChain (first :: rest) := by
  induction leadingStates with
  | nil => exact chain
  | cons leadingHead leadingTail induction =>
      cases leadingTail with
      | nil => exact chain.tail
      | cons nextLeading remaining => exact induction chain.tail

/-- Every state preceding a search state in one genuine chain is itself a
    search state. This identifies the search prefix of a localized deletion
    without assuming a synthetic trace. -/
theorem DeleteChain.searchPrefix
    {leading : List DeleteState} {searchState : DeleteState}
    {rest : List DeleteState}
    (chain : DeleteChain (leading ++ searchState :: rest))
    (search : searchState.phase = .search) :
    ∀ state ∈ leading, state.phase = .search := by
  induction leading with
  | nil =>
      intro state member
      cases member
  | cons first leading induction =>
      cases leading with
      | nil =>
          have step : DeleteStep first searchState := by
            cases chain with
            | cons step _ => exact step
          intro state member
          have equal : state = first := by simpa using member
          subst state
          exact step.before_search_of_after_search search
      | cons next remaining =>
          have tailChain :
              DeleteChain ((next :: remaining) ++ searchState :: rest) :=
            chain.tail
          have tailSearch := induction tailChain
          have step : DeleteStep first next := by
            cases chain with
            | cons step _ => exact step
          intro state member
          rcases List.mem_cons.mp member with equal | later
          · subst state
            exact step.before_search_of_after_search
              (tailSearch next (by simp))
          · exact tailSearch state later

/-- Once a real deletion reaches root finalization, no later state can be
    another fixup state. -/
theorem DeleteChain.no_fixup_after_rootFinalize
    {states : List DeleteState} (chain : DeleteChain states)
    {first : DeleteState}
    (begins : states.head? = some first)
    (finalizing : first.phase = .rootFinalize) :
    ∀ state ∈ states, state.phase ≠ .fixup := by
  cases chain with
  | singleton only =>
      simp only [List.head?_cons, Option.some.injEq] at begins
      subst first
      intro state member
      have equal : state = only := by simpa using member
      subst state
      intro phase
      cases finalizing.symm.trans phase
  | @cons source next rest step tail =>
      simp only [List.head?_cons, Option.some.injEq] at begins
      subst first
      cases step <;> cases finalizing
      ·
          intro state member
          rcases List.mem_cons.mp member with equal | later
          · subst state
            intro phase
            cases phase
          · cases tail with
            | singleton _ =>
                simp only [List.mem_singleton] at later
                subst state
                intro phase
                cases phase
            | cons step _ =>
                exact False.elim (step.before_ne_done rfl)

/-- A genuine fixup occurrence in a complete trace lies after every state
    of its search prefix.  This is the list alignment needed to compare an
    erase/fixup decomposition with a boundary-occurrence decomposition. -/
theorem searchPrefix_before_fixup_occurrence
    {searchPrefix fixupSuffix beforeStates afterStates : List DeleteState}
    {boundary next : DeleteState}
    (statesEq : searchPrefix ++ fixupSuffix =
      beforeStates ++ boundary :: next :: afterStates)
    (searchOnly : ∀ state ∈ searchPrefix, state.phase = .search)
    (boundaryFixup : boundary.phase = .fixup) :
    ∃ priorFixup,
      beforeStates = searchPrefix ++ priorFixup ∧
      fixupSuffix = priorFixup ++ boundary :: next :: afterStates := by
  induction searchPrefix generalizing beforeStates with
  | nil =>
      exact ⟨beforeStates, by simp, by simpa using statesEq⟩
  | cons first rest induction =>
      simp only [List.cons_append] at statesEq
      cases beforeStates with
      | nil =>
          have headEq : first = boundary :=
            (List.cons.inj statesEq).1
          have firstSearch : first.phase = .search :=
            searchOnly first (by simp)
          rw [headEq] at firstSearch
          cases firstSearch.symm.trans boundaryFixup
      | cons before restBefore =>
          have headEq : first = before :=
            (List.cons.inj statesEq).1
          have tailEq : rest ++ fixupSuffix =
              restBefore ++ boundary :: next :: afterStates := by
            simpa [headEq] using (List.cons.inj statesEq).2
          have restSearch : ∀ state ∈ rest,
              state.phase = .search := by
            intro state member
            exact searchOnly state (by simp [member])
          rcases induction tailEq restSearch with
            ⟨priorFixup, beforeEq, suffixEq⟩
          refine ⟨priorFixup, ?_, suffixEq⟩
          simp [headEq, beforeEq]

theorem DeleteChain.deletedKey_eq_of_mem
    {states : List DeleteState} (chain : DeleteChain states)
    {first state : DeleteState}
    (begins : states.head? = some first)
    (member : state ∈ states) :
    state.deletedKey = first.deletedKey := by
  induction chain generalizing first state with
  | singleton only => simp_all
  | @cons firstState second rest step tailChain induction =>
      simp only [List.head?_cons, Option.some.injEq] at begins
      subst first
      simp only [List.mem_cons] at member
      rcases member with equal | tailMember
      · subst state
        rfl
      · exact (induction rfl (by
          simpa only [List.mem_cons] using tailMember)).trans
          step.deletedKey_eq.symm

theorem DeleteChain.finished_unique
    {states₁ states₂ : List DeleteState} {start : DeleteState}
    {after₁ after₂ : Tree}
    (chain₁ : DeleteChain states₁) (chain₂ : DeleteChain states₂)
    (begins₁ : states₁.head? = some start)
    (begins₂ : states₂.head? = some start)
    (ends₁ : states₁.getLast? =
      some (DeleteState.finished after₁ start.deletedKey))
    (ends₂ : states₂.getLast? =
      some (DeleteState.finished after₂ start.deletedKey)) :
    after₁ = after₂ := by
  induction chain₁ generalizing states₂ start after₁ after₂ with
  | singleton state =>
      simp only [List.head?_cons, Option.some.injEq] at begins₁
      subst start
      cases chain₂ with
      | singleton state₂ =>
          simp only [List.head?_cons, Option.some.injEq] at begins₂
          subst state₂
          simp only [List.getLast?_singleton,
            Option.some.injEq] at ends₁ ends₂
          exact congrArg DeleteState.focus (ends₁.symm.trans ends₂)
      | cons step chain =>
          simp only [List.head?_cons, Option.some.injEq] at begins₂
          cases begins₂
          simp only [List.getLast?_singleton,
            Option.some.injEq] at ends₁
          exact False.elim
            (step.before_ne_done (congrArg DeleteState.phase ends₁))
  | @cons first second rest step₁ chain₁ induction =>
      simp only [List.head?_cons, Option.some.injEq] at begins₁
      subst start
      cases chain₂ with
      | singleton state₂ =>
          simp only [List.head?_cons, Option.some.injEq] at begins₂
          subst state₂
          simp only [List.getLast?_singleton,
            Option.some.injEq] at ends₂
          exact False.elim
            (step₁.before_ne_done (congrArg DeleteState.phase ends₂))
      | @cons first₂ second₂ rest₂ step₂ chain₂ =>
          simp only [List.head?_cons, Option.some.injEq] at begins₂
          cases begins₂
          have nextEqual := step₁.deterministic step₂
          cases nextEqual
          have tailEnds₁ :
              (second :: rest).getLast? =
                some (DeleteState.finished after₁ second.deletedKey) := by
            rw [← step₁.deletedKey_eq]
            simpa only [List.getLast?_cons_cons] using ends₁
          have tailEnds₂ :
              (second :: rest₂).getLast? =
                some (DeleteState.finished after₂ second.deletedKey) := by
            rw [← step₂.deletedKey_eq]
            simpa only [List.getLast?_cons_cons] using ends₂
          exact induction chain₂ rfl rfl tailEnds₁ tailEnds₂

/-- Complete deterministic CLRS deletions have identical state lists, not
    merely equal final trees.  This permits transferring locality from a
    canonical trace to an existing witness of the same deletion. -/
theorem DeleteChain.finished_states_unique
    {states₁ states₂ : List DeleteState} {start : DeleteState}
    {after₁ after₂ : Tree}
    (chain₁ : DeleteChain states₁) (chain₂ : DeleteChain states₂)
    (begins₁ : states₁.head? = some start)
    (begins₂ : states₂.head? = some start)
    (ends₁ : states₁.getLast? =
      some (DeleteState.finished after₁ start.deletedKey))
    (ends₂ : states₂.getLast? =
      some (DeleteState.finished after₂ start.deletedKey)) :
    states₁ = states₂ := by
  induction chain₁ generalizing states₂ start after₁ after₂ with
  | singleton state =>
      simp only [List.head?_cons, Option.some.injEq] at begins₁
      subst start
      cases chain₂ with
      | singleton state₂ =>
          simp only [List.head?_cons, Option.some.injEq] at begins₂
          subst state₂
          rfl
      | cons step chain =>
          simp only [List.head?_cons, Option.some.injEq] at begins₂
          cases begins₂
          simp only [List.getLast?_singleton,
            Option.some.injEq] at ends₁
          exact False.elim
            (step.before_ne_done (congrArg DeleteState.phase ends₁))
  | @cons first second rest step₁ chain₁ induction =>
      simp only [List.head?_cons, Option.some.injEq] at begins₁
      subst start
      cases chain₂ with
      | singleton state₂ =>
          simp only [List.head?_cons, Option.some.injEq] at begins₂
          subst state₂
          simp only [List.getLast?_singleton,
            Option.some.injEq] at ends₂
          exact False.elim
            (step₁.before_ne_done (congrArg DeleteState.phase ends₂))
      | @cons first₂ second₂ rest₂ step₂ chain₂ =>
          simp only [List.head?_cons, Option.some.injEq] at begins₂
          cases begins₂
          have nextEqual := step₁.deterministic step₂
          cases nextEqual
          have tailEnds₁ :
              (second :: rest).getLast? =
                some (DeleteState.finished after₁ second.deletedKey) := by
            rw [← step₁.deletedKey_eq]
            simpa only [List.getLast?_cons_cons] using ends₁
          have tailEnds₂ :
              (second :: rest₂).getLast? =
                some (DeleteState.finished after₂ second.deletedKey) := by
            rw [← step₂.deletedKey_eq]
            simpa only [List.getLast?_cons_cons] using ends₂
          exact congrArg (List.cons first)
            (induction chain₂ rfl rfl tailEnds₁ tailEnds₂)

theorem DeleteTrace.states_unique
    {before : Tree} {key : Rat} {after₁ after₂ : Tree}
    (first : DeleteTrace before key after₁)
    (second : DeleteTrace before key after₂) :
    first.states = second.states := by
  exact DeleteChain.finished_states_unique first.chain second.chain
    first.begins second.begins first.ends second.ends

theorem DeleteTrace.deterministic
    {before : Tree} {key : Rat} {after₁ after₂ : Tree}
    (first : DeleteTrace before key after₁)
    (second : DeleteTrace before key after₂) :
    after₁ = after₂ := by
  exact DeleteChain.finished_unique first.chain second.chain
    first.begins second.begins first.ends second.ends

theorem Delete.deterministic
    {before : Tree} {key : Rat} {after₁ after₂ : Tree}
    (first : Delete before key after₁)
    (second : Delete before key after₂) :
    after₁ = after₂ := by
  rcases first with ⟨firstTrace⟩
  rcases second with ⟨secondTrace⟩
  exact firstTrace.deterministic secondTrace

/-- Complete genuine trace for deletion from the empty tree. -/
def deleteNilTrace (key : Rat) : DeleteTrace .nil key .nil := by
  let start := DeleteState.start .nil key
  let finalize : DeleteState := ⟨key, .nil, [], .rootFinalize⟩
  let done := DeleteState.finished .nil key
  refine
    { states := [start, finalize, done]
      chain := ?_
      begins := rfl
      ends := rfl }
  exact DeleteChain.cons (by
      simpa [start, finalize, DeleteState.start, Cursor.plug] using
        (DeleteStep.notFound (key := key) (outer := [])))
    (DeleteChain.cons (by
        simpa [finalize, done, DeleteState.finished, Tree.recolor] using
          (DeleteStep.finalizeRoot (key := key) (tree := Tree.nil)))
      (DeleteChain.singleton done))

theorem delete_nil (key : Rat) : Delete .nil key .nil :=
  ⟨deleteNilTrace key⟩

/-- Complete genuine trace for deleting the sole black node. -/
def deleteBlackLeafTrace (key : Rat) :
    DeleteTrace (.node .black key .nil .nil) key .nil := by
  let start := DeleteState.start (.node .black key .nil .nil) key
  let deficit : DeleteState := ⟨key, .nil, [], .fixup⟩
  let finalize : DeleteState := ⟨key, .nil, [], .rootFinalize⟩
  let done := DeleteState.finished .nil key
  refine
    { states := [start, deficit, finalize, done]
      chain := ?_
      begins := rfl
      ends := rfl }
  exact DeleteChain.cons (by
      simpa [start, deficit, DeleteState.start] using
        (DeleteStep.eraseNoLeftBlack (key := key)
          (right := Tree.nil) (outer := [])))
    (DeleteChain.cons (by
        simpa [deficit, finalize] using
          (DeleteStep.fixupAtRoot (key := key) (focus := Tree.nil)))
      (DeleteChain.cons (by
          simpa [finalize, done, DeleteState.finished, Tree.recolor] using
            (DeleteStep.finalizeRoot (key := key) (tree := Tree.nil)))
        (DeleteChain.singleton done)))

theorem delete_blackLeaf (key : Rat) :
    Delete (.node .black key .nil .nil) key .nil :=
  ⟨deleteBlackLeafTrace key⟩

/-- A black-height-zero tree whose observed root is black is necessarily
    NIL.  This is the color/height fact used in the `h = 0` and `h = 1`
    DeleteAux endpoints. -/
theorem BlackHeight.eq_nil_of_zero_of_rootColor_black
    {tree : Tree} (height : BlackHeight tree 0)
    (rootBlack : tree.rootColor = .black) :
    tree = .nil := by
  cases height with
  | nil => rfl
  | red => simp [Tree.rootColor] at rootBlack

/-- A locally valid tree of black height zero is either NIL or one red node
    with two NIL children. -/
theorem RBLocal.blackHeight_zero_shape
    {tree : Tree} (valid : RBLocal tree)
    (height : BlackHeight tree 0) :
    tree = .nil ∨ ∃ key, tree = .node .red key .nil .nil := by
  cases height with
  | nil => exact Or.inl rfl
  | @red key left right _ leftHeight rightHeight =>
      have childrenBlack :
          left.rootColor = .black ∧ right.rootColor = .black :=
        valid.2.1.2.2 rfl
      have leftNil :=
        RedBlackRat.CLRS.BlackHeight.eq_nil_of_zero_of_rootColor_black
          leftHeight childrenBlack.1
      have rightNil :=
        RedBlackRat.CLRS.BlackHeight.eq_nil_of_zero_of_rootColor_black
          rightHeight childrenBlack.2
      subst left
      subst right
      exact Or.inr ⟨key, rfl⟩

/-- If a red node with NIL left child is locally valid and its right subtree
    has black height zero, that right subtree must be NIL. -/
theorem RBLocal.red_nil_left_blackHeight_zero_right
    {key : Rat} {right : Tree}
    (valid : RBLocal (.node .red key .nil right))
    (height : BlackHeight right 0) :
    right = .nil := by
  have rightBlack : right.rootColor = .black :=
    (valid.2.1.2.2 rfl).2
  exact RedBlackRat.CLRS.BlackHeight.eq_nil_of_zero_of_rootColor_black
    height rightBlack

/-- In a strict BST, a root known to be maximal cannot have a right child.
    This is the specialized fact that keeps decreasing DeleteAux deletions
    out of the successor-search branch. -/
theorem BST.right_eq_nil_of_root_maximal
    {color : Color} {key : Rat} {left right : Tree}
    (ordered : BST (.node color key left right))
    (maximal : ∀ candidate ∈ (Tree.node color key left right).keys,
      candidate ≤ key) :
    right = .nil := by
  cases right with
  | nil => rfl
  | node rightColor rightKey rightLeft rightRight =>
      have keyLt : key < rightKey :=
        ordered.2.2.2 rightKey (by simp [Tree.keys])
      have keyGe : rightKey ≤ key := maximal rightKey (by simp [Tree.keys])
      grind

/-- A locally valid maximal root is exactly one of the three no-successor
    deletion shapes used by DeleteAux: a red leaf, a black leaf, or a black
    node whose sole child is a red leaf. -/
theorem RBLocal.maximal_root_shape
    {color : Color} {key : Rat} {left right : Tree}
    (valid : RBLocal (.node color key left right))
    (maximal : ∀ candidate ∈ (Tree.node color key left right).keys,
      candidate ≤ key) :
    right = .nil ∧
      match color with
      | .red => left = .nil
      | .black =>
          left = .nil ∨
            ∃ childKey, left = .node .red childKey .nil .nil := by
  have ordered : BST (.node color key left right) := valid.1
  have rightNil : right = .nil :=
    RedBlackRat.CLRS.BST.right_eq_nil_of_root_maximal
      ordered maximal
  subst right
  refine ⟨rfl, ?_⟩
  cases color with
  | red =>
      rcases valid.2.2 with ⟨height, balanced⟩
      cases balanced with
      | red leftHeight rightHeight =>
          cases rightHeight
          have leftBlack : left.rootColor = .black :=
            (valid.2.1.2.2 rfl).1
          exact BlackHeight.eq_nil_of_zero_of_rootColor_black
            leftHeight leftBlack
  | black =>
      rcases valid.2.2 with ⟨height, balanced⟩
      cases balanced with
      | black leftHeight rightHeight =>
          cases rightHeight
          have leftValid : RBLocal left :=
            ⟨valid.1.1, valid.2.1.1, ⟨0, leftHeight⟩⟩
          exact RedBlackRat.CLRS.RBLocal.blackHeight_zero_shape
            leftValid leftHeight

/-- Once the rightmost search has exposed a literal NIL right child, local
    red-black validity alone gives the same three deletion shapes. -/
theorem RBLocal.no_right_shape
    {color : Color} {key : Rat} {left : Tree}
    (valid : RBLocal (.node color key left .nil)) :
    match color with
    | .red => left = .nil
    | .black =>
        left = .nil ∨
          ∃ childKey, left = .node .red childKey .nil .nil := by
  cases color with
  | red =>
      rcases valid.2.2 with ⟨height, balanced⟩
      cases balanced with
      | red leftHeight rightHeight =>
          cases rightHeight
          have leftBlack : left.rootColor = .black :=
            (valid.2.1.2.2 rfl).1
          exact BlackHeight.eq_nil_of_zero_of_rootColor_black
            leftHeight leftBlack
  | black =>
      rcases valid.2.2 with ⟨height, balanced⟩
      cases balanced with
      | black leftHeight rightHeight =>
          cases rightHeight
          have leftValid : RBLocal left :=
            ⟨valid.1.1, valid.2.1.1, ⟨0, leftHeight⟩⟩
          exact RedBlackRat.CLRS.RBLocal.blackHeight_zero_shape
            leftValid leftHeight

/-- Replay the unique BST search path from a localized focus back to the
    global deletion start state. -/
theorem Cursor.FitsAt.prependDeleteSearch
    {cursor : Cursor} {interval : KeyInterval} {focus : Tree} {key : Rat}
    (localized : Cursor.FitsAt cursor interval focus)
    (keyFits : interval.Contains key)
    (completion : DeleteCompletion ⟨key, focus, cursor, .search⟩) :
    ∃ result : DeleteCompletion
        (DeleteState.start (cursor.plug focus) key),
      result.after = completion.after := by
  induction localized generalizing key with
  | root =>
      exact ⟨by
        simpa [DeleteState.start, Cursor.plug] using completion, rfl⟩
  | @left outer parentInterval color pivot sibling focus
      pivotFits focusFits siblingFits outerFits induction =>
      have less : key < pivot := by
        simpa [KeyInterval.Contains, KeyInterval.leftOf, Bound.Lt] using
          keyFits.2
      have parentFits : parentInterval.Contains key :=
        ⟨keyFits.1, keyFits.2.trans pivotFits.2⟩
      let parentCompletion := completion.prepend
        (DeleteStep.descendLeft less)
      rcases induction parentFits parentCompletion with
        ⟨result, resultAfter⟩
      refine ⟨by
        simpa [DeleteState.start, Cursor.plug, Frame.left, Frame.plug] using
          result, ?_⟩
      have parentAfter : parentCompletion.after = completion.after := by
        simp [parentCompletion, DeleteCompletion.prepend]
      exact resultAfter.trans parentAfter
  | @right outer parentInterval color pivot sibling focus
      pivotFits siblingFits focusFits outerFits induction =>
      have less : pivot < key := by
        simpa [KeyInterval.Contains, KeyInterval.rightOf, Bound.Lt] using
          keyFits.1
      have parentFits : parentInterval.Contains key :=
        ⟨pivotFits.1.trans keyFits.1, keyFits.2⟩
      let parentCompletion := completion.prepend
        (DeleteStep.descendRight less)
      rcases induction parentFits parentCompletion with
        ⟨result, resultAfter⟩
      refine ⟨by
        simpa [DeleteState.start, Cursor.plug, Frame.right, Frame.plug] using
          result, ?_⟩
      have parentAfter : parentCompletion.after = completion.after := by
        simp [parentCompletion, DeleteCompletion.prepend]
      exact resultAfter.trans parentAfter

/-- The search-prefix construction also retains the original localized
    completion as a literal suffix of the resulting state list. -/
theorem Cursor.FitsAt.prependDeleteSearch_decomposition
    {cursor : Cursor} {interval : KeyInterval} {focus : Tree} {key : Rat}
    (localized : Cursor.FitsAt cursor interval focus)
    (keyFits : interval.Contains key)
    (completion : DeleteCompletion ⟨key, focus, cursor, .search⟩) :
    ∃ result : DeleteCompletion
        (DeleteState.start (cursor.plug focus) key),
      result.after = completion.after ∧
      ∃ leading,
        DeleteState.start (cursor.plug focus) key :: result.tail =
          leading ++ ⟨key, focus, cursor, .search⟩ :: completion.tail := by
  induction localized generalizing key with
  | @root tree fits =>
      let result : DeleteCompletion (DeleteState.start tree key) := by
        simpa [DeleteState.start, Cursor.plug] using completion
      refine ⟨result, rfl, [], ?_⟩
      simp [result, DeleteState.start, Cursor.plug]
  | @left outer parentInterval color pivot sibling focus
      pivotFits focusFits siblingFits outerFits induction =>
      have less : key < pivot := by
        simpa [KeyInterval.Contains, KeyInterval.leftOf, Bound.Lt] using
          keyFits.2
      have parentFits : parentInterval.Contains key :=
        ⟨keyFits.1, keyFits.2.trans pivotFits.2⟩
      let parentState : DeleteState :=
        ⟨key, .node color pivot focus sibling, outer, .search⟩
      let localState : DeleteState :=
        ⟨key, focus, Frame.left color pivot sibling :: outer, .search⟩
      let parentCompletion := completion.prepend
        (DeleteStep.descendLeft less)
      rcases induction parentFits parentCompletion with
        ⟨result, resultAfter, leading, statesEq⟩
      let globalResult : DeleteCompletion
          (DeleteState.start
            (Cursor.plug outer (.node color pivot focus sibling)) key) := by
        simpa [DeleteState.start, Cursor.plug, Frame.left, Frame.plug] using
          result
      refine ⟨globalResult, ?_, leading ++ [parentState], ?_⟩
      · have parentAfter : parentCompletion.after = completion.after := by
          simp [parentCompletion, DeleteCompletion.prepend]
        exact resultAfter.trans parentAfter
      · have parentTail : parentCompletion.tail =
            localState :: completion.tail := rfl
        rw [parentTail] at statesEq
        simpa [globalResult, parentState, localState, List.append_assoc,
          DeleteState.start, Cursor.plug, Frame.left, Frame.plug] using statesEq
  | @right outer parentInterval color pivot sibling focus
      pivotFits siblingFits focusFits outerFits induction =>
      have less : pivot < key := by
        simpa [KeyInterval.Contains, KeyInterval.rightOf, Bound.Lt] using
          keyFits.1
      have parentFits : parentInterval.Contains key :=
        ⟨pivotFits.1.trans keyFits.1, keyFits.2⟩
      let parentState : DeleteState :=
        ⟨key, .node color pivot sibling focus, outer, .search⟩
      let localState : DeleteState :=
        ⟨key, focus, Frame.right color pivot sibling :: outer, .search⟩
      let parentCompletion := completion.prepend
        (DeleteStep.descendRight less)
      rcases induction parentFits parentCompletion with
        ⟨result, resultAfter, leading, statesEq⟩
      let globalResult : DeleteCompletion
          (DeleteState.start
            (Cursor.plug outer (.node color pivot sibling focus)) key) := by
        simpa [DeleteState.start, Cursor.plug, Frame.right, Frame.plug] using
          result
      refine ⟨globalResult, ?_, leading ++ [parentState], ?_⟩
      · have parentAfter : parentCompletion.after = completion.after := by
          simp [parentCompletion, DeleteCompletion.prepend]
        exact resultAfter.trans parentAfter
      · have parentTail : parentCompletion.tail =
            localState :: completion.tail := rfl
        rw [parentTail] at statesEq
        simpa [globalResult, parentState, localState, List.append_assoc,
          DeleteState.start, Cursor.plug, Frame.right, Frame.plug] using statesEq

/-- Prepending the genuine BST descent to a localized completion preserves
    any state property which holds on search states. -/
theorem Cursor.FitsAt.prependDeleteSearch_all
    {cursor : Cursor} {interval : KeyInterval} {focus : Tree}
    {key : Rat} {P : DeleteState → Prop}
    (localized : Cursor.FitsAt cursor interval focus)
    (keyFits : interval.Contains key)
    (completion : DeleteCompletion ⟨key, focus, cursor, .search⟩)
    (searchOK : ∀ state, state.phase = .search → P state)
    (localAll : ∀ state ∈
      (⟨key, focus, cursor, .search⟩ : DeleteState) :: completion.tail,
      P state) :
    ∃ result : DeleteCompletion
        (DeleteState.start (cursor.plug focus) key),
      result.after = completion.after ∧
      ∀ state ∈
        DeleteState.start (cursor.plug focus) key :: result.tail,
        P state := by
  induction localized generalizing key with
  | @root tree fits =>
      let result : DeleteCompletion
          (DeleteState.start tree key) := by
        simpa [DeleteState.start, Cursor.plug] using completion
      exact ⟨result, rfl, by
        simpa [result, DeleteState.start, Cursor.plug] using localAll⟩
  | @left outer parentInterval color pivot sibling focus
      pivotFits focusFits siblingFits outerFits induction =>
      have less : key < pivot := by
        simpa [KeyInterval.Contains, KeyInterval.leftOf, Bound.Lt] using
          keyFits.2
      have parentFits : parentInterval.Contains key :=
        ⟨keyFits.1, keyFits.2.trans pivotFits.2⟩
      let parentState : DeleteState :=
        ⟨key, .node color pivot focus sibling, outer, .search⟩
      let parentCompletion := completion.prepend
        (DeleteStep.descendLeft less)
      have parentAll :
          ∀ state ∈ parentState :: parentCompletion.tail,
            P state := by
        intro state member
        rcases List.mem_cons.mp member with equal | later
        · subst state
          exact searchOK parentState rfl
        · exact localAll state (by
            simpa [parentCompletion, DeleteCompletion.prepend] using later)
      rcases induction parentFits parentCompletion parentAll with
        ⟨result, resultAfter, allStates⟩
      let globalResult : DeleteCompletion
          (DeleteState.start
            (Cursor.plug outer (.node color pivot focus sibling)) key) := by
        simpa [DeleteState.start, Cursor.plug, Frame.left, Frame.plug]
          using result
      refine ⟨globalResult, ?_, ?_⟩
      · simpa [globalResult, parentCompletion, DeleteCompletion.prepend] using resultAfter
      · simpa [globalResult, DeleteState.start, Cursor.plug, Frame.left, Frame.plug]
          using allStates
  | @right outer parentInterval color pivot sibling focus
      pivotFits siblingFits focusFits outerFits induction =>
      have less : pivot < key := by
        simpa [KeyInterval.Contains, KeyInterval.rightOf, Bound.Lt] using
          keyFits.1
      have parentFits : parentInterval.Contains key :=
        ⟨pivotFits.1.trans keyFits.1, keyFits.2⟩
      let parentState : DeleteState :=
        ⟨key, .node color pivot sibling focus, outer, .search⟩
      let parentCompletion := completion.prepend
        (DeleteStep.descendRight less)
      have parentAll :
          ∀ state ∈ parentState :: parentCompletion.tail,
            P state := by
        intro state member
        rcases List.mem_cons.mp member with equal | later
        · subst state
          exact searchOK parentState rfl
        · exact localAll state (by
            simpa [parentCompletion, DeleteCompletion.prepend] using later)
      rcases induction parentFits parentCompletion parentAll with
        ⟨result, resultAfter, allStates⟩
      let globalResult : DeleteCompletion
          (DeleteState.start
            (Cursor.plug outer (.node color pivot sibling focus)) key) := by
        simpa [DeleteState.start, Cursor.plug, Frame.right, Frame.plug]
          using result
      refine ⟨globalResult, ?_, ?_⟩
      · simpa [globalResult, parentCompletion, DeleteCompletion.prepend] using resultAfter
      · simpa [globalResult, DeleteState.start, Cursor.plug, Frame.right, Frame.plug]
          using allStates

/-- A literal localized red leaf is removed by a complete real deletion
    trace, with no deletion fixup. -/
theorem delete_located_redLeaf
    {whole : Tree} {context : Context} {key : Rat}
    (wholeRB : RBTree whole)
    (located : context.Locates whole (.node .red key .nil .nil)) :
    Delete whole key (context.plug .nil) := by
  let rebuilt := context.plug (.nil : Tree)
  have cursorRootBlack : Cursor.RootBlack context.cursor := by
    have pluggedRootBlack :
        (context.cursor.plug (.node .red key .nil .nil)).rootColor =
          .black := by
      rw [show context.cursor.plug (.node .red key .nil .nil) = whole by
        simpa [Context.plug] using located.1.symm]
      exact wholeRB.2
    exact Cursor.rootBlack_of_plug pluggedRootBlack
  have rebuiltRootBlack : rebuilt.rootColor = .black := by
    exact cursorRootBlack.plug (by
      intro _
      rfl)
  have recolorEq : rebuilt.recolor .black = rebuilt :=
    Tree.recolor_black_eq_of_rootColor rebuiltRootBlack
  have finalizeStep : DeleteStep
      ⟨key, rebuilt, [], .rootFinalize⟩
      (DeleteState.finished rebuilt key) := by
    simpa [DeleteState.finished, recolorEq] using
      (DeleteStep.finalizeRoot (key := key) (tree := rebuilt))
  have eraseStep : DeleteStep
      ⟨key, .node .red key .nil .nil, context.cursor, .search⟩
      ⟨key, rebuilt, [], .rootFinalize⟩ := by
    simpa [rebuilt, Context.plug] using
      (DeleteStep.eraseNoLeftRed (key := key)
        (right := Tree.nil) (outer := context.cursor))
  let completion : DeleteCompletion
      ⟨key, .node .red key .nil .nil, context.cursor, .search⟩ :=
    ((DeleteCompletion.finished rebuilt key).prepend finalizeStep).prepend
      eraseStep
  have keyFits : context.interval.Contains key :=
    located.fits key (by simp [Tree.keys])
  rcases Cursor.FitsAt.prependDeleteSearch located.2 keyFits completion with
    ⟨globalCompletion, globalAfter⟩
  have completionAfter : completion.after = rebuilt := rfl
  have finalAfter : globalCompletion.after = rebuilt :=
    globalAfter.trans completionAfter
  exact ⟨by
    simpa [Context.plug, rebuilt, located.1, finalAfter] using
      globalCompletion.toTrace⟩

/-- A genuine deletion of a localized red leaf has no fixup state at all. -/
theorem delete_located_redLeaf_no_fixup
    {whole : Tree} {context : Context} {key : Rat}
    (wholeRB : RBTree whole)
    (located : context.Locates whole (.node .red key .nil .nil)) :
    ∃ trace : DeleteTrace whole key (context.plug .nil),
      ∀ state ∈ trace.states, state.phase ≠ .fixup := by
  let rebuilt := context.plug (.nil : Tree)
  have cursorRootBlack : Cursor.RootBlack context.cursor := by
    apply Cursor.rootBlack_of_plug
    rw [show context.cursor.plug (.node .red key .nil .nil) = whole by
      simpa [Context.plug] using located.1.symm]
    exact wholeRB.2
  have rebuiltRootBlack : rebuilt.rootColor = .black :=
    cursorRootBlack.plug (by intro _; rfl)
  have recolorEq : rebuilt.recolor .black = rebuilt :=
    Tree.recolor_black_eq_of_rootColor rebuiltRootBlack
  have finalizeStep : DeleteStep
      ⟨key, rebuilt, [], .rootFinalize⟩
      (DeleteState.finished rebuilt key) := by
    simpa [DeleteState.finished, recolorEq] using
      (DeleteStep.finalizeRoot (key := key) (tree := rebuilt))
  have eraseStep : DeleteStep
      ⟨key, .node .red key .nil .nil, context.cursor, .search⟩
      ⟨key, rebuilt, [], .rootFinalize⟩ := by
    simpa [rebuilt, Context.plug] using
      (DeleteStep.eraseNoLeftRed (key := key)
        (right := Tree.nil) (outer := context.cursor))
  let completion : DeleteCompletion
      ⟨key, .node .red key .nil .nil, context.cursor, .search⟩ :=
    ((DeleteCompletion.finished rebuilt key).prepend finalizeStep).prepend
      eraseStep
  have localAll :
      ∀ state ∈
        (⟨key, .node .red key .nil .nil, context.cursor,
          .search⟩ : DeleteState) :: completion.tail,
        state.phase ≠ .fixup := by
    intro state member
    simp only [completion, DeleteCompletion.prepend,
      DeleteCompletion.finished, List.mem_cons] at member
    rcases member with rfl | rfl | rfl | impossible
    all_goals simp_all [DeleteState.finished]
  have searchOK :
      ∀ (state : DeleteState), state.phase = .search →
        state.phase ≠ .fixup := by
    intro state search fixup
    cases search.symm.trans fixup
  have keyFits : context.interval.Contains key :=
    located.fits key (by simp [Tree.keys])
  rcases Cursor.FitsAt.prependDeleteSearch_all located.2 keyFits
      completion searchOK localAll with
    ⟨globalCompletion, globalAfter, globalAll⟩
  have finalAfter : globalCompletion.after = rebuilt := by
    simpa [completion, DeleteCompletion.prepend,
      DeleteCompletion.finished] using globalAfter
  let trace : DeleteTrace whole key (context.plug .nil) :=
    { states := DeleteState.start whole key :: globalCompletion.tail
      chain := by
        rw [located.1]
        simpa [Context.plug] using globalCompletion.chain
      begins := rfl
      ends := by
        rw [located.1]
        simpa [Context.plug, rebuilt, finalAfter, DeleteState.start]
          using globalCompletion.ends }
  refine ⟨trace, ?_⟩
  intro state member
  exact globalAll state (by
    simpa [trace, located.1, Context.plug] using member)

/-- The `h = 1` terminal DeleteAux operation: delete a black node with one
    red left leaf, then take the genuine red-focus exit that blackens the
    replacement. -/
theorem delete_located_black_with_redLeft
    {whole : Tree} {context : Context} {key childKey : Rat}
    (wholeRB : RBTree whole)
    (located : context.Locates whole
      (.node .black key (.node .red childKey .nil .nil) .nil))
    (nonroot : context.cursor ≠ []) :
    Delete whole key
      (context.plug (.node .black childKey .nil .nil)) := by
  have cursorCons : ∃ frame outer, context.cursor = frame :: outer := by
    cases cursorEq : context.cursor with
    | nil => exact False.elim (nonroot cursorEq)
    | cons frame outer => exact ⟨frame, outer, rfl⟩
  rcases cursorCons with ⟨frame, outer, cursorEq⟩
  let rebuilt :=
    Cursor.plug (frame :: outer) (.node .black childKey .nil .nil)
  have cursorRootBlack : Cursor.RootBlack (frame :: outer) := by
    have pluggedRootBlack :
        (Cursor.plug (frame :: outer)
          (.node .black key (.node .red childKey .nil .nil) .nil)).rootColor =
            .black := by
      rw [← cursorEq]
      rw [show context.cursor.plug
          (.node .black key (.node .red childKey .nil .nil) .nil) = whole by
        simpa [Context.plug] using located.1.symm]
      exact wholeRB.2
    exact Cursor.rootBlack_of_plug pluggedRootBlack
  have rebuiltRootBlack : rebuilt.rootColor = .black := by
    exact cursorRootBlack.plug (by intro impossible; cases impossible)
  have recolorEq : rebuilt.recolor .black = rebuilt :=
    Tree.recolor_black_eq_of_rootColor rebuiltRootBlack
  have finalizeStep : DeleteStep
      ⟨key, rebuilt, [], .rootFinalize⟩
      (DeleteState.finished rebuilt key) := by
    simpa [DeleteState.finished, recolorEq] using
      (DeleteStep.finalizeRoot (key := key) (tree := rebuilt))
  have redFocusStep : DeleteStep
      ⟨key, .node .red childKey .nil .nil, frame :: outer, .fixup⟩
      ⟨key, rebuilt, [], .rootFinalize⟩ := by
    simpa [rebuilt] using
      (DeleteStep.fixupRed (key := key) (focusKey := childKey)
        (left := Tree.nil) (right := Tree.nil)
        (frame := frame) (outer := outer))
  have eraseStep : DeleteStep
      ⟨key, .node .black key (.node .red childKey .nil .nil) .nil,
        frame :: outer, .search⟩
      ⟨key, .node .red childKey .nil .nil,
        frame :: outer, .fixup⟩ := by
    simpa using
      (DeleteStep.eraseNoRightBlack (key := key)
        (leftColor := Color.red) (leftKey := childKey)
        (leftLeft := Tree.nil) (leftRight := Tree.nil)
        (outer := frame :: outer))
  let completion : DeleteCompletion
      ⟨key, .node .black key (.node .red childKey .nil .nil) .nil,
        frame :: outer, .search⟩ :=
    (((DeleteCompletion.finished rebuilt key).prepend finalizeStep).prepend
      redFocusStep).prepend eraseStep
  have keyFits : context.interval.Contains key :=
    located.fits key (by simp [Tree.keys])
  have localized : Cursor.FitsAt (frame :: outer) context.interval
      (.node .black key (.node .red childKey .nil .nil) .nil) := by
    rw [← cursorEq]
    exact located.2
  rcases Cursor.FitsAt.prependDeleteSearch localized keyFits completion with
    ⟨globalCompletion, globalAfter⟩
  have completionAfter : completion.after = rebuilt := rfl
  have finalAfter : globalCompletion.after = rebuilt :=
    globalAfter.trans completionAfter
  exact ⟨by
    simpa [Context.plug, cursorEq, rebuilt, located.1, finalAfter] using
      globalCompletion.toTrace⟩

/-- In the black-node/red-left-child terminal case, the sole genuine fixup
    state is the red replacement at the deleted node's original cursor. -/
theorem delete_located_black_with_redLeft_fixup_shape
    {whole : Tree} {context : Context} {key childKey : Rat}
    (wholeRB : RBTree whole)
    (located : context.Locates whole
      (.node .black key (.node .red childKey .nil .nil) .nil))
    (nonroot : context.cursor ≠ []) :
    ∃ trace : DeleteTrace whole key
        (context.plug (.node .black childKey .nil .nil)),
      ∀ state ∈ trace.states, state.phase = .fixup →
        state.cursor = context.cursor ∧
        state.focus.rootColor = .red := by
  rcases List.exists_cons_of_ne_nil nonroot with
    ⟨frame, outer, cursorEq⟩
  let rebuilt :=
    Cursor.plug (frame :: outer) (.node .black childKey .nil .nil)
  have cursorRootBlack : Cursor.RootBlack (frame :: outer) := by
    apply Cursor.rootBlack_of_plug
    rw [← cursorEq]
    rw [show context.cursor.plug
        (.node .black key (.node .red childKey .nil .nil) .nil) =
        whole by simpa [Context.plug] using located.1.symm]
    exact wholeRB.2
  have rebuiltRootBlack : rebuilt.rootColor = .black :=
    cursorRootBlack.plug (by intro impossible; cases impossible)
  have recolorEq : rebuilt.recolor .black = rebuilt :=
    Tree.recolor_black_eq_of_rootColor rebuiltRootBlack
  have finalizeStep : DeleteStep
      ⟨key, rebuilt, [], .rootFinalize⟩
      (DeleteState.finished rebuilt key) := by
    simpa [DeleteState.finished, recolorEq] using
      (DeleteStep.finalizeRoot (key := key) (tree := rebuilt))
  have redFocusStep : DeleteStep
      ⟨key, .node .red childKey .nil .nil, frame :: outer, .fixup⟩
      ⟨key, rebuilt, [], .rootFinalize⟩ := by
    simpa [rebuilt] using
      (DeleteStep.fixupRed (key := key) (focusKey := childKey)
        (left := Tree.nil) (right := Tree.nil)
        (frame := frame) (outer := outer))
  have eraseStep : DeleteStep
      ⟨key, .node .black key (.node .red childKey .nil .nil) .nil,
        frame :: outer, .search⟩
      ⟨key, .node .red childKey .nil .nil,
        frame :: outer, .fixup⟩ := by
    simpa using
      (DeleteStep.eraseNoRightBlack (key := key)
        (leftColor := Color.red) (leftKey := childKey)
        (leftLeft := Tree.nil) (leftRight := Tree.nil)
        (outer := frame :: outer))
  let completion : DeleteCompletion
      ⟨key, .node .black key (.node .red childKey .nil .nil) .nil,
        frame :: outer, .search⟩ :=
    (((DeleteCompletion.finished rebuilt key).prepend finalizeStep).prepend
      redFocusStep).prepend eraseStep
  have localAll :
      ∀ state ∈
        (⟨key, .node .black key (.node .red childKey .nil .nil) .nil,
          frame :: outer, .search⟩ : DeleteState) :: completion.tail,
        state.phase = .fixup →
          state.cursor = frame :: outer ∧
          state.focus.rootColor = .red := by
    intro state member phase
    simp only [completion, DeleteCompletion.prepend,
      DeleteCompletion.finished, List.mem_cons] at member
    rcases member with rfl | rfl | rfl | rfl | impossible
    all_goals simp_all [DeleteState.finished, Tree.rootColor]
  have searchOK :
      ∀ (state : DeleteState), state.phase = .search →
        (state.phase = .fixup →
          state.cursor = frame :: outer ∧
          state.focus.rootColor = .red) := by
    intro state search fixup
    cases search.symm.trans fixup
  have keyFits : context.interval.Contains key :=
    located.fits key (by simp [Tree.keys])
  have localized : Cursor.FitsAt (frame :: outer) context.interval
      (.node .black key (.node .red childKey .nil .nil) .nil) := by
    rw [← cursorEq]
    exact located.2
  rcases Cursor.FitsAt.prependDeleteSearch_all localized keyFits
      completion searchOK localAll with
    ⟨globalCompletion, globalAfter, globalAll⟩
  have finalAfter : globalCompletion.after = rebuilt := by
    simpa [completion, DeleteCompletion.prepend,
      DeleteCompletion.finished] using globalAfter
  let trace : DeleteTrace whole key
      (context.plug (.node .black childKey .nil .nil)) :=
    { states := DeleteState.start whole key :: globalCompletion.tail
      chain := by
        rw [located.1]
        simpa [Context.plug, cursorEq] using globalCompletion.chain
      begins := rfl
      ends := by
        rw [located.1]
        simpa [Context.plug, cursorEq, rebuilt, finalAfter,
          DeleteState.start] using globalCompletion.ends }
  refine ⟨trace, ?_⟩
  intro state member phase
  have cursorAt := globalAll state (by
    simpa [trace, located.1, Context.plug, cursorEq] using member) phase
  simpa [cursorEq] using cursorAt

theorem delete_located_black_with_redLeft_fixup_cursor
    {whole : Tree} {context : Context} {key childKey : Rat}
    (wholeRB : RBTree whole)
    (located : context.Locates whole
      (.node .black key (.node .red childKey .nil .nil) .nil))
    (nonroot : context.cursor ≠ []) :
    ∃ trace : DeleteTrace whole key
        (context.plug (.node .black childKey .nil .nil)),
      ∀ state ∈ trace.states, state.phase = .fixup →
        state.cursor = context.cursor := by
  rcases delete_located_black_with_redLeft_fixup_shape
      wholeRB located nonroot with ⟨trace, shape⟩
  exact ⟨trace, by
    intro state member phase
    exact (shape state member phase).1⟩

/-- The states following a real local repair edge are a suffix of the same
    complete deletion trace. -/
def DeleteBoundaryOccurrence.nextCompletion
    {before : Tree} {key : Rat} {after : Tree}
    {trace : DeleteTrace before key after}
    (occurrence : DeleteBoundaryOccurrence trace) :
    DeleteCompletion occurrence.next := by
  have boundaryChain : DeleteChain
      (occurrence.boundary :: occurrence.next :: occurrence.afterStates) := by
    have traceChain := trace.chain
    rw [occurrence.decomposition] at traceChain
    exact traceChain.dropPrefix
  have nextChain :
      DeleteChain (occurrence.next :: occurrence.afterStates) := by
    cases boundaryChain with
    | cons _ chain => exact chain
  have traceEnds := trace.ends
  rw [occurrence.decomposition] at traceEnds
  have nextMember : occurrence.next ∈ trace.states := by
    rw [occurrence.decomposition]
    simp
  have nextKey : occurrence.next.deletedKey = key := by
    simpa [DeleteState.start] using
      trace.chain.deletedKey_eq_of_mem trace.begins nextMember
  refine
    { after := after
      tail := occurrence.afterStates
      chain := nextChain
      ends := ?_ }
  simpa [nextKey] using traceEnds

namespace Cursor

/-- `inner` is at or below the local boundary described by `outer`. -/
def AtOrBelow (outer inner : Cursor) : Prop :=
  ∃ leading, inner = leading ++ outer

theorem AtOrBelow.pop_or_eq
    {boundary : Cursor} {frame : Frame} {outer : Cursor}
    (within : AtOrBelow boundary (frame :: outer)) :
    frame :: outer = boundary ∨ AtOrBelow boundary outer := by
  rcases within with ⟨leading, equal⟩
  cases leading with
  | nil =>
      exact Or.inl (by simpa using equal)
  | cons first rest =>
      have tailEqual : outer = rest ++ boundary := by
        simpa using List.cons.inj equal |>.2
      exact Or.inr ⟨rest, tailEqual⟩

theorem AtOrBelow.cons {boundary cursor : Cursor}
    (within : AtOrBelow boundary cursor) (frame : Frame) :
    AtOrBelow boundary (frame :: cursor) := by
  rcases within with ⟨leading, equal⟩
  exact ⟨frame :: leading, by simp [equal]⟩

theorem AtOrBelow.boundary_eq_nil
    {boundary : Cursor} (within : AtOrBelow boundary []) :
    boundary = [] := by
  rcases within with ⟨leading, equal⟩
  exact (List.append_eq_nil_iff.mp equal.symm).2

theorem AtOrBelow.refl (cursor : Cursor) : AtOrBelow cursor cursor :=
  ⟨[], by simp⟩

theorem AtOrBelow.trans {outer middle inner : Cursor}
    (outerMiddle : AtOrBelow outer middle)
    (middleInner : AtOrBelow middle inner) :
    AtOrBelow outer inner := by
  rcases outerMiddle with ⟨first, rfl⟩
  rcases middleInner with ⟨second, rfl⟩
  exact ⟨second ++ first, by simp [List.append_assoc]⟩

end Cursor

/-- A nonempty localized BST has a literal rightmost node.  The returned
    context locates that node in the same whole tree, records that its key is
    maximal in the original localized subtree, and retains the original
    cursor as a suffix. -/
theorem Context.Locates.exists_maximal_node
    {whole subtree : Tree} {context : Context}
    (located : context.Locates whole subtree)
    (ordered : BST subtree) (nonempty : subtree ≠ .nil) :
    ∃ (terminal : Context) (color : Color) (key : Rat) (left : Tree),
      terminal.Locates whole (.node color key left .nil) ∧
      key ∈ subtree.keys ∧
      (∀ candidate ∈ subtree.keys, candidate ≤ key) ∧
      Cursor.AtOrBelow context.cursor terminal.cursor := by
  induction subtree generalizing whole context with
  | nil => exact False.elim (nonempty rfl)
  | node color rootKey left right leftIH rightIH =>
      cases right with
      | nil =>
          refine ⟨context, color, rootKey, left, located,
            by simp [Tree.keys], ?_, Cursor.AtOrBelow.refl context.cursor⟩
          intro candidate member
          simp only [Tree.keys, List.append_nil, List.mem_cons] at member
          rcases member with rfl | member
          · grind
          · have candidateLt : candidate < rootKey :=
              ordered.2.2.1 candidate member
            grind
      | node rightColor rightKey rightLeft rightRight =>
          let rightTree :=
            Tree.node rightColor rightKey rightLeft rightRight
          let rightContext : Context :=
            { cursor := Frame.right color rootKey left :: context.cursor
              interval := context.interval.rightOf rootKey }
          have rightLocated : rightContext.Locates whole rightTree := by
            constructor
            · simpa [rightContext, rightTree, Context.plug, Cursor.plug,
                Frame.right, Frame.plug] using located.1
            · exact located.2.rightChild ordered
          have rightOrdered : BST rightTree := ordered.2.1
          rcases rightIH rightLocated rightOrdered (by simp [rightTree]) with
            ⟨terminal, terminalColor, maximum, terminalLeft,
              terminalLocated, maximumMember, rightMaximum, terminalWithin⟩
          have rightKeyMember : rightKey ∈ rightTree.keys := by
            simp [rightTree, Tree.keys]
          have rootLtRightKey : rootKey < rightKey :=
            ordered.2.2.2 rightKey (by
              simpa [rightTree] using rightKeyMember)
          have rightKeyLeMaximum : rightKey ≤ maximum :=
            rightMaximum rightKey rightKeyMember
          have rootLtMaximum : rootKey < maximum := by
            grind
          have contextWithinRight : Cursor.AtOrBelow context.cursor
              rightContext.cursor := by
            exact Cursor.AtOrBelow.cons
              (Cursor.AtOrBelow.refl context.cursor)
              (Frame.right color rootKey left)
          refine ⟨terminal, terminalColor, maximum, terminalLeft,
            terminalLocated, ?_, ?_,
            contextWithinRight.trans terminalWithin⟩
          · simp only [Tree.keys, List.mem_cons, List.mem_append]
            apply Or.inr
            apply Or.inr
            simpa only [Tree.keys, List.mem_cons, List.mem_append] using
              maximumMember
          intro candidate member
          simp only [Tree.keys, List.mem_cons, List.mem_append] at member
          rcases member with rfl | member
          · grind
          · rcases member with leftMember | rightMember
            · have candidateLtRoot : candidate < rootKey :=
                ordered.2.2.1 candidate leftMember
              grind
            · have rightMember' : candidate ∈
                  (Tree.node rightColor rightKey rightLeft rightRight).keys := by
                simpa only [Tree.keys, List.mem_cons, List.mem_append] using
                  rightMember
              exact rightMaximum candidate rightMember'

/-- Relational black height is functional. -/
theorem BlackHeight.unique {tree : Tree} {first second : Nat}
    (firstHeight : BlackHeight tree first)
    (secondHeight : BlackHeight tree second) :
    first = second := by
  induction firstHeight generalizing second with
  | nil => cases secondHeight; rfl
  | red leftHeight rightHeight leftIH rightIH =>
      cases secondHeight with
      | red secondLeft secondRight => exact leftIH secondLeft
  | black leftHeight rightHeight leftIH rightIH =>
      cases secondHeight with
      | black secondLeft secondRight =>
          exact congrArg (fun height => height + 1) (leftIH secondLeft)

/-- Any balanced whole tree represented by a cursor has a balanced focus. -/
theorem Cursor.blackHeight_focus
    {cursor : Cursor} {focus : Tree} {wholeHeight : Nat}
    (balanced : BlackHeight (cursor.plug focus) wholeHeight) :
    ∃ focusHeight, BlackHeight focus focusHeight := by
  induction cursor generalizing focus wholeHeight with
  | nil => exact ⟨wholeHeight, balanced⟩
  | cons frame outer induction =>
      rcases induction balanced with ⟨parentHeight, parentBalanced⟩
      cases frame with
      | mk side color parentKey sibling =>
          cases side <;> cases parentBalanced with
          | red leftHeight rightHeight =>
              first | exact ⟨_, leftHeight⟩ | exact ⟨_, rightHeight⟩
          | black leftHeight rightHeight =>
              first | exact ⟨_, leftHeight⟩ | exact ⟨_, rightHeight⟩

/-- Global red-black legality supplies local legality at every literal
    context focus. -/
theorem Context.Locates.localRB
    {whole subtree : Tree} {context : Context}
    (located : context.Locates whole subtree) (legal : RBTree whole) :
    RBLocal subtree := by
  have pluggedRB : RBTree (context.cursor.plug subtree) := by
    rw [show context.cursor.plug subtree = whole by
      simpa [Context.plug] using located.1.symm]
    exact legal
  have localBST : BST subtree :=
    Cursor.bst_focus pluggedRB.1.1
  have localRedChildren : RedChildrenBlack subtree :=
    (redPathOK_of_plug pluggedRB.1.2.1).1
  rcases pluggedRB.1.2.2 with ⟨wholeHeight, wholeBalanced⟩
  rcases Cursor.blackHeight_focus wholeBalanced with
    ⟨localHeight, localBalanced⟩
  exact ⟨localBST, localRedChildren, ⟨localHeight, localBalanced⟩⟩

/-- If the same literal cursor rebuilds a BST after a local operation, its
    original exact interval localization transports to the new focus.  This
    is the converse direction needed after a no-boundary DeleteAux repair. -/
theorem Cursor.FitsAt.of_plugBST
    {cursor : Cursor} {interval : KeyInterval} {before after : Tree}
    (localized : Cursor.FitsAt cursor interval before)
    (wholeBST : BST (Cursor.plug cursor after)) :
    Cursor.FitsAt cursor interval after := by
  induction localized generalizing after with
  | root => exact .root (Fits.unbounded after)
  | @left outer parentInterval color pivot sibling focus
      pivotFits focusFits siblingFits outerFits induction =>
      let parentAfter := Tree.node color pivot after sibling
      have outerAfter : Cursor.FitsAt outer parentInterval parentAfter := by
        apply induction
        simpa [parentAfter, Cursor.plug, Frame.left, Frame.plug] using
          wholeBST
      have parentBST : BST parentAfter := by
        exact Cursor.bst_focus wholeBST
      have parentFits : Fits parentInterval parentAfter :=
        outerAfter.focusFits
      have afterFits : Fits (parentInterval.leftOf pivot) after := by
        intro key member
        have inParent : parentInterval.Contains key :=
          parentFits key (by simp [parentAfter, Tree.keys, member])
        have less : key < pivot :=
          parentBST.2.2.1 key member
        exact ⟨inParent.1, less⟩
      exact .left pivotFits afterFits siblingFits outerAfter
  | @right outer parentInterval color pivot sibling focus
      pivotFits siblingFits focusFits outerFits induction =>
      let parentAfter := Tree.node color pivot sibling after
      have outerAfter : Cursor.FitsAt outer parentInterval parentAfter := by
        apply induction
        simpa [parentAfter, Cursor.plug, Frame.right, Frame.plug] using
          wholeBST
      have parentBST : BST parentAfter := by
        exact Cursor.bst_focus wholeBST
      have parentFits : Fits parentInterval parentAfter :=
        outerAfter.focusFits
      have afterFits : Fits (parentInterval.rightOf pivot) after := by
        intro key member
        have inParent : parentInterval.Contains key :=
          parentFits key (by simp [parentAfter, Tree.keys, member])
        have less : pivot < key :=
          parentBST.2.2.2 key member
        exact ⟨less, inParent.2⟩
      exact .right pivotFits siblingFits afterFits outerAfter

/-- A cursor whose hole is treated as a balanced subtree of the stated
    logical black height and logical root color.  Siblings are literal trees
    in the current cursor.  At the outer root the logical root must be black.

    For an extra-black focus with actual black height `h`, this relation is
    used at logical height `h + 1` and logical root color black. -/
inductive EffectiveRBPath : Nat → Color → Cursor → Prop where
  | root {height : Nat} : EffectiveRBPath height .black []
  | left {height : Nat} {focusColor parentColor : Color}
      {parentKey : Rat} {sibling : Tree} {outer : Cursor}
      (siblingLocal : RBLocal sibling)
      (siblingHeight : BlackHeight sibling height)
      (redParent : parentColor = .red →
        focusColor = .black ∧ sibling.rootColor = .black)
      (outerPath : EffectiveRBPath
        (height + colorWeight parentColor) parentColor outer) :
      EffectiveRBPath height focusColor
        (Frame.left parentColor parentKey sibling :: outer)
  | right {height : Nat} {focusColor parentColor : Color}
      {parentKey : Rat} {sibling : Tree} {outer : Cursor}
      (siblingLocal : RBLocal sibling)
      (siblingHeight : BlackHeight sibling height)
      (redParent : parentColor = .red →
        sibling.rootColor = .black ∧ focusColor = .black)
      (outerPath : EffectiveRBPath
        (height + colorWeight parentColor) parentColor outer) :
      EffectiveRBPath height focusColor
        (Frame.right parentColor parentKey sibling :: outer)

/-- Logically blackening the focus weakens only the nearest red-parent
    condition; all literal siblings and higher frames stay unchanged. -/
theorem EffectiveRBPath.blackenFocus
    {height : Nat} {color : Color} {cursor : Cursor}
    (path : EffectiveRBPath height color cursor) :
    EffectiveRBPath height .black cursor := by
  cases path with
  | root => exact .root
  | left siblingLocal siblingHeight redParent outerPath =>
      exact .left siblingLocal siblingHeight
        (by intro parentRed; exact ⟨rfl, (redParent parentRed).2⟩)
        outerPath
  | right siblingLocal siblingHeight redParent outerPath =>
      exact .right siblingLocal siblingHeight
        (by intro parentRed; exact ⟨(redParent parentRed).1, rfl⟩)
        outerPath

/-- A balanced original zipper yields its literal effective path. -/
theorem EffectiveRBPath.of_plug
    {cursor : Cursor} {focus : Tree} {height : Nat}
    (focusHeight : BlackHeight focus height)
    (wholeRB : RBTree (cursor.plug focus)) :
    EffectiveRBPath height focus.rootColor cursor := by
  induction cursor generalizing focus height with
  | nil =>
      have rootBlack : focus.rootColor = .black := by
        simpa [Cursor.plug] using wholeRB.2
      rw [rootBlack]
      exact .root
  | cons frame outer induction =>
      have parentBST : BST (frame.plug focus) :=
        Cursor.bst_focus (cursor := outer) wholeRB.1.1
      have parentRedChildren : RedChildrenBlack (frame.plug focus) :=
        (redPathOK_of_plug (cursor := outer)
          (focus := frame.plug focus) wholeRB.1.2.1).1
      rcases wholeRB.1.2.2 with ⟨wholeHeight, wholeBalanced⟩
      rcases Cursor.blackHeight_focus (cursor := outer)
          (focus := frame.plug focus) wholeBalanced with
        ⟨parentHeight, parentBalanced⟩
      have outerRB : RBTree (Cursor.plug outer (frame.plug focus)) := wholeRB
      have outerPath := induction parentBalanced outerRB
      cases frame with
      | mk side color parentKey sibling =>
          cases side with
          | left =>
              simp only [Frame.plug, BST] at parentBST
              simp only [Frame.plug, RedChildrenBlack] at parentRedChildren
              cases parentBalanced with
              | red focusAt siblingAt =>
                  have heightEq :=
                    RedBlackRat.CLRS.BlackHeight.unique focusHeight focusAt
                  subst height
                  exact .left
                    ⟨parentBST.2.1, parentRedChildren.2.1,
                      ⟨_, siblingAt⟩⟩
                    siblingAt
                    (by
                      intro _
                      exact ⟨parentRedChildren.2.2 rfl |>.1,
                        parentRedChildren.2.2 rfl |>.2⟩)
                    outerPath
              | black focusAt siblingAt =>
                  have heightEq :=
                    RedBlackRat.CLRS.BlackHeight.unique focusHeight focusAt
                  subst height
                  exact .left
                    ⟨parentBST.2.1, parentRedChildren.2.1,
                      ⟨_, siblingAt⟩⟩
                    siblingAt
                    (by intro impossible; contradiction)
                    outerPath
          | right =>
              simp only [Frame.plug, BST] at parentBST
              simp only [Frame.plug, RedChildrenBlack] at parentRedChildren
              cases parentBalanced with
              | red siblingAt focusAt =>
                  have heightEq :=
                    RedBlackRat.CLRS.BlackHeight.unique focusHeight focusAt
                  subst height
                  exact .right
                    ⟨parentBST.1, parentRedChildren.1,
                      ⟨_, siblingAt⟩⟩
                    siblingAt
                    (by
                      intro _
                      exact ⟨parentRedChildren.2.2 rfl |>.1,
                        parentRedChildren.2.2 rfl |>.2⟩)
                    outerPath
              | black siblingAt focusAt =>
                  have heightEq :=
                    RedBlackRat.CLRS.BlackHeight.unique focusHeight focusAt
                  subst height
                  exact .right
                    ⟨parentBST.1, parentRedChildren.1,
                      ⟨_, siblingAt⟩⟩
                    siblingAt
                    (by intro impossible; contradiction)
                    outerPath

/-- Reifying an effective path around a locally valid focus reconstructs
    global red/black validity.  BST is deliberately separate. -/
theorem EffectiveRBPath.plug_redBlack
    {height : Nat} {color : Color} {cursor : Cursor} {focus : Tree}
    (path : EffectiveRBPath height color cursor)
    (focusColor : focus.rootColor = color)
    (focusRedChildren : RedChildrenBlack focus)
    (focusHeight : BlackHeight focus height) :
    RedChildrenBlack (cursor.plug focus) ∧
      (∃ wholeHeight, BlackHeight (cursor.plug focus) wholeHeight) ∧
      (cursor.plug focus).rootColor = .black := by
  induction path generalizing focus with
  | @root pathHeight =>
      exact ⟨focusRedChildren, ⟨pathHeight, by
        simpa [Cursor.plug] using focusHeight⟩, by
        simpa [Cursor.plug] using focusColor⟩
  | @left height logicalColor parentColor parentKey sibling outer
      siblingLocal siblingHeight redParent outerPath induction =>
      have parentColorEq :
          ((Frame.left parentColor parentKey sibling).plug focus).rootColor =
            parentColor := rfl
      have parentRedChildren : RedChildrenBlack
          ((Frame.left parentColor parentKey sibling).plug focus) := by
        refine ⟨focusRedChildren, siblingLocal.2.1, ?_⟩
        intro parentRed
        exact ⟨(redParent parentRed).1 ▸ focusColor,
          (redParent parentRed).2⟩
      have parentHeight : BlackHeight
          ((Frame.left parentColor parentKey sibling).plug focus)
          (height + colorWeight parentColor) := by
        cases parentColor with
        | red => exact BlackHeight.red focusHeight siblingHeight
        | black => exact BlackHeight.black focusHeight siblingHeight
      exact induction parentColorEq parentRedChildren parentHeight

  | @right height logicalColor parentColor parentKey sibling outer
      siblingLocal siblingHeight redParent outerPath induction =>
      have parentColorEq :
          ((Frame.right parentColor parentKey sibling).plug focus).rootColor =
            parentColor := rfl
      have parentRedChildren : RedChildrenBlack
          ((Frame.right parentColor parentKey sibling).plug focus) := by
        refine ⟨siblingLocal.2.1, focusRedChildren, ?_⟩
        intro parentRed
        exact ⟨(redParent parentRed).1,
          (redParent parentRed).2 ▸ focusColor⟩
      have parentHeight : BlackHeight
          ((Frame.right parentColor parentKey sibling).plug focus)
          (height + colorWeight parentColor) := by
        cases parentColor with
        | red => exact BlackHeight.red siblingHeight focusHeight
        | black => exact BlackHeight.black siblingHeight focusHeight
      exact induction parentColorEq parentRedChildren parentHeight

/-- A black-rooted balanced sibling whose children are black may be recolored
    red, lowering its black height by exactly one. -/
theorem BlackHeight.recolorRed_of_blackRoot
    {tree : Tree} {height : Nat}
    (balanced : BlackHeight tree (height + 1))
    (rootBlack : tree.rootColor = .black) :
    BlackHeight (tree.recolor .red) height := by
  cases tree with
  | nil =>
      cases balanced
  | node color key left right =>
      simp only [Tree.rootColor] at rootBlack
      subst color
      cases balanced with
      | black leftHeight rightHeight =>
          exact BlackHeight.red leftHeight rightHeight

/-- Recoloring a locally valid black-rooted sibling red is locally valid
    exactly when both of its actual children are black. -/
theorem RedChildrenBlack.recolorRed_of_childrenBlack
    {tree : Tree} (valid : RedChildrenBlack tree)
    (leftBlack : tree.left.rootColor = .black)
    (rightBlack : tree.right.rootColor = .black) :
    RedChildrenBlack (tree.recolor .red) := by
  cases tree with
  | nil => trivial
  | node color key left right =>
      exact ⟨valid.1, valid.2.1, by
        intro _
        exact ⟨leftBlack, rightBlack⟩⟩

/-- Core relational invariant for a genuine deletion fixup state.  The focus
    has actual black height `height`; its logical extra black is represented
    by the effective path at `height + 1`.  A red focus is allowed: only its
    blackened form must satisfy the local red-child condition. -/
structure DeleteExtraBlackCore (original : Tree)
    (state : DeleteState) where
  phase : state.phase = .fixup
  originalRB : RBTree original
  currentBST : BST state.whole
  keys : original.keys.Perm (state.deletedKey :: state.whole.keys)
  height : Nat
  focusHeight : BlackHeight state.focus height
  repairedFocusRedChildren :
    RedChildrenBlack (state.focus.recolor .black)
  effectivePath :
    EffectiveRBPath (height + 1) .black state.cursor

/-- Extra-black state that has not crossed a caller-selected boundary.  The
    boundary is a literal cursor suffix, so rotations may change the depth
    above it without losing the identity of the protected outer frames. -/
structure DeleteExtraBlackInvariant (original : Tree)
    (boundary : Cursor) (state : DeleteState)
    extends DeleteExtraBlackCore original state where
  withinBoundary : Cursor.AtOrBelow boundary state.cursor

/-- Ordinary global state obtained when a red focus absorbs the deficit. -/
structure DeleteRestoredInvariant (original : Tree)
    (state : DeleteState) : Prop where
  phase : state.phase = .rootFinalize
  cursorEmpty : state.cursor = []
  originalRB : RBTree original
  restoredRB : RBTree state.focus
  keys : original.keys.Perm (state.deletedKey :: state.focus.keys)

/-- The exact intermediate state after the fixup loop exits.  The mandatory
    final root blackening has not necessarily happened yet. -/
structure DeleteFinalizeInvariant (original : Tree)
    (state : DeleteState) : Prop where
  phase : state.phase = .rootFinalize
  cursorEmpty : state.cursor = []
  originalRB : RBTree original
  currentBST : BST state.focus
  keys : original.keys.Perm (state.deletedKey :: state.focus.keys)
  repairedRedChildren : RedChildrenBlack (state.focus.recolor .black)
  repairedBalanced :
    ∃ height, BlackHeight (state.focus.recolor .black) height

/-- A completed repair after the real `finalizeRoot` edge. -/
structure DeleteDoneInvariant (original : Tree)
    (state : DeleteState) : Prop where
  phase : state.phase = .done
  cursorEmpty : state.cursor = []
  originalRB : RBTree original
  restoredRB : RBTree state.focus
  keys : original.keys.Perm (state.deletedKey :: state.focus.keys)

/-- Phase-indexed invariant for every state in a genuine deletion-repair
    chain.  Only the `done` case requires the final ordinary RB tree. -/
inductive DeleteRepairInvariant (original : Tree) : DeleteState → Prop where
  | fixup {state} :
      Nonempty (DeleteExtraBlackCore original state) →
      DeleteRepairInvariant original state
  | finalize {state} :
      DeleteFinalizeInvariant original state →
      DeleteRepairInvariant original state
  | done {state} :
      DeleteDoneInvariant original state →
      DeleteRepairInvariant original state

theorem DeleteRestoredInvariant.toFinalizeInvariant
    {original : Tree} {state : DeleteState}
    (restored : DeleteRestoredInvariant original state) :
    DeleteFinalizeInvariant original state := by
  have recolorEq :=
    Tree.recolor_black_eq_of_rootColor restored.restoredRB.2
  exact {
    phase := restored.phase
    cursorEmpty := restored.cursorEmpty
    originalRB := restored.originalRB
    currentBST := restored.restoredRB.1.1
    keys := restored.keys
    repairedRedChildren := by
      rw [recolorEq]
      exact restored.restoredRB.1.2.1
    repairedBalanced := by
      rw [recolorEq]
      exact restored.restoredRB.1.2.2 }

/-- Deleting a localized black leaf by the real `eraseNoLeftBlack` rule
    creates exactly one logical black-height deficit at that NIL occurrence. -/
theorem deleteBlackLeaf_initializesExtraBlack
    {original : Tree} {context : Context} {key : Rat}
    {boundary : Cursor}
    (legal : RBTree original)
    (located : context.Locates original
      (.node .black key .nil .nil))
    (within : Cursor.AtOrBelow boundary context.cursor) :
    let before : DeleteState :=
      ⟨key, .node .black key .nil .nil, context.cursor, .search⟩
    let after : DeleteState :=
      ⟨key, .nil, context.cursor, .fixup⟩
    DeleteStep before after ∧
      Nonempty (DeleteExtraBlackInvariant original boundary after) := by
  dsimp
  have step : DeleteStep
      ⟨key, .node .black key .nil .nil, context.cursor, .search⟩
      ⟨key, .nil, context.cursor, .fixup⟩ := by
    simpa using (DeleteStep.eraseNoLeftBlack
      (key := key) (right := Tree.nil) (outer := context.cursor))
  refine ⟨step, ⟨?_⟩⟩
  have originalAsPlug :
      original = context.cursor.plug (.node .black key .nil .nil) := by
    simpa [Context.plug] using located.1
  have pluggedRB :
      RBTree (context.cursor.plug (.node .black key .nil .nil)) := by
    rw [← originalAsPlug]
    exact legal
  have currentBST : BST (context.cursor.plug (.nil : Tree)) := by
    apply Cursor.FitsAt.replaceBST located.2 pluggedRB.1.1
    · trivial
    · simp [Fits, Tree.keys]
  have localKeys :
      (Tree.node .black key .nil .nil).keys.Perm
        (key :: (Tree.nil : Tree).keys) := by
    exact List.Perm.refl [key]
  have keys : original.keys.Perm
      (key :: (context.cursor.plug (.nil : Tree)).keys) := by
    rw [originalAsPlug]
    exact Cursor.plug_insertKey_perm localKeys
  have path : EffectiveRBPath (0 + 1) .black context.cursor := by
    simpa [Tree.rootColor] using
      (EffectiveRBPath.of_plug
        (cursor := context.cursor)
        (focus := Tree.node .black key .nil .nil)
        (height := 1)
        (BlackHeight.black BlackHeight.nil BlackHeight.nil) pluggedRB)
  exact
    { toDeleteExtraBlackCore :=
        { phase := rfl
          originalRB := legal
          currentBST := by simpa [DeleteState.whole] using currentBST
          keys := by simpa [DeleteState.whole] using keys
          height := 0
          focusHeight := BlackHeight.nil
          repairedFocusRedChildren := trivial
          effectivePath := path }
      withinBoundary := within }

/-- The genuine red-sibling-left rotation preserves the same extra-black
    focus while replacing the nearest path frame by the two exact frames
    produced by CLRS case 1. -/
theorem DeleteExtraBlackCore.redSiblingLeft
    {original : Tree} {key parentKey siblingKey : Rat}
    {focus siblingLeft siblingRight : Tree} {outer : Cursor}
    (invariant : DeleteExtraBlackCore original
      ⟨key, focus,
        Frame.left .black parentKey
          (.node .red siblingKey siblingLeft siblingRight) :: outer,
        .fixup⟩)
    (focusBlack : focus.rootColor = .black) :
    DeleteBoundaryTransition .redSiblingLeft
        ⟨key, focus,
          Frame.left .black parentKey
            (.node .red siblingKey siblingLeft siblingRight) :: outer,
          .fixup⟩
        ⟨key, focus,
          Frame.left .red parentKey siblingLeft ::
          Frame.left .black siblingKey siblingRight :: outer,
          .fixup⟩ ∧
      Nonempty (DeleteExtraBlackCore original
        ⟨key, focus,
          Frame.left .red parentKey siblingLeft ::
          Frame.left .black siblingKey siblingRight :: outer,
          .fixup⟩) := by
  refine ⟨.redSiblingLeft focusBlack, ?_⟩
  rcases invariant with
    ⟨phase, originalRB, currentBST, keys, height, focusHeight,
      repairedFocusRedChildren, effectivePath⟩
  cases effectivePath with
  | left siblingLocal siblingHeight redParent outerPath =>
      cases siblingHeight with
      | red leftHeight rightHeight =>
          have oldWholeBST : BST
              (Cursor.plug outer
                (.node .black parentKey focus
                  (.node .red siblingKey siblingLeft siblingRight))) := by
            simpa [DeleteState.whole, Cursor.plug, Frame.left, Frame.plug]
              using currentBST
          have oldLocalBST : BST
              (.node .black parentKey focus
                (.node .red siblingKey siblingLeft siblingRight)) :=
            Cursor.bst_focus oldWholeBST
          have rotatedBST : BST
              (.node .red siblingKey
                (.node .black parentKey focus siblingLeft)
                siblingRight) :=
            left_preservesBST oldLocalBST
          have newLocalBST : BST
              (.node .black siblingKey
                (.node .red parentKey focus siblingLeft)
                siblingRight) := by
            simpa [BST, Tree.keys] using rotatedBST
          have localSame :
              (Tree.node .black parentKey focus
                  (.node .red siblingKey siblingLeft siblingRight)).SameKeys
                (.node .black siblingKey
                  (.node .red parentKey focus siblingLeft)
                  siblingRight) := by
            simpa [Tree.SameKeys, Tree.keys] using
              (left_sameKeys .black .red parentKey siblingKey
                focus siblingLeft siblingRight)
          have newWholeBST : BST
              (Cursor.plug outer
                (.node .black siblingKey
                  (.node .red parentKey focus siblingLeft)
                  siblingRight)) :=
            Cursor.replaceBST oldWholeBST newLocalBST localSame
          have localPermutation :
              (Tree.node .black siblingKey
                  (.node .red parentKey focus siblingLeft)
                  siblingRight).keys.Perm
                (Tree.node .black parentKey focus
                  (.node .red siblingKey siblingLeft siblingRight)).keys := by
            simpa only [Tree.keys] using
              (left_permKeys .black .red parentKey siblingKey
                focus siblingLeft siblingRight).symm
          have wholePermutation :
              (Cursor.plug outer
                (.node .black siblingKey
                  (.node .red parentKey focus siblingLeft)
                  siblingRight)).keys.Perm
              (Cursor.plug outer
                (.node .black parentKey focus
                  (.node .red siblingKey siblingLeft siblingRight))).keys :=
            Cursor.plug_permKeys localPermutation
          have oldKeys : original.keys.Perm
              (key :: (Cursor.plug outer
                (.node .black parentKey focus
                  (.node .red siblingKey siblingLeft siblingRight))).keys) := by
            simpa [DeleteState.whole, Cursor.plug, Frame.left, Frame.plug]
              using keys
          have newKeys : original.keys.Perm
              (key :: (Cursor.plug outer
                (.node .black siblingKey
                  (.node .red parentKey focus siblingLeft)
                  siblingRight)).keys) :=
            oldKeys.trans (wholePermutation.cons key).symm
          have siblingChildrenBlack :
              siblingLeft.rootColor = .black ∧
                siblingRight.rootColor = .black :=
            siblingLocal.2.1.2.2 rfl
          have leftLocal : RBLocal siblingLeft :=
            ⟨siblingLocal.1.1, siblingLocal.2.1.1,
              ⟨height + 1, leftHeight⟩⟩
          have rightLocal : RBLocal siblingRight :=
            ⟨siblingLocal.1.2.1, siblingLocal.2.1.2.1,
              ⟨height + 1, rightHeight⟩⟩
          have rotatedOuterPath : EffectiveRBPath (height + 1) .red
              (Frame.left .black siblingKey siblingRight :: outer) := by
            exact .left rightLocal rightHeight
              (by intro impossible; contradiction) (by
                simpa [colorWeight] using outerPath)
          have newEffectivePath : EffectiveRBPath (height + 1) .black
              (Frame.left .red parentKey siblingLeft ::
                Frame.left .black siblingKey siblingRight :: outer) := by
            exact .left leftLocal leftHeight
              (by intro _; exact ⟨rfl, siblingChildrenBlack.1⟩)
              (by simpa [colorWeight] using rotatedOuterPath)
          exact ⟨{
            phase := rfl
            originalRB := originalRB
            currentBST := by
              simpa [DeleteState.whole, Cursor.plug, Frame.left, Frame.plug]
                using newWholeBST
            keys := by
              simpa [DeleteState.whole, Cursor.plug, Frame.left, Frame.plug]
                using newKeys
            height := height
            focusHeight := focusHeight
            repairedFocusRedChildren := repairedFocusRedChildren
            effectivePath := newEffectivePath }⟩

/-- Symmetric genuine red-sibling-right rotation. -/
theorem DeleteExtraBlackCore.redSiblingRight
    {original : Tree} {key parentKey siblingKey : Rat}
    {focus siblingLeft siblingRight : Tree} {outer : Cursor}
    (invariant : DeleteExtraBlackCore original
      ⟨key, focus,
        Frame.right .black parentKey
          (.node .red siblingKey siblingLeft siblingRight) :: outer,
        .fixup⟩)
    (focusBlack : focus.rootColor = .black) :
    DeleteBoundaryTransition .redSiblingRight
        ⟨key, focus,
          Frame.right .black parentKey
            (.node .red siblingKey siblingLeft siblingRight) :: outer,
          .fixup⟩
        ⟨key, focus,
          Frame.right .red parentKey siblingRight ::
          Frame.right .black siblingKey siblingLeft :: outer,
          .fixup⟩ ∧
      Nonempty (DeleteExtraBlackCore original
        ⟨key, focus,
          Frame.right .red parentKey siblingRight ::
          Frame.right .black siblingKey siblingLeft :: outer,
          .fixup⟩) := by
  refine ⟨.redSiblingRight focusBlack, ?_⟩
  rcases invariant with
    ⟨phase, originalRB, currentBST, keys, height, focusHeight,
      repairedFocusRedChildren, effectivePath⟩
  cases effectivePath with
  | right siblingLocal siblingHeight redParent outerPath =>
      cases siblingHeight with
      | red leftHeight rightHeight =>
          have oldWholeBST : BST
              (Cursor.plug outer
                (.node .black parentKey
                  (.node .red siblingKey siblingLeft siblingRight)
                  focus)) := by
            simpa [DeleteState.whole, Cursor.plug, Frame.right, Frame.plug]
              using currentBST
          have oldLocalBST : BST
              (.node .black parentKey
                (.node .red siblingKey siblingLeft siblingRight)
                focus) :=
            Cursor.bst_focus oldWholeBST
          have rotatedBST : BST
              (.node .red siblingKey siblingLeft
                (.node .black parentKey siblingRight focus)) :=
            right_preservesBST oldLocalBST
          have newLocalBST : BST
              (.node .black siblingKey siblingLeft
                (.node .red parentKey siblingRight focus)) := by
            simpa [BST, Tree.keys] using rotatedBST
          have localSame :
              (Tree.node .black parentKey
                  (.node .red siblingKey siblingLeft siblingRight)
                  focus).SameKeys
                (.node .black siblingKey siblingLeft
                  (.node .red parentKey siblingRight focus)) := by
            simpa [Tree.SameKeys, Tree.keys] using
              (right_sameKeys .black .red parentKey siblingKey
                siblingLeft siblingRight focus)
          have newWholeBST : BST
              (Cursor.plug outer
                (.node .black siblingKey siblingLeft
                  (.node .red parentKey siblingRight focus))) :=
            Cursor.replaceBST oldWholeBST newLocalBST localSame
          have localPermutation :
              (Tree.node .black siblingKey siblingLeft
                  (.node .red parentKey siblingRight focus)).keys.Perm
                (Tree.node .black parentKey
                  (.node .red siblingKey siblingLeft siblingRight)
                  focus).keys := by
            simpa only [Tree.keys] using
              (right_permKeys .black .red parentKey siblingKey
                siblingLeft siblingRight focus).symm
          have wholePermutation :
              (Cursor.plug outer
                (.node .black siblingKey siblingLeft
                  (.node .red parentKey siblingRight focus))).keys.Perm
              (Cursor.plug outer
                (.node .black parentKey
                  (.node .red siblingKey siblingLeft siblingRight)
                  focus)).keys :=
            Cursor.plug_permKeys localPermutation
          have oldKeys : original.keys.Perm
              (key :: (Cursor.plug outer
                (.node .black parentKey
                  (.node .red siblingKey siblingLeft siblingRight)
                  focus)).keys) := by
            simpa [DeleteState.whole, Cursor.plug, Frame.right, Frame.plug]
              using keys
          have newKeys : original.keys.Perm
              (key :: (Cursor.plug outer
                (.node .black siblingKey siblingLeft
                  (.node .red parentKey siblingRight focus))).keys) :=
            oldKeys.trans (wholePermutation.cons key).symm
          have siblingChildrenBlack :
              siblingLeft.rootColor = .black ∧
                siblingRight.rootColor = .black :=
            siblingLocal.2.1.2.2 rfl
          have leftLocal : RBLocal siblingLeft :=
            ⟨siblingLocal.1.1, siblingLocal.2.1.1,
              ⟨height + 1, leftHeight⟩⟩
          have rightLocal : RBLocal siblingRight :=
            ⟨siblingLocal.1.2.1, siblingLocal.2.1.2.1,
              ⟨height + 1, rightHeight⟩⟩
          have rotatedOuterPath : EffectiveRBPath (height + 1) .red
              (Frame.right .black siblingKey siblingLeft :: outer) := by
            exact .right leftLocal leftHeight
              (by intro impossible; contradiction) (by
                simpa [colorWeight] using outerPath)
          have newEffectivePath : EffectiveRBPath (height + 1) .black
              (Frame.right .red parentKey siblingRight ::
                Frame.right .black siblingKey siblingLeft :: outer) := by
            exact .right rightLocal rightHeight
              (by intro _; exact ⟨siblingChildrenBlack.2, rfl⟩)
              (by simpa [colorWeight] using rotatedOuterPath)
          exact ⟨{
            phase := rfl
            originalRB := originalRB
            currentBST := by
              simpa [DeleteState.whole, Cursor.plug, Frame.right, Frame.plug]
                using newWholeBST
            keys := by
              simpa [DeleteState.whole, Cursor.plug, Frame.right, Frame.plug]
                using newKeys
            height := height
            focusHeight := focusHeight
            repairedFocusRedChildren := repairedFocusRedChildren
            effectivePath := newEffectivePath }⟩

/-- Boundary-aware red-sibling-left rotation.  If the old one-frame cursor
    was not itself the boundary, the literal outer suffix survives the
    rotation and the two exact replacement frames remain below it. -/
theorem DeleteExtraBlackInvariant.redSiblingLeft
    {original : Tree} {boundary : Cursor}
    {key parentKey siblingKey : Rat}
    {focus siblingLeft siblingRight : Tree} {outer : Cursor}
    (invariant : DeleteExtraBlackInvariant original boundary
      ⟨key, focus,
        Frame.left .black parentKey
          (.node .red siblingKey siblingLeft siblingRight) :: outer,
        .fixup⟩)
    (focusBlack : focus.rootColor = .black) :
    DeleteBoundaryTransition .redSiblingLeft
        ⟨key, focus,
          Frame.left .black parentKey
            (.node .red siblingKey siblingLeft siblingRight) :: outer,
          .fixup⟩
        ⟨key, focus,
          Frame.left .red parentKey siblingLeft ::
          Frame.left .black siblingKey siblingRight :: outer,
          .fixup⟩ ∧
      (Frame.left .black parentKey
          (.node .red siblingKey siblingLeft siblingRight) :: outer =
          boundary ∨
        Nonempty (DeleteExtraBlackInvariant original boundary
          ⟨key, focus,
            Frame.left .red parentKey siblingLeft ::
            Frame.left .black siblingKey siblingRight :: outer,
            .fixup⟩)) := by
  have propagated := invariant.toDeleteExtraBlackCore.redSiblingLeft
    focusBlack
  refine ⟨propagated.1, ?_⟩
  rcases invariant.withinBoundary.pop_or_eq with reached | outerWithin
  · exact Or.inl reached
  · rcases propagated.2 with ⟨core⟩
    have rotatedWithin : Cursor.AtOrBelow boundary
        (Frame.left .black siblingKey siblingRight :: outer) :=
      Cursor.AtOrBelow.cons outerWithin
        (Frame.left .black siblingKey siblingRight)
    have targetWithin : Cursor.AtOrBelow boundary
        (Frame.left .red parentKey siblingLeft ::
          Frame.left .black siblingKey siblingRight :: outer) :=
      Cursor.AtOrBelow.cons rotatedWithin
        (Frame.left .red parentKey siblingLeft)
    exact Or.inr ⟨{
      toDeleteExtraBlackCore := core
      withinBoundary := targetWithin }⟩

/-- Symmetric boundary-aware red-sibling-right rotation. -/
theorem DeleteExtraBlackInvariant.redSiblingRight
    {original : Tree} {boundary : Cursor}
    {key parentKey siblingKey : Rat}
    {focus siblingLeft siblingRight : Tree} {outer : Cursor}
    (invariant : DeleteExtraBlackInvariant original boundary
      ⟨key, focus,
        Frame.right .black parentKey
          (.node .red siblingKey siblingLeft siblingRight) :: outer,
        .fixup⟩)
    (focusBlack : focus.rootColor = .black) :
    DeleteBoundaryTransition .redSiblingRight
        ⟨key, focus,
          Frame.right .black parentKey
            (.node .red siblingKey siblingLeft siblingRight) :: outer,
          .fixup⟩
        ⟨key, focus,
          Frame.right .red parentKey siblingRight ::
          Frame.right .black siblingKey siblingLeft :: outer,
          .fixup⟩ ∧
      (Frame.right .black parentKey
          (.node .red siblingKey siblingLeft siblingRight) :: outer =
          boundary ∨
        Nonempty (DeleteExtraBlackInvariant original boundary
          ⟨key, focus,
            Frame.right .red parentKey siblingRight ::
            Frame.right .black siblingKey siblingLeft :: outer,
            .fixup⟩)) := by
  have propagated := invariant.toDeleteExtraBlackCore.redSiblingRight
    focusBlack
  refine ⟨propagated.1, ?_⟩
  rcases invariant.withinBoundary.pop_or_eq with reached | outerWithin
  · exact Or.inl reached
  · rcases propagated.2 with ⟨core⟩
    have rotatedWithin : Cursor.AtOrBelow boundary
        (Frame.right .black siblingKey siblingLeft :: outer) :=
      Cursor.AtOrBelow.cons outerWithin
        (Frame.right .black siblingKey siblingLeft)
    have targetWithin : Cursor.AtOrBelow boundary
        (Frame.right .red parentKey siblingRight ::
          Frame.right .black siblingKey siblingLeft :: outer) :=
      Cursor.AtOrBelow.cons rotatedWithin
        (Frame.right .red parentKey siblingRight)
    exact Or.inr ⟨{
      toDeleteExtraBlackCore := core
      withinBoundary := targetWithin }⟩

/-- Case 3 on the left rotates the red near nephew into a black sibling with
    a red far nephew.  The deficit remains at the same focus. -/
theorem DeleteExtraBlackCore.nearRedLeft
    {original : Tree} {key parentKey siblingKey nearKey : Rat}
    {focus nearLeft nearRight far : Tree}
    {parentColor : Color} {outer : Cursor}
    (invariant : DeleteExtraBlackCore original
      ⟨key, focus,
        Frame.left parentColor parentKey
          (.node .black siblingKey
            (.node .red nearKey nearLeft nearRight) far) :: outer,
        .fixup⟩)
    (focusBlack : focus.rootColor = .black)
    (farBlack : far.rootColor = .black) :
    DeleteBoundaryTransition .nearRedLeft
        ⟨key, focus,
          Frame.left parentColor parentKey
            (.node .black siblingKey
              (.node .red nearKey nearLeft nearRight) far) :: outer,
          .fixup⟩
        ⟨key, focus,
          Frame.left parentColor parentKey
            (.node .black nearKey nearLeft
              (.node .red siblingKey nearRight far)) :: outer,
          .fixup⟩ ∧
      Nonempty (DeleteExtraBlackCore original
        ⟨key, focus,
          Frame.left parentColor parentKey
            (.node .black nearKey nearLeft
              (.node .red siblingKey nearRight far)) :: outer,
          .fixup⟩) := by
  refine ⟨.nearRedLeft focusBlack farBlack, ?_⟩
  rcases invariant with
    ⟨phase, originalRB, currentBST, keys, height, focusHeight,
      repairedFocusRedChildren, effectivePath⟩
  cases effectivePath with
  | left siblingLocal siblingHeight redParent outerPath =>
      cases siblingHeight with
      | black nearHeight farHeight =>
          cases nearHeight with
          | red nearLeftHeight nearRightHeight =>
              let oldSibling : Tree :=
                .node .black siblingKey
                  (.node .red nearKey nearLeft nearRight) far
              let newSibling : Tree :=
                .node .black nearKey nearLeft
                  (.node .red siblingKey nearRight far)
              have oldWholeBST : BST
                  (Cursor.plug outer
                    (.node parentColor parentKey focus oldSibling)) := by
                simpa [DeleteState.whole, Cursor.plug, Frame.left,
                  Frame.plug, oldSibling] using currentBST
              have oldParentBST : BST
                  (.node parentColor parentKey focus oldSibling) :=
                Cursor.bst_focus oldWholeBST
              have oldSiblingBST : BST oldSibling := oldParentBST.2.1
              have rotatedSiblingBST : BST
                  (.node .red nearKey nearLeft
                    (.node .black siblingKey nearRight far)) := by
                simpa [oldSibling] using
                  (right_preservesBST oldSiblingBST)
              have newSiblingBST : BST newSibling := by
                simpa [newSibling, BST, Tree.keys] using rotatedSiblingBST
              have siblingSame : oldSibling.SameKeys newSibling := by
                simpa [oldSibling, newSibling, Tree.SameKeys, Tree.keys] using
                  (right_sameKeys .black .red siblingKey nearKey
                    nearLeft nearRight far)
              have newParentBST : BST
                  (.node parentColor parentKey focus newSibling) := by
                simpa [Frame.right, Frame.plug] using
                  ((Frame.right parentColor parentKey focus).replaceBST
                    (by simpa [Frame.right, Frame.plug] using oldParentBST)
                    newSiblingBST siblingSame)
              have parentSame :
                  (Tree.node parentColor parentKey focus oldSibling).SameKeys
                    (.node parentColor parentKey focus newSibling) := by
                simpa [Frame.right, Frame.plug] using
                  ((Frame.right parentColor parentKey focus).plug_sameKeys
                    siblingSame)
              have newWholeBST : BST
                  (Cursor.plug outer
                    (.node parentColor parentKey focus newSibling)) :=
                Cursor.replaceBST oldWholeBST newParentBST parentSame
              have siblingPermutation :
                  newSibling.keys.Perm oldSibling.keys := by
                simpa only [oldSibling, newSibling, Tree.keys] using
                  (right_permKeys .black .red siblingKey nearKey
                    nearLeft nearRight far).symm
              have parentPermutation :
                  (Tree.node parentColor parentKey focus newSibling).keys.Perm
                    (Tree.node parentColor parentKey focus oldSibling).keys := by
                simpa [Frame.right, Frame.plug] using
                  (Frame.plug_permKeys
                    (frame := Frame.right parentColor parentKey focus)
                    siblingPermutation)
              have wholePermutation :
                  (Cursor.plug outer
                    (.node parentColor parentKey focus newSibling)).keys.Perm
                  (Cursor.plug outer
                    (.node parentColor parentKey focus oldSibling)).keys :=
                Cursor.plug_permKeys parentPermutation
              have oldKeys : original.keys.Perm
                  (key :: (Cursor.plug outer
                    (.node parentColor parentKey focus oldSibling)).keys) := by
                simpa [DeleteState.whole, Cursor.plug, Frame.left,
                  Frame.plug, oldSibling] using keys
              have newKeys : original.keys.Perm
                  (key :: (Cursor.plug outer
                    (.node parentColor parentKey focus newSibling)).keys) :=
                oldKeys.trans (wholePermutation.cons key).symm
              have nearRedChildren := siblingLocal.2.1.1
              have nearChildrenBlack :
                  nearLeft.rootColor = .black ∧
                    nearRight.rootColor = .black :=
                nearRedChildren.2.2 rfl
              have nearLeftLocal : RBLocal nearLeft :=
                ⟨siblingLocal.1.1.1, nearRedChildren.1,
                  ⟨height, nearLeftHeight⟩⟩
              have nearRightLocal : RBLocal nearRight :=
                ⟨siblingLocal.1.1.2.1, nearRedChildren.2.1,
                  ⟨height, nearRightHeight⟩⟩
              have farLocal : RBLocal far :=
                ⟨siblingLocal.1.2.1, siblingLocal.2.1.2.1,
                  ⟨height, farHeight⟩⟩
              have redRightLocal : RBLocal
                  (.node .red siblingKey nearRight far) := by
                exact ⟨by
                    simpa [newSibling, BST] using newSiblingBST.2.1,
                  ⟨nearRightLocal.2.1, farLocal.2.1, by
                    intro _
                    exact ⟨nearChildrenBlack.2, farBlack⟩⟩,
                  ⟨height, BlackHeight.red nearRightHeight farHeight⟩⟩
              have newSiblingHeight : BlackHeight newSibling (height + 1) := by
                exact BlackHeight.black nearLeftHeight
                  (BlackHeight.red nearRightHeight farHeight)
              have newSiblingLocal : RBLocal newSibling :=
                ⟨newSiblingBST,
                  ⟨nearLeftLocal.2.1, redRightLocal.2.1, by
                    intro impossible; contradiction⟩,
                  ⟨height + 1, newSiblingHeight⟩⟩
              have newEffectivePath : EffectiveRBPath (height + 1) .black
                  (Frame.left parentColor parentKey newSibling :: outer) :=
                .left newSiblingLocal newSiblingHeight
                  (by
                    intro parentRed
                    exact ⟨(redParent parentRed).1, rfl⟩)
                  outerPath
              exact ⟨{
                phase := rfl
                originalRB := originalRB
                currentBST := by
                  simpa [DeleteState.whole, Cursor.plug, Frame.left,
                    Frame.plug, newSibling] using newWholeBST
                keys := by
                  simpa [DeleteState.whole, Cursor.plug, Frame.left,
                    Frame.plug, newSibling] using newKeys
                height := height
                focusHeight := focusHeight
                repairedFocusRedChildren := repairedFocusRedChildren
                effectivePath := by
                  simpa [newSibling] using newEffectivePath }⟩

/-- Symmetric case-3 propagation on the right. -/
theorem DeleteExtraBlackCore.nearRedRight
    {original : Tree} {key parentKey siblingKey nearKey : Rat}
    {focus far nearLeft nearRight : Tree}
    {parentColor : Color} {outer : Cursor}
    (invariant : DeleteExtraBlackCore original
      ⟨key, focus,
        Frame.right parentColor parentKey
          (.node .black siblingKey far
            (.node .red nearKey nearLeft nearRight)) :: outer,
        .fixup⟩)
    (focusBlack : focus.rootColor = .black)
    (farBlack : far.rootColor = .black) :
    DeleteBoundaryTransition .nearRedRight
        ⟨key, focus,
          Frame.right parentColor parentKey
            (.node .black siblingKey far
              (.node .red nearKey nearLeft nearRight)) :: outer,
          .fixup⟩
        ⟨key, focus,
          Frame.right parentColor parentKey
            (.node .black nearKey
              (.node .red siblingKey far nearLeft) nearRight) :: outer,
          .fixup⟩ ∧
      Nonempty (DeleteExtraBlackCore original
        ⟨key, focus,
          Frame.right parentColor parentKey
            (.node .black nearKey
              (.node .red siblingKey far nearLeft) nearRight) :: outer,
          .fixup⟩) := by
  refine ⟨.nearRedRight focusBlack farBlack, ?_⟩
  rcases invariant with
    ⟨phase, originalRB, currentBST, keys, height, focusHeight,
      repairedFocusRedChildren, effectivePath⟩
  cases effectivePath with
  | right siblingLocal siblingHeight redParent outerPath =>
      cases siblingHeight with
      | black farHeight nearHeight =>
          cases nearHeight with
          | red nearLeftHeight nearRightHeight =>
              let oldSibling : Tree :=
                .node .black siblingKey far
                  (.node .red nearKey nearLeft nearRight)
              let newSibling : Tree :=
                .node .black nearKey
                  (.node .red siblingKey far nearLeft) nearRight
              have oldWholeBST : BST
                  (Cursor.plug outer
                    (.node parentColor parentKey oldSibling focus)) := by
                simpa [DeleteState.whole, Cursor.plug, Frame.right,
                  Frame.plug, oldSibling] using currentBST
              have oldParentBST : BST
                  (.node parentColor parentKey oldSibling focus) :=
                Cursor.bst_focus oldWholeBST
              have oldSiblingBST : BST oldSibling := oldParentBST.1
              have rotatedSiblingBST : BST
                  (.node .red nearKey
                    (.node .black siblingKey far nearLeft) nearRight) := by
                simpa [oldSibling] using
                  (left_preservesBST oldSiblingBST)
              have newSiblingBST : BST newSibling := by
                simpa [newSibling, BST, Tree.keys] using rotatedSiblingBST
              have siblingSame : oldSibling.SameKeys newSibling := by
                simpa [oldSibling, newSibling, Tree.SameKeys, Tree.keys] using
                  (left_sameKeys .black .red siblingKey nearKey
                    far nearLeft nearRight)
              have newParentBST : BST
                  (.node parentColor parentKey newSibling focus) := by
                simpa [Frame.left, Frame.plug] using
                  ((Frame.left parentColor parentKey focus).replaceBST
                    (by simpa [Frame.left, Frame.plug] using oldParentBST)
                    newSiblingBST siblingSame)
              have parentSame :
                  (Tree.node parentColor parentKey oldSibling focus).SameKeys
                    (.node parentColor parentKey newSibling focus) := by
                simpa [Frame.left, Frame.plug] using
                  ((Frame.left parentColor parentKey focus).plug_sameKeys
                    siblingSame)
              have newWholeBST : BST
                  (Cursor.plug outer
                    (.node parentColor parentKey newSibling focus)) :=
                Cursor.replaceBST oldWholeBST newParentBST parentSame
              have siblingPermutation :
                  newSibling.keys.Perm oldSibling.keys := by
                simpa only [oldSibling, newSibling, Tree.keys] using
                  (left_permKeys .black .red siblingKey nearKey
                    far nearLeft nearRight).symm
              have parentPermutation :
                  (Tree.node parentColor parentKey newSibling focus).keys.Perm
                    (Tree.node parentColor parentKey oldSibling focus).keys := by
                simpa [Frame.left, Frame.plug] using
                  (Frame.plug_permKeys
                    (frame := Frame.left parentColor parentKey focus)
                    siblingPermutation)
              have wholePermutation :
                  (Cursor.plug outer
                    (.node parentColor parentKey newSibling focus)).keys.Perm
                  (Cursor.plug outer
                    (.node parentColor parentKey oldSibling focus)).keys :=
                Cursor.plug_permKeys parentPermutation
              have oldKeys : original.keys.Perm
                  (key :: (Cursor.plug outer
                    (.node parentColor parentKey oldSibling focus)).keys) := by
                simpa [DeleteState.whole, Cursor.plug, Frame.right,
                  Frame.plug, oldSibling] using keys
              have newKeys : original.keys.Perm
                  (key :: (Cursor.plug outer
                    (.node parentColor parentKey newSibling focus)).keys) :=
                oldKeys.trans (wholePermutation.cons key).symm
              have nearRedChildren := siblingLocal.2.1.2.1
              have nearChildrenBlack :
                  nearLeft.rootColor = .black ∧
                    nearRight.rootColor = .black :=
                nearRedChildren.2.2 rfl
              have farLocal : RBLocal far :=
                ⟨siblingLocal.1.1, siblingLocal.2.1.1,
                  ⟨height, farHeight⟩⟩
              have nearLeftLocal : RBLocal nearLeft :=
                ⟨siblingLocal.1.2.1.1, nearRedChildren.1,
                  ⟨height, nearLeftHeight⟩⟩
              have nearRightLocal : RBLocal nearRight :=
                ⟨siblingLocal.1.2.1.2.1, nearRedChildren.2.1,
                  ⟨height, nearRightHeight⟩⟩
              have redLeftLocal : RBLocal
                  (.node .red siblingKey far nearLeft) := by
                exact ⟨by
                    simpa [newSibling, BST] using newSiblingBST.1,
                  ⟨farLocal.2.1, nearLeftLocal.2.1, by
                    intro _
                    exact ⟨farBlack, nearChildrenBlack.1⟩⟩,
                  ⟨height, BlackHeight.red farHeight nearLeftHeight⟩⟩
              have newSiblingHeight : BlackHeight newSibling (height + 1) := by
                exact BlackHeight.black
                  (BlackHeight.red farHeight nearLeftHeight) nearRightHeight
              have newSiblingLocal : RBLocal newSibling :=
                ⟨newSiblingBST,
                  ⟨redLeftLocal.2.1, nearRightLocal.2.1, by
                    intro impossible; contradiction⟩,
                  ⟨height + 1, newSiblingHeight⟩⟩
              have newEffectivePath : EffectiveRBPath (height + 1) .black
                  (Frame.right parentColor parentKey newSibling :: outer) :=
                .right newSiblingLocal newSiblingHeight
                  (by
                    intro parentRed
                    exact ⟨rfl, (redParent parentRed).2⟩)
                  outerPath
              exact ⟨{
                phase := rfl
                originalRB := originalRB
                currentBST := by
                  simpa [DeleteState.whole, Cursor.plug, Frame.right,
                    Frame.plug, newSibling] using newWholeBST
                keys := by
                  simpa [DeleteState.whole, Cursor.plug, Frame.right,
                    Frame.plug, newSibling] using newKeys
                height := height
                focusHeight := focusHeight
                repairedFocusRedChildren := repairedFocusRedChildren
                effectivePath := by
                  simpa [newSibling] using newEffectivePath }⟩

/-- Boundary-aware case-3 propagation on the left. -/
theorem DeleteExtraBlackInvariant.nearRedLeft
    {original : Tree} {boundary : Cursor}
    {key parentKey siblingKey nearKey : Rat}
    {focus nearLeft nearRight far : Tree}
    {parentColor : Color} {outer : Cursor}
    (invariant : DeleteExtraBlackInvariant original boundary
      ⟨key, focus,
        Frame.left parentColor parentKey
          (.node .black siblingKey
            (.node .red nearKey nearLeft nearRight) far) :: outer,
        .fixup⟩)
    (focusBlack : focus.rootColor = .black)
    (farBlack : far.rootColor = .black) :
    DeleteBoundaryTransition .nearRedLeft
        ⟨key, focus,
          Frame.left parentColor parentKey
            (.node .black siblingKey
              (.node .red nearKey nearLeft nearRight) far) :: outer,
          .fixup⟩
        ⟨key, focus,
          Frame.left parentColor parentKey
            (.node .black nearKey nearLeft
              (.node .red siblingKey nearRight far)) :: outer,
          .fixup⟩ ∧
      (Frame.left parentColor parentKey
          (.node .black siblingKey
            (.node .red nearKey nearLeft nearRight) far) :: outer =
          boundary ∨
        Nonempty (DeleteExtraBlackInvariant original boundary
          ⟨key, focus,
            Frame.left parentColor parentKey
              (.node .black nearKey nearLeft
                (.node .red siblingKey nearRight far)) :: outer,
            .fixup⟩)) := by
  have propagated := invariant.toDeleteExtraBlackCore.nearRedLeft
    focusBlack farBlack
  refine ⟨propagated.1, ?_⟩
  rcases invariant.withinBoundary.pop_or_eq with reached | outerWithin
  · exact Or.inl reached
  · rcases propagated.2 with ⟨core⟩
    exact Or.inr ⟨{
      toDeleteExtraBlackCore := core
      withinBoundary := Cursor.AtOrBelow.cons outerWithin
        (Frame.left parentColor parentKey
          (.node .black nearKey nearLeft
            (.node .red siblingKey nearRight far))) }⟩

/-- Boundary-aware symmetric case-3 propagation. -/
theorem DeleteExtraBlackInvariant.nearRedRight
    {original : Tree} {boundary : Cursor}
    {key parentKey siblingKey nearKey : Rat}
    {focus far nearLeft nearRight : Tree}
    {parentColor : Color} {outer : Cursor}
    (invariant : DeleteExtraBlackInvariant original boundary
      ⟨key, focus,
        Frame.right parentColor parentKey
          (.node .black siblingKey far
            (.node .red nearKey nearLeft nearRight)) :: outer,
        .fixup⟩)
    (focusBlack : focus.rootColor = .black)
    (farBlack : far.rootColor = .black) :
    DeleteBoundaryTransition .nearRedRight
        ⟨key, focus,
          Frame.right parentColor parentKey
            (.node .black siblingKey far
              (.node .red nearKey nearLeft nearRight)) :: outer,
          .fixup⟩
        ⟨key, focus,
          Frame.right parentColor parentKey
            (.node .black nearKey
              (.node .red siblingKey far nearLeft) nearRight) :: outer,
          .fixup⟩ ∧
      (Frame.right parentColor parentKey
          (.node .black siblingKey far
            (.node .red nearKey nearLeft nearRight)) :: outer =
          boundary ∨
        Nonempty (DeleteExtraBlackInvariant original boundary
          ⟨key, focus,
            Frame.right parentColor parentKey
              (.node .black nearKey
                (.node .red siblingKey far nearLeft) nearRight) :: outer,
            .fixup⟩)) := by
  have propagated := invariant.toDeleteExtraBlackCore.nearRedRight
    focusBlack farBlack
  refine ⟨propagated.1, ?_⟩
  rcases invariant.withinBoundary.pop_or_eq with reached | outerWithin
  · exact Or.inl reached
  · rcases propagated.2 with ⟨core⟩
    exact Or.inr ⟨{
      toDeleteExtraBlackCore := core
      withinBoundary := Cursor.AtOrBelow.cons outerWithin
        (Frame.right parentColor parentKey
          (.node .black nearKey
            (.node .red siblingKey far nearLeft) nearRight)) }⟩

/-- Case 4 on the left eliminates the deficit by the exact final rotation and
    reconstructs an ordinary globally valid red-black tree. -/
theorem DeleteExtraBlackCore.farRedLeft
    {original : Tree} {key parentKey siblingKey farKey : Rat}
    {focus near farLeft farRight : Tree}
    {parentColor : Color} {outer : Cursor}
    (invariant : DeleteExtraBlackCore original
      ⟨key, focus,
        Frame.left parentColor parentKey
          (.node .black siblingKey near
            (.node .red farKey farLeft farRight)) :: outer,
        .fixup⟩)
    (focusBlack : focus.rootColor = .black) :
    DeleteBoundaryTransition .farRedLeft
        ⟨key, focus,
          Frame.left parentColor parentKey
            (.node .black siblingKey near
              (.node .red farKey farLeft farRight)) :: outer,
          .fixup⟩
        ⟨key,
          Cursor.plug outer
            (.node parentColor siblingKey
              (.node .black parentKey focus near)
              (.node .black farKey farLeft farRight)),
          [], .rootFinalize⟩ ∧
      DeleteRestoredInvariant original
        ⟨key,
          Cursor.plug outer
            (.node parentColor siblingKey
              (.node .black parentKey focus near)
              (.node .black farKey farLeft farRight)),
          [], .rootFinalize⟩ := by
  refine ⟨.farRedLeft focusBlack, ?_⟩
  rcases invariant with
    ⟨phase, originalRB, currentBST, keys, height, focusHeight,
      repairedFocusRedChildren, effectivePath⟩
  cases effectivePath with
  | left siblingLocal siblingHeight redParent outerPath =>
      cases siblingHeight with
      | black nearHeight farHeight =>
          cases farHeight with
          | red farLeftHeight farRightHeight =>
              let oldLocal : Tree :=
                .node parentColor parentKey focus
                  (.node .black siblingKey near
                    (.node .red farKey farLeft farRight))
              let newLocal : Tree :=
                .node parentColor siblingKey
                  (.node .black parentKey focus near)
                  (.node .black farKey farLeft farRight)
              have oldWholeBST : BST (Cursor.plug outer oldLocal) := by
                simpa [DeleteState.whole, Cursor.plug, Frame.left,
                  Frame.plug, oldLocal] using currentBST
              have oldLocalBST : BST oldLocal :=
                Cursor.bst_focus oldWholeBST
              have rotatedBST : BST
                  (.node .black siblingKey
                    (.node parentColor parentKey focus near)
                    (.node .red farKey farLeft farRight)) := by
                simpa [oldLocal] using (left_preservesBST oldLocalBST)
              have newLocalBST : BST newLocal := by
                simpa [newLocal, BST, Tree.keys] using rotatedBST
              have localSame : oldLocal.SameKeys newLocal := by
                simpa [oldLocal, newLocal, Tree.SameKeys, Tree.keys] using
                  (left_sameKeys parentColor .black parentKey siblingKey
                    focus near (.node .red farKey farLeft farRight))
              have restoredBST : BST (Cursor.plug outer newLocal) :=
                Cursor.replaceBST oldWholeBST newLocalBST localSame
              have localPermutation : newLocal.keys.Perm oldLocal.keys := by
                simpa only [oldLocal, newLocal, Tree.keys] using
                  (left_permKeys parentColor .black parentKey siblingKey
                    focus near
                    (.node .red farKey farLeft farRight)).symm
              have wholePermutation :
                  (Cursor.plug outer newLocal).keys.Perm
                    (Cursor.plug outer oldLocal).keys :=
                Cursor.plug_permKeys localPermutation
              have oldKeys : original.keys.Perm
                  (key :: (Cursor.plug outer oldLocal).keys) := by
                simpa [DeleteState.whole, Cursor.plug, Frame.left,
                  Frame.plug, oldLocal] using keys
              have restoredKeys : original.keys.Perm
                  (key :: (Cursor.plug outer newLocal).keys) :=
                oldKeys.trans (wholePermutation.cons key).symm
              have focusRedChildren : RedChildrenBlack focus := by
                have focusEq :=
                  Tree.recolor_black_eq_of_rootColor focusBlack
                rw [focusEq] at repairedFocusRedChildren
                exact repairedFocusRedChildren
              have nearLocal : RBLocal near :=
                ⟨siblingLocal.1.1, siblingLocal.2.1.1,
                  ⟨height, nearHeight⟩⟩
              have farRedChildren := siblingLocal.2.1.2.1
              have farChildrenBlack :
                  farLeft.rootColor = .black ∧
                    farRight.rootColor = .black :=
                farRedChildren.2.2 rfl
              have leftBlackRedChildren : RedChildrenBlack
                  (.node .black parentKey focus near) :=
                ⟨focusRedChildren, nearLocal.2.1, by
                  intro impossible; contradiction⟩
              have rightBlackRedChildren : RedChildrenBlack
                  (.node .black farKey farLeft farRight) :=
                ⟨farRedChildren.1, farRedChildren.2.1, by
                  intro impossible; contradiction⟩
              have leftBlackHeight : BlackHeight
                  (.node .black parentKey focus near) (height + 1) :=
                .black focusHeight nearHeight
              have rightBlackHeight : BlackHeight
                  (.node .black farKey farLeft farRight) (height + 1) :=
                .black farLeftHeight farRightHeight
              have newLocalRedChildren : RedChildrenBlack newLocal := by
                exact ⟨leftBlackRedChildren, rightBlackRedChildren, by
                  intro _
                  exact ⟨rfl, rfl⟩⟩
              have newLocalHeight : BlackHeight newLocal
                  ((height + 1) + colorWeight parentColor) := by
                cases parentColor with
                | red =>
                    simpa [newLocal, colorWeight] using
                      (BlackHeight.red leftBlackHeight rightBlackHeight)
                | black =>
                    simpa [newLocal, colorWeight] using
                      (BlackHeight.black leftBlackHeight rightBlackHeight)
              have reconstructed := outerPath.plug_redBlack
                (focus := newLocal) (by rfl)
                newLocalRedChildren newLocalHeight
              exact {
                phase := rfl
                cursorEmpty := rfl
                originalRB := originalRB
                restoredRB := ⟨⟨restoredBST, reconstructed.1,
                  reconstructed.2.1⟩, reconstructed.2.2⟩
                keys := by simpa [newLocal] using restoredKeys }

/-- Symmetric case-4 termination on the right. -/
theorem DeleteExtraBlackCore.farRedRight
    {original : Tree} {key parentKey siblingKey farKey : Rat}
    {focus farLeft farRight near : Tree}
    {parentColor : Color} {outer : Cursor}
    (invariant : DeleteExtraBlackCore original
      ⟨key, focus,
        Frame.right parentColor parentKey
          (.node .black siblingKey
            (.node .red farKey farLeft farRight) near) :: outer,
        .fixup⟩)
    (focusBlack : focus.rootColor = .black) :
    DeleteBoundaryTransition .farRedRight
        ⟨key, focus,
          Frame.right parentColor parentKey
            (.node .black siblingKey
              (.node .red farKey farLeft farRight) near) :: outer,
          .fixup⟩
        ⟨key,
          Cursor.plug outer
            (.node parentColor siblingKey
              (.node .black farKey farLeft farRight)
              (.node .black parentKey near focus)),
          [], .rootFinalize⟩ ∧
      DeleteRestoredInvariant original
        ⟨key,
          Cursor.plug outer
            (.node parentColor siblingKey
              (.node .black farKey farLeft farRight)
              (.node .black parentKey near focus)),
          [], .rootFinalize⟩ := by
  refine ⟨.farRedRight focusBlack, ?_⟩
  rcases invariant with
    ⟨phase, originalRB, currentBST, keys, height, focusHeight,
      repairedFocusRedChildren, effectivePath⟩
  cases effectivePath with
  | right siblingLocal siblingHeight redParent outerPath =>
      cases siblingHeight with
      | black farHeight nearHeight =>
          cases farHeight with
          | red farLeftHeight farRightHeight =>
              let oldLocal : Tree :=
                .node parentColor parentKey
                  (.node .black siblingKey
                    (.node .red farKey farLeft farRight) near)
                  focus
              let newLocal : Tree :=
                .node parentColor siblingKey
                  (.node .black farKey farLeft farRight)
                  (.node .black parentKey near focus)
              have oldWholeBST : BST (Cursor.plug outer oldLocal) := by
                simpa [DeleteState.whole, Cursor.plug, Frame.right,
                  Frame.plug, oldLocal] using currentBST
              have oldLocalBST : BST oldLocal :=
                Cursor.bst_focus oldWholeBST
              have rotatedBST : BST
                  (.node .black siblingKey
                    (.node .red farKey farLeft farRight)
                    (.node parentColor parentKey near focus)) := by
                simpa [oldLocal] using (right_preservesBST oldLocalBST)
              have newLocalBST : BST newLocal := by
                simpa [newLocal, BST, Tree.keys] using rotatedBST
              have localSame : oldLocal.SameKeys newLocal := by
                simpa [oldLocal, newLocal, Tree.SameKeys, Tree.keys] using
                  (right_sameKeys parentColor .black parentKey siblingKey
                    (.node .red farKey farLeft farRight) near focus)
              have restoredBST : BST (Cursor.plug outer newLocal) :=
                Cursor.replaceBST oldWholeBST newLocalBST localSame
              have localPermutation : newLocal.keys.Perm oldLocal.keys := by
                simpa only [oldLocal, newLocal, Tree.keys] using
                  (right_permKeys parentColor .black parentKey siblingKey
                    (.node .red farKey farLeft farRight) near focus).symm
              have wholePermutation :
                  (Cursor.plug outer newLocal).keys.Perm
                    (Cursor.plug outer oldLocal).keys :=
                Cursor.plug_permKeys localPermutation
              have oldKeys : original.keys.Perm
                  (key :: (Cursor.plug outer oldLocal).keys) := by
                simpa [DeleteState.whole, Cursor.plug, Frame.right,
                  Frame.plug, oldLocal] using keys
              have restoredKeys : original.keys.Perm
                  (key :: (Cursor.plug outer newLocal).keys) :=
                oldKeys.trans (wholePermutation.cons key).symm
              have focusRedChildren : RedChildrenBlack focus := by
                have focusEq :=
                  Tree.recolor_black_eq_of_rootColor focusBlack
                rw [focusEq] at repairedFocusRedChildren
                exact repairedFocusRedChildren
              have nearLocal : RBLocal near :=
                ⟨siblingLocal.1.2.1, siblingLocal.2.1.2.1,
                  ⟨height, nearHeight⟩⟩
              have farRedChildren := siblingLocal.2.1.1
              have farChildrenBlack :
                  farLeft.rootColor = .black ∧
                    farRight.rootColor = .black :=
                farRedChildren.2.2 rfl
              have leftBlackRedChildren : RedChildrenBlack
                  (.node .black farKey farLeft farRight) :=
                ⟨farRedChildren.1, farRedChildren.2.1, by
                  intro impossible; contradiction⟩
              have rightBlackRedChildren : RedChildrenBlack
                  (.node .black parentKey near focus) :=
                ⟨nearLocal.2.1, focusRedChildren, by
                  intro impossible; contradiction⟩
              have leftBlackHeight : BlackHeight
                  (.node .black farKey farLeft farRight) (height + 1) :=
                .black farLeftHeight farRightHeight
              have rightBlackHeight : BlackHeight
                  (.node .black parentKey near focus) (height + 1) :=
                .black nearHeight focusHeight
              have newLocalRedChildren : RedChildrenBlack newLocal := by
                exact ⟨leftBlackRedChildren, rightBlackRedChildren, by
                  intro _
                  exact ⟨rfl, rfl⟩⟩
              have newLocalHeight : BlackHeight newLocal
                  ((height + 1) + colorWeight parentColor) := by
                cases parentColor with
                | red =>
                    simpa [newLocal, colorWeight] using
                      (BlackHeight.red leftBlackHeight rightBlackHeight)
                | black =>
                    simpa [newLocal, colorWeight] using
                      (BlackHeight.black leftBlackHeight rightBlackHeight)
              have reconstructed := outerPath.plug_redBlack
                (focus := newLocal) (by rfl)
                newLocalRedChildren newLocalHeight
              exact {
                phase := rfl
                cursorEmpty := rfl
                originalRB := originalRB
                restoredRB := ⟨⟨restoredBST, reconstructed.1,
                  reconstructed.2.1⟩, reconstructed.2.2⟩
                keys := by simpa [newLocal] using restoredKeys }

/-- A far-red step may start strictly inside or exactly at the selected local
    boundary; in either case it eliminates the deficit globally. -/
theorem DeleteExtraBlackInvariant.farRedLeft
    {original : Tree} {boundary : Cursor}
    {key parentKey siblingKey farKey : Rat}
    {focus near farLeft farRight : Tree}
    {parentColor : Color} {outer : Cursor}
    (invariant : DeleteExtraBlackInvariant original boundary
      ⟨key, focus,
        Frame.left parentColor parentKey
          (.node .black siblingKey near
            (.node .red farKey farLeft farRight)) :: outer,
        .fixup⟩)
    (focusBlack : focus.rootColor = .black) :
    let after : DeleteState :=
      ⟨key,
        Cursor.plug outer
          (.node parentColor siblingKey
            (.node .black parentKey focus near)
            (.node .black farKey farLeft farRight)),
        [], .rootFinalize⟩
    DeleteBoundaryTransition .farRedLeft
        ⟨key, focus,
          Frame.left parentColor parentKey
            (.node .black siblingKey near
              (.node .red farKey farLeft farRight)) :: outer,
          .fixup⟩ after ∧
      DeleteRestoredInvariant original after := by
  dsimp
  exact invariant.toDeleteExtraBlackCore.farRedLeft focusBlack

/-- Symmetric boundary-aware far-red termination. -/
theorem DeleteExtraBlackInvariant.farRedRight
    {original : Tree} {boundary : Cursor}
    {key parentKey siblingKey farKey : Rat}
    {focus farLeft farRight near : Tree}
    {parentColor : Color} {outer : Cursor}
    (invariant : DeleteExtraBlackInvariant original boundary
      ⟨key, focus,
        Frame.right parentColor parentKey
          (.node .black siblingKey
            (.node .red farKey farLeft farRight) near) :: outer,
        .fixup⟩)
    (focusBlack : focus.rootColor = .black) :
    let after : DeleteState :=
      ⟨key,
        Cursor.plug outer
          (.node parentColor siblingKey
            (.node .black farKey farLeft farRight)
            (.node .black parentKey near focus)),
        [], .rootFinalize⟩
    DeleteBoundaryTransition .farRedRight
        ⟨key, focus,
          Frame.right parentColor parentKey
            (.node .black siblingKey
              (.node .red farKey farLeft farRight) near) :: outer,
          .fixup⟩ after ∧
      DeleteRestoredInvariant original after := by
  dsimp
  exact invariant.toDeleteExtraBlackCore.farRedRight focusBlack

/-- At the global root, CLRS first leaves the fixup loop and only the genuine
    `finalizeRoot` edge performs the mandatory blackening.  The intermediate
    `rootFinalize` state is intentionally not claimed to be an `RBTree`, since
    its root may still be red. -/
theorem DeleteExtraBlackCore.fixupAtRoot
    {original focus : Tree} {key : Rat}
    (invariant : DeleteExtraBlackCore original
      ⟨key, focus, [], .fixup⟩) :
    let finalize : DeleteState :=
      ⟨key, focus, [], .rootFinalize⟩
    let done : DeleteState :=
      ⟨key, focus.recolor .black, [], .done⟩
    DeleteBoundaryTransition .atRoot
        ⟨key, focus, [], .fixup⟩ finalize ∧
      DeleteStep finalize done ∧
      RBTree (focus.recolor .black) ∧
      original.keys.Perm (key :: (focus.recolor .black).keys) := by
  dsimp
  refine ⟨.atRoot, DeleteStep.finalizeRoot, ?_, ?_⟩
  · have focusBST : BST focus := by
      simpa [DeleteState.whole, Cursor.plug] using invariant.currentBST
    exact ⟨⟨BST.recolor focusBST .black,
      invariant.repairedFocusRedChildren,
      blackHeight_recolorBlack_exists
        ⟨invariant.height, invariant.focusHeight⟩⟩,
      recolorBlack_rootColor focus⟩
  · simpa [DeleteState.whole, Cursor.plug, Tree.recolor_keys] using
      invariant.keys

/-- If the boundary-aware invariant reaches the global root, its selected
    boundary is necessarily the empty cursor.  This is stronger than merely
    reaching a nonempty DeleteAux-local boundary. -/
theorem DeleteExtraBlackInvariant.fixupAtRoot
    {original focus : Tree} {boundary : Cursor} {key : Rat}
    (invariant : DeleteExtraBlackInvariant original boundary
      ⟨key, focus, [], .fixup⟩) :
    boundary = [] ∧
      (let finalize : DeleteState :=
        ⟨key, focus, [], .rootFinalize⟩
      let done : DeleteState :=
        ⟨key, focus.recolor .black, [], .done⟩
      DeleteBoundaryTransition .atRoot
          ⟨key, focus, [], .fixup⟩ finalize ∧
        DeleteStep finalize done ∧
        RBTree (focus.recolor .black) ∧
        original.keys.Perm (key :: (focus.recolor .black).keys)) := by
  exact ⟨invariant.withinBoundary.boundary_eq_nil,
    invariant.toDeleteExtraBlackCore.fixupAtRoot⟩

/-- The genuine left-child case-2 step moves the one-unit deficit from the
    focus to its parent.  The returned transition certifies that this is the
    literal CLRS edge, not an abstract balancing relation. -/
theorem DeleteExtraBlackCore.pushBlackLeft
    {original : Tree} {key parentKey : Rat}
    {focus sibling : Tree} {parentColor : Color} {outer : Cursor}
    (invariant : DeleteExtraBlackCore original
      ⟨key, focus,
        Frame.left parentColor parentKey sibling :: outer, .fixup⟩)
    (focusBlack : focus.rootColor = .black)
    (siblingBlack : sibling.rootColor = .black)
    (nearBlack : sibling.left.rootColor = .black)
    (farBlack : sibling.right.rootColor = .black) :
    DeleteBoundaryTransition .pushBlackLeft
        ⟨key, focus,
          Frame.left parentColor parentKey sibling :: outer, .fixup⟩
        ⟨key, .node parentColor parentKey focus (sibling.recolor .red),
          outer, .fixup⟩ ∧
      Nonempty (DeleteExtraBlackCore original
        ⟨key, .node parentColor parentKey focus (sibling.recolor .red),
          outer, .fixup⟩) := by
  refine ⟨.pushBlackLeft focusBlack siblingBlack nearBlack farBlack, ?_⟩
  rcases invariant with
    ⟨phase, originalRB, currentBST, keys, height, focusHeight,
      repairedFocusRedChildren, effectivePath⟩
  cases effectivePath with
  | left siblingLocal siblingHeight redParent outerPath =>
      have oldWholeBST : BST
          (Cursor.plug outer
            (.node parentColor parentKey focus sibling)) := by
        simpa [DeleteState.whole, Cursor.plug, Frame.left, Frame.plug] using
          currentBST
      have oldParentBST : BST
          (.node parentColor parentKey focus sibling) :=
        Cursor.bst_focus oldWholeBST
      have newParentBST : BST
          (.node parentColor parentKey focus (sibling.recolor .red)) := by
        refine ⟨oldParentBST.1, BST.recolor oldParentBST.2.1 .red,
          oldParentBST.2.2.1, ?_⟩
        intro child member
        exact oldParentBST.2.2.2 child
          ((Tree.recolor_sameKeys sibling .red child).mpr member)
      have localSame :
          (Tree.node parentColor parentKey focus sibling).SameKeys
            (.node parentColor parentKey focus (sibling.recolor .red)) := by
        intro memberKey
        simp only [Tree.keys, List.mem_cons, List.mem_append]
        rw [Tree.recolor_sameKeys sibling .red memberKey]
      have newWholeBST : BST
          (Cursor.plug outer
            (.node parentColor parentKey focus (sibling.recolor .red))) :=
        Cursor.replaceBST oldWholeBST newParentBST localSame
      have localPermutation :
          (Tree.node parentColor parentKey focus
              (sibling.recolor .red)).keys.Perm
            (Tree.node parentColor parentKey focus sibling).keys := by
        simpa only [Tree.keys, Tree.recolor_keys] using
          (List.Perm.refl
            (parentKey :: (focus.keys ++ sibling.keys)))
      have wholePermutation :
          (Cursor.plug outer
              (.node parentColor parentKey focus
                (sibling.recolor .red))).keys.Perm
            (Cursor.plug outer
              (.node parentColor parentKey focus sibling)).keys :=
        Cursor.plug_permKeys localPermutation
      have newKeys : original.keys.Perm
          (key :: (Cursor.plug outer
            (.node parentColor parentKey focus
              (sibling.recolor .red))).keys) := by
        have oldKeys : original.keys.Perm
            (key :: (Cursor.plug outer
              (.node parentColor parentKey focus sibling)).keys) := by
          simpa [DeleteState.whole, Cursor.plug, Frame.left, Frame.plug] using
            keys
        exact oldKeys.trans (wholePermutation.cons key).symm
      have focusRedChildren : RedChildrenBlack focus := by
        have focusEq := Tree.recolor_black_eq_of_rootColor focusBlack
        rw [focusEq] at repairedFocusRedChildren
        exact repairedFocusRedChildren
      have siblingRedHeight :
          BlackHeight (sibling.recolor .red) height :=
        BlackHeight.recolorRed_of_blackRoot siblingHeight siblingBlack
      have siblingRedChildren :
          RedChildrenBlack (sibling.recolor .red) :=
        RedChildrenBlack.recolorRed_of_childrenBlack
          siblingLocal.2.1 nearBlack farBlack
      have repairedParentRedChildren :
          RedChildrenBlack
            ((Tree.node parentColor parentKey focus
              (sibling.recolor .red)).recolor .black) := by
        exact ⟨focusRedChildren, siblingRedChildren, by simp⟩
      cases parentColor with
      | red =>
          refine ⟨{
            phase := rfl
            originalRB := originalRB
            currentBST := by
              simpa [DeleteState.whole] using newWholeBST
            keys := by simpa [DeleteState.whole] using newKeys
            height := height
            focusHeight := BlackHeight.red focusHeight siblingRedHeight
            repairedFocusRedChildren := repairedParentRedChildren
            effectivePath := ?_ }⟩
          simpa [colorWeight] using outerPath.blackenFocus
      | black =>
          refine ⟨{
            phase := rfl
            originalRB := originalRB
            currentBST := by
              simpa [DeleteState.whole] using newWholeBST
            keys := by simpa [DeleteState.whole] using newKeys
            height := height + 1
            focusHeight := BlackHeight.black focusHeight siblingRedHeight
            repairedFocusRedChildren := repairedParentRedChildren
            effectivePath := ?_ }⟩
          simpa [colorWeight] using outerPath

/-- Symmetric genuine right-child case-2 propagation. -/
theorem DeleteExtraBlackCore.pushBlackRight
    {original : Tree} {key parentKey : Rat}
    {focus sibling : Tree} {parentColor : Color} {outer : Cursor}
    (invariant : DeleteExtraBlackCore original
      ⟨key, focus,
        Frame.right parentColor parentKey sibling :: outer, .fixup⟩)
    (focusBlack : focus.rootColor = .black)
    (siblingBlack : sibling.rootColor = .black)
    (nearBlack : sibling.right.rootColor = .black)
    (farBlack : sibling.left.rootColor = .black) :
    DeleteBoundaryTransition .pushBlackRight
        ⟨key, focus,
          Frame.right parentColor parentKey sibling :: outer, .fixup⟩
        ⟨key, .node parentColor parentKey (sibling.recolor .red) focus,
          outer, .fixup⟩ ∧
      Nonempty (DeleteExtraBlackCore original
        ⟨key, .node parentColor parentKey (sibling.recolor .red) focus,
          outer, .fixup⟩) := by
  refine ⟨.pushBlackRight focusBlack siblingBlack nearBlack farBlack, ?_⟩
  rcases invariant with
    ⟨phase, originalRB, currentBST, keys, height, focusHeight,
      repairedFocusRedChildren, effectivePath⟩
  cases effectivePath with
  | right siblingLocal siblingHeight redParent outerPath =>
      have oldWholeBST : BST
          (Cursor.plug outer
            (.node parentColor parentKey sibling focus)) := by
        simpa [DeleteState.whole, Cursor.plug, Frame.right, Frame.plug] using
          currentBST
      have oldParentBST : BST
          (.node parentColor parentKey sibling focus) :=
        Cursor.bst_focus oldWholeBST
      have newParentBST : BST
          (.node parentColor parentKey (sibling.recolor .red) focus) := by
        refine ⟨BST.recolor oldParentBST.1 .red, oldParentBST.2.1,
          ?_, oldParentBST.2.2.2⟩
        intro child member
        exact oldParentBST.2.2.1 child
          ((Tree.recolor_sameKeys sibling .red child).mpr member)
      have localSame :
          (Tree.node parentColor parentKey sibling focus).SameKeys
            (.node parentColor parentKey (sibling.recolor .red) focus) := by
        intro memberKey
        simp only [Tree.keys, List.mem_cons, List.mem_append]
        rw [Tree.recolor_sameKeys sibling .red memberKey]
      have newWholeBST : BST
          (Cursor.plug outer
            (.node parentColor parentKey (sibling.recolor .red) focus)) :=
        Cursor.replaceBST oldWholeBST newParentBST localSame
      have localPermutation :
          (Tree.node parentColor parentKey (sibling.recolor .red)
              focus).keys.Perm
            (Tree.node parentColor parentKey sibling focus).keys := by
        simpa only [Tree.keys, Tree.recolor_keys] using
          (List.Perm.refl
            (parentKey :: (sibling.keys ++ focus.keys)))
      have wholePermutation :
          (Cursor.plug outer
              (.node parentColor parentKey (sibling.recolor .red)
                focus)).keys.Perm
            (Cursor.plug outer
              (.node parentColor parentKey sibling focus)).keys :=
        Cursor.plug_permKeys localPermutation
      have newKeys : original.keys.Perm
          (key :: (Cursor.plug outer
            (.node parentColor parentKey (sibling.recolor .red)
              focus)).keys) := by
        have oldKeys : original.keys.Perm
            (key :: (Cursor.plug outer
              (.node parentColor parentKey sibling focus)).keys) := by
          simpa [DeleteState.whole, Cursor.plug, Frame.right, Frame.plug] using
            keys
        exact oldKeys.trans (wholePermutation.cons key).symm
      have focusRedChildren : RedChildrenBlack focus := by
        have focusEq := Tree.recolor_black_eq_of_rootColor focusBlack
        rw [focusEq] at repairedFocusRedChildren
        exact repairedFocusRedChildren
      have siblingRedHeight :
          BlackHeight (sibling.recolor .red) height :=
        BlackHeight.recolorRed_of_blackRoot siblingHeight siblingBlack
      have siblingRedChildren :
          RedChildrenBlack (sibling.recolor .red) :=
        RedChildrenBlack.recolorRed_of_childrenBlack
          siblingLocal.2.1 farBlack nearBlack
      have repairedParentRedChildren :
          RedChildrenBlack
            ((Tree.node parentColor parentKey (sibling.recolor .red)
              focus).recolor .black) := by
        exact ⟨siblingRedChildren, focusRedChildren, by simp⟩
      cases parentColor with
      | red =>
          refine ⟨{
            phase := rfl
            originalRB := originalRB
            currentBST := by
              simpa [DeleteState.whole] using newWholeBST
            keys := by simpa [DeleteState.whole] using newKeys
            height := height
            focusHeight := BlackHeight.red siblingRedHeight focusHeight
            repairedFocusRedChildren := repairedParentRedChildren
            effectivePath := ?_ }⟩
          simpa [colorWeight] using outerPath.blackenFocus
      | black =>
          refine ⟨{
            phase := rfl
            originalRB := originalRB
            currentBST := by
              simpa [DeleteState.whole] using newWholeBST
            keys := by simpa [DeleteState.whole] using newKeys
            height := height + 1
            focusHeight := BlackHeight.black siblingRedHeight focusHeight
            repairedFocusRedChildren := repairedParentRedChildren
            effectivePath := ?_ }⟩
          simpa [colorWeight] using outerPath

/-- Boundary-aware left propagation: the real case-2 edge is available, and
    either its source is exactly the selected boundary or the propagated
    deficit remains below the same literal cursor suffix. -/
theorem DeleteExtraBlackInvariant.pushBlackLeft
    {original : Tree} {boundary : Cursor} {key parentKey : Rat}
    {focus sibling : Tree} {parentColor : Color} {outer : Cursor}
    (invariant : DeleteExtraBlackInvariant original boundary
      ⟨key, focus,
        Frame.left parentColor parentKey sibling :: outer, .fixup⟩)
    (focusBlack : focus.rootColor = .black)
    (siblingBlack : sibling.rootColor = .black)
    (nearBlack : sibling.left.rootColor = .black)
    (farBlack : sibling.right.rootColor = .black) :
    DeleteBoundaryTransition .pushBlackLeft
        ⟨key, focus,
          Frame.left parentColor parentKey sibling :: outer, .fixup⟩
        ⟨key, .node parentColor parentKey focus (sibling.recolor .red),
          outer, .fixup⟩ ∧
      (Frame.left parentColor parentKey sibling :: outer = boundary ∨
        Nonempty (DeleteExtraBlackInvariant original boundary
          ⟨key, .node parentColor parentKey focus (sibling.recolor .red),
            outer, .fixup⟩)) := by
  have propagated := invariant.toDeleteExtraBlackCore.pushBlackLeft
    focusBlack siblingBlack nearBlack farBlack
  refine ⟨propagated.1, ?_⟩
  rcases invariant.withinBoundary.pop_or_eq with reached | stillWithin
  · exact Or.inl reached
  · rcases propagated.2 with ⟨core⟩
    exact Or.inr ⟨{
      toDeleteExtraBlackCore := core
      withinBoundary := stillWithin }⟩

/-- Symmetric boundary-aware right propagation. -/
theorem DeleteExtraBlackInvariant.pushBlackRight
    {original : Tree} {boundary : Cursor} {key parentKey : Rat}
    {focus sibling : Tree} {parentColor : Color} {outer : Cursor}
    (invariant : DeleteExtraBlackInvariant original boundary
      ⟨key, focus,
        Frame.right parentColor parentKey sibling :: outer, .fixup⟩)
    (focusBlack : focus.rootColor = .black)
    (siblingBlack : sibling.rootColor = .black)
    (nearBlack : sibling.right.rootColor = .black)
    (farBlack : sibling.left.rootColor = .black) :
    DeleteBoundaryTransition .pushBlackRight
        ⟨key, focus,
          Frame.right parentColor parentKey sibling :: outer, .fixup⟩
        ⟨key, .node parentColor parentKey (sibling.recolor .red) focus,
          outer, .fixup⟩ ∧
      (Frame.right parentColor parentKey sibling :: outer = boundary ∨
        Nonempty (DeleteExtraBlackInvariant original boundary
          ⟨key, .node parentColor parentKey (sibling.recolor .red) focus,
            outer, .fixup⟩)) := by
  have propagated := invariant.toDeleteExtraBlackCore.pushBlackRight
    focusBlack siblingBlack nearBlack farBlack
  refine ⟨propagated.1, ?_⟩
  rcases invariant.withinBoundary.pop_or_eq with reached | stillWithin
  · exact Or.inl reached
  · rcases propagated.2 with ⟨core⟩
    exact Or.inr ⟨{
      toDeleteExtraBlackCore := core
      withinBoundary := stillWithin }⟩

/-- A genuine `redFocus` edge absorbs the logical extra black.  Reifying the
    effective path then gives an ordinary globally valid red-black tree. -/
theorem DeleteExtraBlackCore.redFocus
    {original : Tree} {key focusKey : Rat} {left right : Tree}
    {frame : Frame} {outer : Cursor}
    (invariant : DeleteExtraBlackCore original
      ⟨key, .node .red focusKey left right,
        frame :: outer, .fixup⟩) :
    DeleteBoundaryTransition .redFocus
        ⟨key, .node .red focusKey left right,
          frame :: outer, .fixup⟩
        ⟨key,
          Cursor.plug (frame :: outer)
            (.node .black focusKey left right),
          [], .rootFinalize⟩ ∧
      DeleteRestoredInvariant original
        ⟨key,
          Cursor.plug (frame :: outer)
            (.node .black focusKey left right),
          [], .rootFinalize⟩ := by
  refine ⟨.redFocus, ?_⟩
  rcases invariant with
    ⟨phase, originalRB, currentBST, keys, height, focusHeight,
      repairedFocusRedChildren, effectivePath⟩
  let redFocus : Tree := .node .red focusKey left right
  let blackFocus : Tree := .node .black focusKey left right
  have focusRed : redFocus.rootColor = .red := rfl
  have blackFocusEq : redFocus.recolor .black = blackFocus := rfl
  have repairedHeight : BlackHeight blackFocus (height + 1) := by
    rw [← blackFocusEq]
    exact blackHeight_recolorBlack_of_redRoot focusRed focusHeight
  have repairedRedChildren : RedChildrenBlack blackFocus := by
    rw [← blackFocusEq]
    exact repairedFocusRedChildren
  have reconstructed := effectivePath.plug_redBlack
    (focus := blackFocus) (recolorBlack_rootColor redFocus)
    repairedRedChildren repairedHeight
  have oldWholeBST : BST (Cursor.plug (frame :: outer) redFocus) := by
    simpa [DeleteState.whole, redFocus] using currentBST
  have redFocusBST : BST redFocus := Cursor.bst_focus oldWholeBST
  have blackFocusBST : BST blackFocus := by
    rw [← blackFocusEq]
    exact BST.recolor redFocusBST .black
  have focusSame : redFocus.SameKeys blackFocus := by
    rw [← blackFocusEq]
    exact Tree.recolor_sameKeys redFocus .black
  have restoredBST : BST (Cursor.plug (frame :: outer) blackFocus) :=
    Cursor.replaceBST oldWholeBST blackFocusBST focusSame
  have focusPermutation : redFocus.keys.Perm blackFocus.keys := by
    rw [← blackFocusEq]
    exact List.Perm.of_eq (Tree.recolor_keys redFocus .black).symm
  have wholePermutation :
      (Cursor.plug (frame :: outer) redFocus).keys.Perm
        (Cursor.plug (frame :: outer) blackFocus).keys :=
    Cursor.plug_permKeys focusPermutation
  have oldKeys : original.keys.Perm
      (key :: (Cursor.plug (frame :: outer) redFocus).keys) := by
    simpa [DeleteState.whole, redFocus] using keys
  have restoredKeys : original.keys.Perm
      (key :: (Cursor.plug (frame :: outer) blackFocus).keys) :=
    oldKeys.trans (wholePermutation.cons key)
  exact {
    phase := rfl
    cursorEmpty := rfl
    originalRB := originalRB
    restoredRB := ⟨⟨restoredBST, reconstructed.1,
      reconstructed.2.1⟩, reconstructed.2.2⟩
    keys := by simpa [blackFocus] using restoredKeys }

/-- The exact three adjacent CLRS edges used by the recursive DeleteAux
    repair on the right: rotate a red sibling, push black through the newly
    exposed black sibling, then let the red parent absorb the deficit. -/
theorem DeleteExtraBlackCore.redSiblingRight_pushBlackRight_redFocus
    {original : Tree} {key parentKey siblingKey : Rat}
    {focus siblingLeft siblingRight : Tree} {outer : Cursor}
    (invariant : DeleteExtraBlackCore original
      ⟨key, focus,
        Frame.right .black parentKey
          (.node .red siblingKey siblingLeft siblingRight) :: outer,
        .fixup⟩)
    (focusBlack : focus.rootColor = .black)
    (nearBlack : siblingRight.right.rootColor = .black)
    (farBlack : siblingRight.left.rootColor = .black) :
    let afterRedSibling : DeleteState :=
      ⟨key, focus,
        Frame.right .red parentKey siblingRight ::
        Frame.right .black siblingKey siblingLeft :: outer,
        .fixup⟩
    let afterPush : DeleteState :=
      ⟨key,
        .node .red parentKey (siblingRight.recolor .red) focus,
        Frame.right .black siblingKey siblingLeft :: outer,
        .fixup⟩
    let restored : DeleteState :=
      ⟨key,
        Cursor.plug (Frame.right .black siblingKey siblingLeft :: outer)
          (.node .black parentKey (siblingRight.recolor .red) focus),
        [], .rootFinalize⟩
    DeleteBoundaryTransition .redSiblingRight
        ⟨key, focus,
          Frame.right .black parentKey
            (.node .red siblingKey siblingLeft siblingRight) :: outer,
          .fixup⟩
        afterRedSibling ∧
      DeleteBoundaryTransition .pushBlackRight afterRedSibling afterPush ∧
      DeleteBoundaryTransition .redFocus afterPush restored ∧
      DeleteRestoredInvariant original restored := by
  dsimp
  have siblingRightBlack : siblingRight.rootColor = .black := by
    cases invariant.effectivePath with
    | right siblingLocal siblingHeight redParent outerPath =>
        exact (siblingLocal.2.1.2.2 rfl).2
  have afterRed := invariant.redSiblingRight focusBlack
  rcases afterRed.2 with ⟨afterRedInvariant⟩
  have afterPush := afterRedInvariant.pushBlackRight focusBlack
    siblingRightBlack nearBlack farBlack
  rcases afterPush.2 with ⟨afterPushInvariant⟩
  have restored := afterPushInvariant.redFocus
  exact ⟨afterRed.1, afterPush.1, restored.1, restored.2⟩

/-- One genuine tagged fixup edge preserves the phase-indexed repair
    invariant.  Propagating cases remain extra-black; terminating cases enter
    the exact `rootFinalize` phase. -/
theorem DeleteExtraBlackCore.boundaryStep
    {original : Tree} {rule : DeleteBoundaryRule}
    {before after : DeleteState}
    (invariant : DeleteExtraBlackCore original before)
    (transition : DeleteBoundaryTransition rule before after) :
    DeleteRepairInvariant original after := by
  cases transition with
  | atRoot =>
      exact .finalize {
        phase := rfl
        cursorEmpty := rfl
        originalRB := invariant.originalRB
        currentBST := by
          simpa [DeleteState.whole, Cursor.plug] using invariant.currentBST
        keys := by
          simpa [DeleteState.whole, Cursor.plug] using invariant.keys
        repairedRedChildren := invariant.repairedFocusRedChildren
        repairedBalanced := blackHeight_recolorBlack_exists
          ⟨invariant.height, invariant.focusHeight⟩ }
  | redFocus =>
      exact .finalize invariant.redFocus.2.toFinalizeInvariant
  | redSiblingLeft focusBlack =>
      exact .fixup (invariant.redSiblingLeft focusBlack).2
  | redSiblingRight focusBlack =>
      exact .fixup (invariant.redSiblingRight focusBlack).2
  | pushBlackLeft focusBlack siblingBlack nearBlack farBlack =>
      exact .fixup (invariant.pushBlackLeft focusBlack siblingBlack
        nearBlack farBlack).2
  | pushBlackRight focusBlack siblingBlack nearBlack farBlack =>
      exact .fixup (invariant.pushBlackRight focusBlack siblingBlack
        nearBlack farBlack).2
  | nearRedLeft focusBlack farBlack =>
      exact .fixup (invariant.nearRedLeft focusBlack farBlack).2
  | nearRedRight focusBlack farBlack =>
      exact .fixup (invariant.nearRedRight focusBlack farBlack).2
  | farRedLeft focusBlack =>
      exact .finalize
        (invariant.farRedLeft focusBlack).2.toFinalizeInvariant
  | farRedRight focusBlack =>
      exact .finalize
        (invariant.farRedRight focusBlack).2.toFinalizeInvariant

/-- The only genuine step from a checked `rootFinalize` state is the
    mandatory blackening, which produces the completed invariant. -/
theorem DeleteFinalizeInvariant.finalizeRoot
    {original tree : Tree} {key : Rat}
    (invariant : DeleteFinalizeInvariant original
      ⟨key, tree, [], .rootFinalize⟩) :
    DeleteRepairInvariant original
      ⟨key, tree.recolor .black, [], .done⟩ := by
  exact .done {
    phase := rfl
    cursorEmpty := rfl
    originalRB := invariant.originalRB
    restoredRB := ⟨⟨BST.recolor invariant.currentBST .black,
      invariant.repairedRedChildren, invariant.repairedBalanced⟩,
      recolorBlack_rootColor tree⟩
    keys := by
      simpa only [Tree.recolor_keys] using invariant.keys }

/-- Conditional one-step preservation for the repair-only portion of a real
    deletion execution. -/
theorem DeleteRepairInvariant.step
    {original : Tree} {before after : DeleteState}
    (invariant : DeleteRepairInvariant original before)
    (step : DeleteStep before after) :
    DeleteRepairInvariant original after := by
  cases invariant with
  | fixup coreExists =>
      rcases coreExists with ⟨core⟩
      rcases step.toBoundaryTransition_of_fixup core.phase with
        ⟨rule, transition⟩
      exact core.boundaryStep transition
  | finalize finalize =>
      cases step <;> try {cases finalize.phase}
      exact finalize.finalizeRoot
  | done done =>
      exact False.elim (step.before_ne_done done.phase)

/-- Every state selected as the endpoint of an already-given genuine repair
    chain inherits the phase-indexed repair invariant. -/
theorem DeleteChain.lastRepairInvariant
    {original : Tree} {states : List DeleteState}
    (chain : DeleteChain states) {first last : DeleteState}
    (begins : states.head? = some first)
    (ends : states.getLast? = some last)
    (invariant : DeleteRepairInvariant original first) :
    DeleteRepairInvariant original last := by
  induction chain generalizing first last with
  | singleton state =>
      simp only [List.head?_cons, List.getLast?_singleton,
        Option.some.injEq] at begins ends
      subst first
      subst last
      exact invariant
  | cons step chain induction =>
      simp only [List.head?_cons, Option.some.injEq] at begins
      subst first
      apply induction rfl ?_ (invariant.step step)
      simpa only [List.getLast?_cons_cons] using ends

/-- A boundary-aware initial deficit supplies the core invariant required by
    the conditional whole-chain theorem. -/
theorem DeleteChain.lastRepairInvariant_of_extraBlack
    {original : Tree} {boundary : Cursor} {states : List DeleteState}
    (chain : DeleteChain states) {first last : DeleteState}
    (begins : states.head? = some first)
    (ends : states.getLast? = some last)
    (invariant : DeleteExtraBlackInvariant original boundary first) :
    DeleteRepairInvariant original last := by
  exact chain.lastRepairInvariant begins ends
    (.fixup ⟨invariant.toDeleteExtraBlackCore⟩)

theorem DeleteFinalizeInvariant.toRestored_of_rootBlack
    {original : Tree} {state : DeleteState}
    (invariant : DeleteFinalizeInvariant original state)
    (rootBlack : state.focus.rootColor = .black) :
    DeleteRestoredInvariant original state := by
  have recolorEq := Tree.recolor_black_eq_of_rootColor rootBlack
  have redChildren : RedChildrenBlack state.focus := by
    have repaired := invariant.repairedRedChildren
    rw [recolorEq] at repaired
    exact repaired
  have balanced : ∃ height, BlackHeight state.focus height := by
    have repaired := invariant.repairedBalanced
    rw [recolorEq] at repaired
    exact repaired
  exact {
    phase := invariant.phase
    cursorEmpty := invariant.cursorEmpty
    originalRB := invariant.originalRB
    restoredRB := ⟨⟨invariant.currentBST, redChildren, balanced⟩,
      rootBlack⟩
    keys := invariant.keys }

theorem DeleteRepairInvariant.restored_of_rootFinalize
    {original : Tree} {state : DeleteState}
    (invariant : DeleteRepairInvariant original state)
    (phase : state.phase = .rootFinalize)
    (rootBlack : state.focus.rootColor = .black) :
    DeleteRestoredInvariant original state := by
  cases invariant with
  | fixup coreExists =>
      rcases coreExists with ⟨core⟩
      cases core.phase.symm.trans phase
  | finalize finalize =>
      exact finalize.toRestored_of_rootBlack rootBlack
  | done done =>
      cases done.phase.symm.trans phase

theorem DeleteRepairInvariant.done_of_phase
    {original : Tree} {state : DeleteState}
    (invariant : DeleteRepairInvariant original state)
    (phase : state.phase = .done) :
    DeleteDoneInvariant original state := by
  cases invariant with
  | fixup coreExists =>
      rcases coreExists with ⟨core⟩
      cases core.phase.symm.trans phase
  | finalize finalize =>
      cases finalize.phase.symm.trans phase
  | done done => exact done

/-- Conditional restoration at a black `rootFinalize` endpoint of the given
    chain (the endpoint shape produced by red-focus and far-red termination). -/
theorem DeleteChain.lastRestoredInvariant_of_extraBlack
    {original : Tree} {boundary : Cursor} {states : List DeleteState}
    (chain : DeleteChain states) {first last : DeleteState}
    (begins : states.head? = some first)
    (ends : states.getLast? = some last)
    (invariant : DeleteExtraBlackInvariant original boundary first)
    (phase : last.phase = .rootFinalize)
    (rootBlack : last.focus.rootColor = .black) :
    DeleteRestoredInvariant original last := by
  exact (chain.lastRepairInvariant_of_extraBlack begins ends invariant)
    |>.restored_of_rootFinalize phase rootBlack

/-- Conditional correctness of a `done` endpoint of the already-given real
    chain.  This is not a totality or termination theorem. -/
theorem DeleteChain.lastDoneInvariant_of_extraBlack
    {original : Tree} {boundary : Cursor} {states : List DeleteState}
    (chain : DeleteChain states) {first last : DeleteState}
    (begins : states.head? = some first)
    (ends : states.getLast? = some last)
    (invariant : DeleteExtraBlackInvariant original boundary first)
    (phase : last.phase = .done) :
    DeleteDoneInvariant original last := by
  exact (chain.lastRepairInvariant_of_extraBlack begins ends invariant)
    |>.done_of_phase phase

/-- The mandatory last edge, packaged as a completion beginning in the
    genuine \ootFinalize\ state. -/
def DeleteCompletion.fromRootFinalize (key : Rat) (tree : Tree) :
    DeleteCompletion ⟨key, tree, [], .rootFinalize⟩ :=
  (DeleteCompletion.finished (tree.recolor .black) key).prepend
    DeleteStep.finalizeRoot

def DeleteFinalizeInvariant.completes
    {original : Tree} {state : DeleteState}
    (invariant : DeleteFinalizeInvariant original state) :
    DeleteCompletion state := by
  rcases state with ⟨key, focus, cursor, phase⟩
  have cursorEmpty := invariant.cursorEmpty
  have phaseFinalize := invariant.phase
  change cursor = [] at cursorEmpty
  change phase = .rootFinalize at phaseFinalize
  subst cursor
  subst phase
  exact DeleteCompletion.fromRootFinalize key focus

/-- A red extra-black focus either is already at the global root, or is
    absorbed by the genuine \ixupRed\ edge.  In both cases the real
    \inalizeRoot\ edge follows. -/
private def deleteCompletion_of_redFocus
    {key : Rat} {focus : Tree} {cursor : Cursor}
    (focusRed : focus.rootColor = .red) :
    DeleteCompletion ⟨key, focus, cursor, .fixup⟩ := by
  cases cursor with
  | nil =>
      exact (DeleteCompletion.fromRootFinalize key focus).prepend
        DeleteStep.fixupAtRoot
  | cons frame outer =>
      cases focus with
      | nil => simp [Tree.rootColor] at focusRed
      | node color focusKey left right =>
          cases color with
          | red =>
              exact
                (DeleteCompletion.fromRootFinalize key
                  (Cursor.plug (frame :: outer)
                    (.node .black focusKey left right))).prepend
                  DeleteStep.fixupRed
          | black => simp [Tree.rootColor] at focusRed

/-- Below a red parent, left-side case 2 exposes a red focus and cases 3/4
    finish locally.  No recursive termination call is needed. -/
private noncomputable def DeleteExtraBlackCore.completesRedParentLeft
    {original : Tree} {key parentKey : Rat}
    {focus sibling : Tree} {outer : Cursor}
    (invariant : DeleteExtraBlackCore original
      ⟨key, focus, Frame.left .red parentKey sibling :: outer, .fixup⟩)
    (focusBlack : focus.rootColor = .black) :
    DeleteCompletion
      ⟨key, focus, Frame.left .red parentKey sibling :: outer, .fixup⟩ := by
  have siblingBlack : sibling.rootColor = .black := by
    cases invariant.effectivePath with
    | left _ _ redParent _ => exact (redParent rfl).2
  cases sibling with
  | nil =>
      have pushed := invariant.pushBlackLeft focusBlack rfl rfl rfl
      exact (deleteCompletion_of_redFocus
        (key := key) (focus := Tree.node .red parentKey focus .nil)
        (cursor := outer) rfl).prepend pushed.1.toDeleteStep
  | node siblingColor siblingKey near far =>
      cases siblingColor with
      | red => cases siblingBlack
      | black =>
          cases far with
          | nil =>
              cases near with
              | nil =>
                  have pushed := invariant.pushBlackLeft focusBlack rfl rfl rfl
                  exact (deleteCompletion_of_redFocus
                    (key := key)
                    (focus := Tree.node .red parentKey focus
                      ((Tree.node .black siblingKey .nil .nil).recolor .red))
                    (cursor := outer) rfl).prepend pushed.1.toDeleteStep
              | node nearColor nearKey nearLeft nearRight =>
                  cases nearColor with
                  | red =>
                      have nearStep := invariant.nearRedLeft focusBlack rfl
                      let nearCore := Classical.choice nearStep.2
                      have farStep := nearCore.farRedLeft focusBlack
                      exact (farStep.2.toFinalizeInvariant.completes.prepend
                        farStep.1.toDeleteStep).prepend nearStep.1.toDeleteStep
                  | black =>
                      have pushed := invariant.pushBlackLeft focusBlack rfl rfl rfl
                      exact (deleteCompletion_of_redFocus
                        (key := key)
                        (focus := Tree.node .red parentKey focus
                          ((Tree.node .black siblingKey
                            (Tree.node .black nearKey nearLeft nearRight)
                            .nil).recolor .red))
                        (cursor := outer) rfl).prepend pushed.1.toDeleteStep
          | node farColor farKey farLeft farRight =>
              cases farColor with
              | red =>
                  have farStep := invariant.farRedLeft focusBlack
                  exact farStep.2.toFinalizeInvariant.completes.prepend
                    farStep.1.toDeleteStep
              | black =>
                  cases near with
                  | nil =>
                      have pushed := invariant.pushBlackLeft focusBlack rfl rfl rfl
                      exact (deleteCompletion_of_redFocus
                        (key := key)
                        (focus := Tree.node .red parentKey focus
                          ((Tree.node .black siblingKey .nil
                            (Tree.node .black farKey farLeft farRight)).recolor .red))
                        (cursor := outer) rfl).prepend pushed.1.toDeleteStep
                  | node nearColor nearKey nearLeft nearRight =>
                      cases nearColor with
                      | red =>
                          have nearStep := invariant.nearRedLeft focusBlack rfl
                          let nearCore := Classical.choice nearStep.2
                          have farStep := nearCore.farRedLeft focusBlack
                          exact (farStep.2.toFinalizeInvariant.completes.prepend
                            farStep.1.toDeleteStep).prepend
                              nearStep.1.toDeleteStep
                      | black =>
                          have pushed := invariant.pushBlackLeft focusBlack rfl rfl rfl
                          exact (deleteCompletion_of_redFocus
                            (key := key)
                            (focus := Tree.node .red parentKey focus
                              ((Tree.node .black siblingKey
                                (Tree.node .black nearKey nearLeft nearRight)
                                (Tree.node .black farKey farLeft farRight)).recolor .red))
                            (cursor := outer) rfl).prepend
                              pushed.1.toDeleteStep

/-- Symmetric bounded completion below a red parent. -/
private noncomputable def DeleteExtraBlackCore.completesRedParentRight
    {original : Tree} {key parentKey : Rat}
    {focus sibling : Tree} {outer : Cursor}
    (invariant : DeleteExtraBlackCore original
      ⟨key, focus, Frame.right .red parentKey sibling :: outer, .fixup⟩)
    (focusBlack : focus.rootColor = .black) :
    DeleteCompletion
      ⟨key, focus, Frame.right .red parentKey sibling :: outer, .fixup⟩ := by
  have siblingBlack : sibling.rootColor = .black := by
    cases invariant.effectivePath with
    | right _ _ redParent _ => exact (redParent rfl).1
  cases sibling with
  | nil =>
      have pushed := invariant.pushBlackRight focusBlack rfl rfl rfl
      exact (deleteCompletion_of_redFocus
        (key := key) (focus := Tree.node .red parentKey .nil focus)
        (cursor := outer) rfl).prepend pushed.1.toDeleteStep
  | node siblingColor siblingKey far near =>
      cases siblingColor with
      | red => cases siblingBlack
      | black =>
          cases far with
          | nil =>
              cases near with
              | nil =>
                  have pushed := invariant.pushBlackRight focusBlack rfl rfl rfl
                  exact (deleteCompletion_of_redFocus
                    (key := key)
                    (focus := Tree.node .red parentKey
                      ((Tree.node .black siblingKey .nil .nil).recolor .red)
                      focus)
                    (cursor := outer) rfl).prepend pushed.1.toDeleteStep
              | node nearColor nearKey nearLeft nearRight =>
                  cases nearColor with
                  | red =>
                      have nearStep := invariant.nearRedRight focusBlack rfl
                      let nearCore := Classical.choice nearStep.2
                      have farStep := nearCore.farRedRight focusBlack
                      exact (farStep.2.toFinalizeInvariant.completes.prepend
                        farStep.1.toDeleteStep).prepend nearStep.1.toDeleteStep
                  | black =>
                      have pushed := invariant.pushBlackRight focusBlack rfl rfl rfl
                      exact (deleteCompletion_of_redFocus
                        (key := key)
                        (focus := Tree.node .red parentKey
                          ((Tree.node .black siblingKey .nil
                            (Tree.node .black nearKey nearLeft nearRight)).recolor .red)
                          focus)
                        (cursor := outer) rfl).prepend pushed.1.toDeleteStep
          | node farColor farKey farLeft farRight =>
              cases farColor with
              | red =>
                  have farStep := invariant.farRedRight focusBlack
                  exact farStep.2.toFinalizeInvariant.completes.prepend
                    farStep.1.toDeleteStep
              | black =>
                  cases near with
                  | nil =>
                      have pushed := invariant.pushBlackRight focusBlack rfl rfl rfl
                      exact (deleteCompletion_of_redFocus
                        (key := key)
                        (focus := Tree.node .red parentKey
                          ((Tree.node .black siblingKey
                            (Tree.node .black farKey farLeft farRight)
                            .nil).recolor .red) focus)
                        (cursor := outer) rfl).prepend pushed.1.toDeleteStep
                  | node nearColor nearKey nearLeft nearRight =>
                      cases nearColor with
                      | red =>
                          have nearStep := invariant.nearRedRight focusBlack rfl
                          let nearCore := Classical.choice nearStep.2
                          have farStep := nearCore.farRedRight focusBlack
                          exact (farStep.2.toFinalizeInvariant.completes.prepend
                            farStep.1.toDeleteStep).prepend
                              nearStep.1.toDeleteStep
                      | black =>
                          have pushed := invariant.pushBlackRight focusBlack rfl rfl rfl
                          exact (deleteCompletion_of_redFocus
                            (key := key)
                            (focus := Tree.node .red parentKey
                              ((Tree.node .black siblingKey
                                (Tree.node .black farKey farLeft farRight)
                                (Tree.node .black nearKey nearLeft nearRight)).recolor .red)
                              focus)
                            (cursor := outer) rfl).prepend
                              pushed.1.toDeleteStep

/-- Totality of the repair-only machine.  Recursive propagation is measured
    by cursor depth.  Red-sibling and near-red steps are consumed as bounded
    local prefixes before any recursive call; the only recursive edge is a
    case-2 push through a black parent, which removes one cursor frame. -/
noncomputable def DeleteExtraBlackCore.completeFixup
    {original : Tree} {key : Rat} {focus : Tree} {cursor : Cursor}
    (invariant : DeleteExtraBlackCore original
      ⟨key, focus, cursor, .fixup⟩) :
    DeleteCompletion ⟨key, focus, cursor, .fixup⟩ := by
  cases cursor with
  | nil =>
      exact (DeleteCompletion.fromRootFinalize key focus).prepend
        DeleteStep.fixupAtRoot
  | cons frame outer =>
      by_cases focusRed : focus.rootColor = .red
      · exact deleteCompletion_of_redFocus focusRed
      · have focusBlack : focus.rootColor = .black := by
          cases colorEq : focus.rootColor <;> simp_all
        cases frame with
        | mk side parentColor parentKey sibling =>
            cases side with
            | left =>
                cases parentColor with
                | red => exact invariant.completesRedParentLeft focusBlack
                | black =>
                    cases sibling with
                    | nil =>
                        have pushed := invariant.pushBlackLeft
                          focusBlack rfl rfl rfl
                        let afterCore := Classical.choice pushed.2
                        exact afterCore.completeFixup.prepend
                          pushed.1.toDeleteStep
                    | node siblingColor siblingKey near far =>
                        cases siblingColor with
                        | red =>
                            have rotated := invariant.redSiblingLeft focusBlack
                            let rotatedCore := Classical.choice rotated.2
                            exact (rotatedCore.completesRedParentLeft
                              focusBlack).prepend rotated.1.toDeleteStep
                        | black =>
                            cases far with
                            | nil =>
                                cases near with
                                | nil =>
                                    have pushed := invariant.pushBlackLeft
                                      focusBlack rfl rfl rfl
                                    let afterCore := Classical.choice pushed.2
                                    exact afterCore.completeFixup.prepend
                                      pushed.1.toDeleteStep
                                | node nearColor nearKey nearLeft nearRight =>
                                    cases nearColor with
                                    | red =>
                                        have nearStep := invariant.nearRedLeft
                                          focusBlack rfl
                                        let nearCore := Classical.choice nearStep.2
                                        have farStep := nearCore.farRedLeft
                                          focusBlack
                                        exact
                                          (farStep.2.toFinalizeInvariant.completes.prepend
                                            farStep.1.toDeleteStep).prepend
                                              nearStep.1.toDeleteStep
                                    | black =>
                                        have pushed := invariant.pushBlackLeft
                                          focusBlack rfl rfl rfl
                                        let afterCore := Classical.choice pushed.2
                                        exact afterCore.completeFixup.prepend
                                          pushed.1.toDeleteStep
                            | node farColor farKey farLeft farRight =>
                                cases farColor with
                                | red =>
                                    have farStep := invariant.farRedLeft
                                      focusBlack
                                    exact
                                      farStep.2.toFinalizeInvariant.completes.prepend
                                        farStep.1.toDeleteStep
                                | black =>
                                    cases near with
                                    | nil =>
                                        have pushed := invariant.pushBlackLeft
                                          focusBlack rfl rfl rfl
                                        let afterCore := Classical.choice pushed.2
                                        exact afterCore.completeFixup.prepend
                                          pushed.1.toDeleteStep
                                    | node nearColor nearKey nearLeft nearRight =>
                                        cases nearColor with
                                        | red =>
                                            have nearStep := invariant.nearRedLeft
                                              focusBlack rfl
                                            let nearCore :=
                                              Classical.choice nearStep.2
                                            have farStep := nearCore.farRedLeft
                                              focusBlack
                                            exact
                                              (farStep.2.toFinalizeInvariant.completes.prepend
                                                farStep.1.toDeleteStep).prepend
                                                  nearStep.1.toDeleteStep
                                        | black =>
                                            have pushed := invariant.pushBlackLeft
                                              focusBlack rfl rfl rfl
                                            let afterCore :=
                                              Classical.choice pushed.2
                                            exact afterCore.completeFixup.prepend
                                              pushed.1.toDeleteStep
            | right =>
                cases parentColor with
                | red => exact invariant.completesRedParentRight focusBlack
                | black =>
                    cases sibling with
                    | nil =>
                        have pushed := invariant.pushBlackRight
                          focusBlack rfl rfl rfl
                        let afterCore := Classical.choice pushed.2
                        exact afterCore.completeFixup.prepend
                          pushed.1.toDeleteStep
                    | node siblingColor siblingKey far near =>
                        cases siblingColor with
                        | red =>
                            have rotated := invariant.redSiblingRight focusBlack
                            let rotatedCore := Classical.choice rotated.2
                            exact (rotatedCore.completesRedParentRight
                              focusBlack).prepend rotated.1.toDeleteStep
                        | black =>
                            cases far with
                            | nil =>
                                cases near with
                                | nil =>
                                    have pushed := invariant.pushBlackRight
                                      focusBlack rfl rfl rfl
                                    let afterCore := Classical.choice pushed.2
                                    exact afterCore.completeFixup.prepend
                                      pushed.1.toDeleteStep
                                | node nearColor nearKey nearLeft nearRight =>
                                    cases nearColor with
                                    | red =>
                                        have nearStep := invariant.nearRedRight
                                          focusBlack rfl
                                        let nearCore := Classical.choice nearStep.2
                                        have farStep := nearCore.farRedRight
                                          focusBlack
                                        exact
                                          (farStep.2.toFinalizeInvariant.completes.prepend
                                            farStep.1.toDeleteStep).prepend
                                              nearStep.1.toDeleteStep
                                    | black =>
                                        have pushed := invariant.pushBlackRight
                                          focusBlack rfl rfl rfl
                                        let afterCore := Classical.choice pushed.2
                                        exact afterCore.completeFixup.prepend
                                          pushed.1.toDeleteStep
                            | node farColor farKey farLeft farRight =>
                                cases farColor with
                                | red =>
                                    have farStep := invariant.farRedRight
                                      focusBlack
                                    exact
                                      farStep.2.toFinalizeInvariant.completes.prepend
                                        farStep.1.toDeleteStep
                                | black =>
                                    cases near with
                                    | nil =>
                                        have pushed := invariant.pushBlackRight
                                          focusBlack rfl rfl rfl
                                        let afterCore := Classical.choice pushed.2
                                        exact afterCore.completeFixup.prepend
                                          pushed.1.toDeleteStep
                                    | node nearColor nearKey nearLeft nearRight =>
                                        cases nearColor with
                                        | red =>
                                            have nearStep := invariant.nearRedRight
                                              focusBlack rfl
                                            let nearCore :=
                                              Classical.choice nearStep.2
                                            have farStep := nearCore.farRedRight
                                              focusBlack
                                            exact
                                              (farStep.2.toFinalizeInvariant.completes.prepend
                                                farStep.1.toDeleteStep).prepend
                                                  nearStep.1.toDeleteStep
                                        | black =>
                                            have pushed := invariant.pushBlackRight
                                              focusBlack rfl rfl rfl
                                            let afterCore :=
                                              Classical.choice pushed.2
                                            exact afterCore.completeFixup.prepend
                                              pushed.1.toDeleteStep
termination_by cursor.length
decreasing_by all_goals simp_all

/-- Phase-polymorphic wrapper around the well-founded fixup construction. -/
noncomputable def DeleteExtraBlackCore.completes
    {original : Tree} {state : DeleteState}
    (invariant : DeleteExtraBlackCore original state) :
    DeleteCompletion state := by
  rcases state with ⟨key, focus, cursor, phase⟩
  have phaseFixup := invariant.phase
  change phase = .fixup at phaseFixup
  subst phase
  exact invariant.completeFixup

/-- A boundary-aware deficit has a finite completion because its core
    invariant supplies every fact used by the real CLRS branch scheduler. -/
noncomputable def DeleteExtraBlackInvariant.completes
    {original : Tree} {boundary : Cursor} {state : DeleteState}
    (invariant : DeleteExtraBlackInvariant original boundary state) :
    DeleteCompletion state :=
  invariant.toDeleteExtraBlackCore.completes

/-- Combining constructive completion with the existing conditional chain
    theorem yields the ordinary done-state invariant. -/
theorem DeleteExtraBlackInvariant.completionDoneInvariant
    {original : Tree} {boundary : Cursor} {state : DeleteState}
    (invariant : DeleteExtraBlackInvariant original boundary state) :
    let completion := invariant.completes
    DeleteDoneInvariant original
      (DeleteState.finished completion.after state.deletedKey) := by
  dsimp only
  let completion := invariant.completes
  exact completion.chain.lastDoneInvariant_of_extraBlack
    rfl completion.ends invariant rfl

/-- Explicit existence form: every edge of the returned finite list is a
    genuine DeleteStep, and its endpoint is the genuine done state. -/
theorem DeleteExtraBlackInvariant.existsCompletion
    {original : Tree} {boundary : Cursor} {state : DeleteState}
    (invariant : DeleteExtraBlackInvariant original boundary state) :
    ∃ completion : DeleteCompletion state,
      DeleteDoneInvariant original
        (DeleteState.finished completion.after state.deletedKey) := by
  exact ⟨invariant.completes, invariant.completionDoneInvariant⟩

/-- Fully exposed trace-level totality and correctness for repair states.
    This theorem starts after the initial deletion has already established
    the relational extra-black invariant. -/
theorem DeleteExtraBlackInvariant.existsChainToDone
    {original : Tree} {boundary : Cursor} {state : DeleteState}
    (invariant : DeleteExtraBlackInvariant original boundary state) :
    ∃ (after : Tree) (tail : List DeleteState),
      DeleteChain (state :: tail) ∧
      (state :: tail).getLast? =
        some (DeleteState.finished after state.deletedKey) ∧
      RBTree after ∧
      BST after ∧
      original.keys.Perm (state.deletedKey :: after.keys) := by
  let completion := invariant.completes
  have done : DeleteDoneInvariant original
      (DeleteState.finished completion.after state.deletedKey) :=
    invariant.completionDoneInvariant
  exact ⟨completion.after, completion.tail, completion.chain,
    completion.ends, done.restoredRB, done.restoredRB.1.1, done.keys⟩


/-- Specialized totality/correctness for the third maximal-node case.  The
    returned trace contains the real eraseNoLeftBlack edge followed by the
    already-proved terminating fixup execution. -/
theorem delete_located_blackLeaf_complete
    {original : Tree} {context : Context} {boundary : Cursor} {key : Rat}
    (legal : RBTree original)
    (located : context.Locates original
      (.node .black key .nil .nil))
    (within : Cursor.AtOrBelow boundary context.cursor) :
    ∃ (after : Tree) (trace : DeleteTrace original key after)
      (searchStates fixupStates : List DeleteState),
      trace.states =
        searchStates ++
          ⟨key, .node .black key .nil .nil, context.cursor, .search⟩ ::
          ⟨key, .nil, context.cursor, .fixup⟩ :: fixupStates ∧
      Nonempty (DeleteExtraBlackInvariant original boundary
        ⟨key, .nil, context.cursor, .fixup⟩) ∧
      RBTree after ∧ BST after ∧
      original.keys.Perm (key :: after.keys) := by
  have originalEq := located.1
  subst original
  have initialized :=
    deleteBlackLeaf_initializesExtraBlack legal located within
  let initialInvariant := Classical.choice initialized.2
  let fixupCompletion := initialInvariant.completes
  let searchState : DeleteState :=
    ⟨key, .node .black key .nil .nil, context.cursor, .search⟩
  let deficitState : DeleteState :=
    ⟨key, .nil, context.cursor, .fixup⟩
  let localCompletion : DeleteCompletion searchState :=
    fixupCompletion.prepend initialized.1
  have keyFits : context.interval.Contains key :=
    located.fits key (by simp [Tree.keys])
  rcases Cursor.FitsAt.prependDeleteSearch_decomposition
      located.2 keyFits localCompletion with
    ⟨globalCompletion, globalAfter, searchStates, statesEq⟩
  have localAfter : localCompletion.after = fixupCompletion.after := by
    simp [localCompletion, DeleteCompletion.prepend]
  have afterEq : globalCompletion.after = fixupCompletion.after :=
    globalAfter.trans localAfter
  have done : DeleteDoneInvariant
      (context.plug (.node .black key .nil .nil))
      (DeleteState.finished fixupCompletion.after key) := by
    simpa [deficitState] using initialInvariant.completionDoneInvariant
  let rawTrace := globalCompletion.toTrace
  let trace : DeleteTrace (context.plug (.node .black key .nil .nil)) key
      globalCompletion.after := by
    simpa [rawTrace, DeleteCompletion.toTrace, DeleteState.start,
      Context.plug, located.1] using rawTrace
  refine ⟨globalCompletion.after, trace, searchStates,
    fixupCompletion.tail, ?_, ⟨initialInvariant⟩, ?_, ?_, ?_⟩
  · have localTail : localCompletion.tail =
        deficitState :: fixupCompletion.tail := rfl
    rw [localTail] at statesEq
    change rawTrace.states = _
    simpa [rawTrace, DeleteCompletion.toTrace, searchState,
      deficitState, DeleteState.start, Context.plug, located.1] using statesEq
  · rw [afterEq]
    exact done.restoredRB
  · rw [afterEq]
    exact done.restoredRB.1.1
  · rw [afterEq]
    exact done.keys

/-- The first maximal-node case, packaged with the same endpoint facts as
    the extra-black case. -/
theorem delete_located_redLeaf_complete_correct
    {original : Tree} {context : Context} {key : Rat}
    (legal : RBTree original)
    (located : context.Locates original
      (.node .red key .nil .nil)) :
    Nonempty (DeleteTrace original key (context.plug .nil)) ∧
      RBTree (context.plug .nil) ∧
      BST (context.plug .nil) ∧
      original.keys.Perm (key :: (context.plug .nil).keys) := by
  have originalAsPlug : original =
      context.cursor.plug (.node .red key .nil .nil) := by
    simpa [Context.plug] using located.1
  have pluggedRB : RBTree
      (context.cursor.plug (.node .red key .nil .nil)) := by
    rw [← originalAsPlug]
    exact legal
  have path : EffectiveRBPath 0 .red context.cursor :=
    EffectiveRBPath.of_plug
      (BlackHeight.red BlackHeight.nil BlackHeight.nil) pluggedRB
  have rebuiltBST : BST (context.cursor.plug (.nil : Tree)) := by
    apply Cursor.FitsAt.replaceBST located.2 pluggedRB.1.1
    · trivial
    · simp [Fits, Tree.keys]
  have rebuiltRedBlack := path.blackenFocus.plug_redBlack
    (focus := Tree.nil) rfl (by trivial) BlackHeight.nil
  have rebuiltRB : RBTree (context.cursor.plug (.nil : Tree)) :=
    ⟨⟨rebuiltBST, rebuiltRedBlack.1, rebuiltRedBlack.2.1⟩,
      rebuiltRedBlack.2.2⟩
  have localKeys :
      (Tree.node .red key .nil .nil).keys.Perm
        (key :: (Tree.nil : Tree).keys) := by
    exact List.Perm.refl [key]
  have keys := Cursor.plug_insertKey_perm
    (cursor := context.cursor) localKeys
  refine ⟨delete_located_redLeaf legal located, ?_, ?_, ?_⟩
  · simpa [Context.plug] using rebuiltRB
  · simpa [Context.plug] using rebuiltBST
  · rw [originalAsPlug]
    simpa [Context.plug] using keys

/-- The second maximal-node case: the red sole child absorbs the deleted
    black node's color through the genuine edFocus exit. -/
theorem delete_located_black_with_redLeft_complete_correct
    {original : Tree} {context : Context} {key childKey : Rat}
    (legal : RBTree original)
    (located : context.Locates original
      (.node .black key (.node .red childKey .nil .nil) .nil))
    (nonroot : context.cursor ≠ []) :
    Nonempty (DeleteTrace original key
      (context.plug (.node .black childKey .nil .nil))) ∧
      RBTree (context.plug (.node .black childKey .nil .nil)) ∧
      BST (context.plug (.node .black childKey .nil .nil)) ∧
      original.keys.Perm
        (key :: (context.plug
          (.node .black childKey .nil .nil)).keys) := by
  let beforeFocus :=
    Tree.node .black key (.node .red childKey .nil .nil) .nil
  let afterFocus := Tree.node .black childKey .nil .nil
  have originalAsPlug : original = context.cursor.plug beforeFocus := by
    simpa [beforeFocus, Context.plug] using located.1
  have pluggedRB : RBTree (context.cursor.plug beforeFocus) := by
    rw [← originalAsPlug]
    exact legal
  have beforeHeight : BlackHeight beforeFocus 1 :=
    BlackHeight.black
      (BlackHeight.red BlackHeight.nil BlackHeight.nil)
      BlackHeight.nil
  have path : EffectiveRBPath 1 .black context.cursor :=
    EffectiveRBPath.of_plug beforeHeight pluggedRB
  have childFits : context.interval.Contains childKey :=
    located.fits childKey (by simp [Tree.keys])
  have afterFits : Fits context.interval afterFocus := by
    simpa [afterFocus, Fits, Tree.keys] using childFits
  have rebuiltBST : BST (context.cursor.plug afterFocus) := by
    apply Cursor.FitsAt.replaceBST located.2 pluggedRB.1.1
    · simp [afterFocus, BST, Tree.keys]
    · exact afterFits
  have afterHeight : BlackHeight afterFocus 1 :=
    BlackHeight.black BlackHeight.nil BlackHeight.nil
  have rebuiltRedBlack := path.plug_redBlack
    (focus := afterFocus) rfl (by simp [afterFocus, RedChildrenBlack])
      afterHeight
  have rebuiltRB : RBTree (context.cursor.plug afterFocus) :=
    ⟨⟨rebuiltBST, rebuiltRedBlack.1, rebuiltRedBlack.2.1⟩,
      rebuiltRedBlack.2.2⟩
  have localKeys : beforeFocus.keys.Perm (key :: afterFocus.keys) := by
    simpa [beforeFocus, afterFocus, Tree.keys] using
      (List.Perm.swap childKey key [])
  have keys := Cursor.plug_insertKey_perm
    (cursor := context.cursor) localKeys
  refine ⟨delete_located_black_with_redLeft legal located nonroot,
    ?_, ?_, ?_⟩
  · simpa [Context.plug, afterFocus] using rebuiltRB
  · simpa [Context.plug, afterFocus] using rebuiltBST
  · rw [originalAsPlug]
    simpa [Context.plug, afterFocus] using keys

/-- A deletion state is still inside a local repair region, or has exited the
    fixup loop into global finalization. -/
def DeleteState.WithinRepairContext
    (context : Context) (state : DeleteState) : Prop :=
  Cursor.AtOrBelow context.cursor state.cursor ∨
  state.phase = .rootFinalize ∨ state.phase = .done

/-- A finite genuine chain either never visits a selected fixup cursor, or
    has a first such source state with a real adjacent fixup edge. -/
theorem DeleteChain.firstFixupAtCursor_or_never
    {states : List DeleteState} (chain : DeleteChain states)
    (target : Cursor)
    (lastNotAtTarget :
      ∀ last, states.getLast? = some last →
        ¬ (last.cursor = target ∧ last.phase = .fixup)) :
    (∀ state ∈ states,
        ¬ (state.cursor = target ∧ state.phase = .fixup)) ∨
      ∃ (rule : DeleteBoundaryRule) (boundary next : DeleteState)
        (beforeStates afterStates : List DeleteState),
        states = beforeStates ++ boundary :: next :: afterStates ∧
        boundary.cursor = target ∧ boundary.phase = .fixup ∧
        (∀ state ∈ beforeStates,
          ¬ (state.cursor = target ∧ state.phase = .fixup)) ∧
        DeleteBoundaryTransition rule boundary next := by
  classical
  induction chain with
  | singleton state =>
      exact Or.inl (by
        intro candidate member
        have candidateEq : candidate = state := by simpa using member
        subst candidate
        exact lastNotAtTarget state (by simp))
  | @cons first second rest step tail induction =>
      by_cases firstAt : first.cursor = target ∧ first.phase = .fixup
      · rcases DeleteStep.toBoundaryTransition_of_fixup step firstAt.2 with
          ⟨rule, transition⟩
        exact Or.inr ⟨rule, first, second, [], rest, by simp,
          firstAt.1, firstAt.2, by simp, transition⟩
      · have tailLastNot :
            ∀ last, (second :: rest).getLast? = some last →
              ¬ (last.cursor = target ∧ last.phase = .fixup) := by
          intro last lastEq
          apply lastNotAtTarget last
          simpa using lastEq
        rcases induction tailLastNot with tailNever |
          ⟨rule, boundary, next, beforeStates, afterStates,
            decomposition, atCursor, atFixup, beforeNever, transition⟩
        · exact Or.inl (by
            intro state member
            rcases List.mem_cons.mp member with rfl | member
            · exact firstAt
            · exact tailNever state member)
        · exact Or.inr
            ⟨rule, boundary, next, first :: beforeStates, afterStates,
              by simp [decomposition], atCursor, atFixup,
              by
                intro state member
                rcases List.mem_cons.mp member with rfl | member
                · exact firstAt
                · exact beforeNever state member,
              transition⟩

/-- The first real adjacent fixup edge whose source is the requested local
    context.  Earlier trace states may contain deeper deficits, but not the
    same local boundary state. -/
structure DeleteDeficitArrival
    {before : Tree} {key : Rat} {after : Tree}
    (trace : DeleteTrace before key after)
    (context : Context) (subtree : Tree) where
  occurrence : DeleteBoundaryOccurrence trace
  atBoundary : AtDeleteBoundary context subtree key occurrence.boundary
  firstAtBoundary :
    ∀ state ∈ occurrence.beforeStates,
      ¬ AtDeleteBoundary context subtree key state


/-- A DeleteAux boundary is engaged only when the real next fixup edge
    consumes its parent frame. A red focus exits without engagement. -/
def DeleteBoundaryRule.ConsumesFrame (rule : DeleteBoundaryRule) : Prop :=
  rule ≠ .atRoot ∧ rule ≠ .redFocus

structure DeleteBoundaryConsumption
    {before : Tree} {key : Rat} {after : Tree}
    (trace : DeleteTrace before key after)
    (context : Context) (subtree : Tree) where
  occurrence : DeleteBoundaryOccurrence trace
  atBoundary : AtDeleteBoundary context subtree key occurrence.boundary
  focusBlack : occurrence.boundary.focus.rootColor = .black
  consumesFrame : occurrence.rule.ConsumesFrame
  firstConsumption :
    ∀ state ∈ occurrence.beforeStates,
      ¬ (state.cursor = context.cursor ∧ state.phase = .fixup ∧
        state.focus.rootColor = .black)
/-- A complete real chain either never has a black deficit at the selected
    cursor, or exposes its first such source and actual adjacent edge. -/
theorem DeleteChain.firstBlackFixupAtCursor_or_never
    {states : List DeleteState} (chain : DeleteChain states)
    (target : Cursor)
    (lastNotAtTarget :
      ∀ last, states.getLast? = some last →
        ¬ (last.cursor = target ∧ last.phase = .fixup ∧
          last.focus.rootColor = .black)) :
    (∀ state ∈ states,
        ¬ (state.cursor = target ∧ state.phase = .fixup ∧
          state.focus.rootColor = .black)) ∨
      ∃ (rule : DeleteBoundaryRule) (boundary next : DeleteState)
        (beforeStates afterStates : List DeleteState),
        states = beforeStates ++ boundary :: next :: afterStates ∧
        boundary.cursor = target ∧ boundary.phase = .fixup ∧
        boundary.focus.rootColor = .black ∧
        (∀ state ∈ beforeStates,
          ¬ (state.cursor = target ∧ state.phase = .fixup ∧
            state.focus.rootColor = .black)) ∧
        DeleteBoundaryTransition rule boundary next := by
  classical
  induction chain with
  | singleton state =>
      exact Or.inl (by
        intro candidate member
        have candidateEq : candidate = state := by simpa using member
        subst candidate
        exact lastNotAtTarget state (by simp))
  | @cons first second rest step tail induction =>
      by_cases firstAt :
          first.cursor = target ∧ first.phase = .fixup ∧
            first.focus.rootColor = .black
      · rcases DeleteStep.toBoundaryTransition_of_fixup step firstAt.2.1 with
          ⟨rule, transition⟩
        exact Or.inr ⟨rule, first, second, [], rest, by simp,
          firstAt.1, firstAt.2.1, firstAt.2.2, by simp, transition⟩
      · have tailLastNot :
            ∀ last, (second :: rest).getLast? = some last →
              ¬ (last.cursor = target ∧ last.phase = .fixup ∧
                last.focus.rootColor = .black) := by
          intro last lastEq
          apply lastNotAtTarget last
          simpa using lastEq
        rcases induction tailLastNot with tailNever |
          ⟨rule, boundary, next, beforeStates, afterStates,
            decomposition, atCursor, atFixup, focusBlack, beforeNever,
            transition⟩
        · exact Or.inl (by
            intro state member
            rcases List.mem_cons.mp member with rfl | member
            · exact firstAt
            · exact tailNever state member)
        · exact Or.inr
            ⟨rule, boundary, next, first :: beforeStates, afterStates,
              by simp [decomposition], atCursor, atFixup, focusBlack,
              by
                intro state member
                rcases List.mem_cons.mp member with rfl | member
                · exact firstAt
                · exact beforeNever state member,
              transition⟩

theorem DeleteBoundaryTransition.consumesFrame_of_black
    {rule : DeleteBoundaryRule} {before after : DeleteState}
    (transition : DeleteBoundaryTransition rule before after)
    (focusBlack : before.focus.rootColor = .black)
    (cursorNonempty : before.cursor ≠ []) :
    rule.ConsumesFrame := by
  cases transition with
  | atRoot => exact False.elim (cursorNonempty rfl)
  | redFocus => cases focusBlack
  | redSiblingLeft => exact ⟨by decide, by decide⟩
  | redSiblingRight => exact ⟨by decide, by decide⟩
  | pushBlackLeft => exact ⟨by decide, by decide⟩
  | pushBlackRight => exact ⟨by decide, by decide⟩
  | nearRedLeft => exact ⟨by decide, by decide⟩
  | nearRedRight => exact ⟨by decide, by decide⟩
  | farRedLeft => exact ⟨by decide, by decide⟩
  | farRedRight => exact ⟨by decide, by decide⟩
/-- Generic cursor arrival still records the first fixup visit, regardless
    of whether that next step consumes the parent frame. -/

theorem DeleteTrace.firstDeficitArrival_or_never
    {before : Tree} {key : Rat} {after : Tree}
    (trace : DeleteTrace before key after) (context : Context) :
    (∀ state ∈ trace.states,
        ¬ (state.cursor = context.cursor ∧ state.phase = .fixup)) ∨
      ∃ deficit, Nonempty
        (DeleteDeficitArrival trace context deficit) := by
  classical
  have lastNotAtTarget :
      ∀ last, trace.states.getLast? = some last →
        ¬ (last.cursor = context.cursor ∧ last.phase = .fixup) := by
    intro last lastEq atTarget
    have lastEqFinished : last = DeleteState.finished after key := by
      have : some last = some (DeleteState.finished after key) :=
        lastEq.symm.trans trace.ends
      exact Option.some.inj this
    subst last
    cases atTarget.2
  rcases trace.chain.firstFixupAtCursor_or_never
      context.cursor lastNotAtTarget with never |
    ⟨rule, boundary, next, beforeStates, afterStates,
      decomposition, atCursor, atFixup, beforeNever, transition⟩
  · exact Or.inl never
  · have boundaryMember : boundary ∈ trace.states := by
      rw [decomposition]
      simp
    have deletedKeyEq : boundary.deletedKey = key :=
      trace.chain.deletedKey_eq_of_mem trace.begins boundaryMember
    let occurrence : DeleteBoundaryOccurrence trace :=
      { rule := rule
        boundary := boundary
        next := next
        beforeStates := beforeStates
        afterStates := afterStates
        decomposition := decomposition
        transition := transition }
    refine Or.inr ⟨boundary.focus, ⟨?_⟩⟩
    exact
      { occurrence := occurrence
        atBoundary := ⟨deletedKeyEq, rfl, atCursor, atFixup⟩
        firstAtBoundary := by
          intro state member atBoundary
          exact beforeNever state member
            ⟨atBoundary.2.2.1, atBoundary.2.2.2⟩ }

/-- Classify the first genuine consumption of a non-root DeleteAux boundary.
    Merely visiting the cursor with red focus is an internal completion. -/
theorem DeleteTrace.firstBoundaryConsumption_or_never
    {before : Tree} {key : Rat} {after : Tree}
    (trace : DeleteTrace before key after) (context : Context)
    (boundaryNonempty : context.cursor ≠ []) :
    (∀ state ∈ trace.states,
        ¬ (state.cursor = context.cursor ∧ state.phase = .fixup ∧
          state.focus.rootColor = .black)) ∨
      ∃ deficit, Nonempty
        (DeleteBoundaryConsumption trace context deficit) := by
  classical
  have lastNotAtTarget :
      ∀ last, trace.states.getLast? = some last →
        ¬ (last.cursor = context.cursor ∧ last.phase = .fixup ∧
          last.focus.rootColor = .black) := by
    intro last lastEq atTarget
    have lastEqFinished : last = DeleteState.finished after key := by
      have : some last = some (DeleteState.finished after key) :=
        lastEq.symm.trans trace.ends
      exact Option.some.inj this
    subst last
    cases atTarget.2.1
  rcases trace.chain.firstBlackFixupAtCursor_or_never
      context.cursor lastNotAtTarget with never |
    ⟨rule, boundary, next, beforeStates, afterStates,
      decomposition, atCursor, atFixup, focusBlack, beforeNever,
      transition⟩
  · exact Or.inl never
  · have boundaryMember : boundary ∈ trace.states := by
      rw [decomposition]
      simp
    have deletedKeyEq : boundary.deletedKey = key :=
      trace.chain.deletedKey_eq_of_mem trace.begins boundaryMember
    let occurrence : DeleteBoundaryOccurrence trace :=
      { rule := rule
        boundary := boundary
        next := next
        beforeStates := beforeStates
        afterStates := afterStates
        decomposition := decomposition
        transition := transition }
    refine Or.inr ⟨boundary.focus, ⟨?_⟩⟩
    exact
      { occurrence := occurrence
        atBoundary := ⟨deletedKeyEq, rfl, atCursor, atFixup⟩
        focusBlack := focusBlack
        consumesFrame :=
          transition.consumesFrame_of_black focusBlack
            (by rw [atCursor]; exact boundaryNonempty)
        firstConsumption := beforeNever }
/-- The black-leaf maximal deletion and the boundary classification use the
    very same complete real trace. -/
theorem delete_located_blackLeaf_boundary_dichotomy
    {original : Tree} {context boundaryContext : Context} {key : Rat}
    (legal : RBTree original)
    (located : context.Locates original
      (.node .black key .nil .nil))
    (within : Cursor.AtOrBelow boundaryContext.cursor context.cursor) :
    ∃ (after : Tree) (trace : DeleteTrace original key after),
      RBTree after ∧ BST after ∧
      original.keys.Perm (key :: after.keys) ∧
      ((∀ state ∈ trace.states,
          ¬ (state.cursor = boundaryContext.cursor ∧
            state.phase = .fixup)) ∨
        ∃ deficit, Nonempty
          (DeleteDeficitArrival trace boundaryContext deficit)) := by
  rcases delete_located_blackLeaf_complete legal located within with
    ⟨after, trace, searchStates, fixupStates, statesEq,
      initial, afterRB, afterBST, keys⟩
  refine ⟨after, trace, afterRB, afterBST, keys, ?_⟩
  exact trace.firstDeficitArrival_or_never boundaryContext

/-- One real deletion of the current greatest key in a nonempty localized
    auxiliary region.  The theorem selects the literal rightmost node, proves
    that no successor search is possible, executes exactly one of the three
    CLRS no-right-child cases, and in the black-leaf case classifies boundary
    arrival on that same trace. -/
theorem delete_maximal_located_subtree
    {whole auxTree : Tree} {context : Context}
    (legal : RBTree whole)
    (located : context.Locates whole auxTree)
    (nonempty : auxTree ≠ .nil)
    (contextNonempty : context.cursor ≠ []) :
    ∃ (terminal : Context) (color : Color) (key : Rat) (left after : Tree)
      (trace : DeleteTrace whole key after),
      terminal.Locates whole (.node color key left .nil) ∧
      (∀ candidate ∈ auxTree.keys, candidate ≤ key) ∧
      RBTree after ∧ BST after ∧
      whole.keys.Perm (key :: after.keys) ∧
      ((color = .red ∧ left = .nil ∧
          after = terminal.plug .nil) ∨
        (color = .black ∧
          ∃ childKey,
            left = .node .red childKey .nil .nil ∧
            after = terminal.plug
              (.node .black childKey .nil .nil)) ∨
        (color = .black ∧ left = .nil ∧
          ((∀ state ∈ trace.states,
              ¬ (state.cursor = context.cursor ∧
                state.phase = .fixup)) ∨
            ∃ deficit, Nonempty
              (DeleteDeficitArrival trace context deficit)))) := by
  have auxBST : BST auxTree := located.localBST legal.1.1
  rcases RedBlackRat.CLRS.Context.Locates.exists_maximal_node
      located auxBST nonempty with
    ⟨terminal, color, key, left, terminalLocated, _deletedMember,
      maximum, terminalWithin⟩
  have terminalLocal : RBLocal (.node color key left .nil) :=
    RedBlackRat.CLRS.Context.Locates.localRB terminalLocated legal
  have terminalNonempty : terminal.cursor ≠ [] := by
    intro terminalEmpty
    have contextEmpty : context.cursor = [] := by
      apply Cursor.AtOrBelow.boundary_eq_nil
      simpa [terminalEmpty] using terminalWithin
    exact contextNonempty contextEmpty
  cases color with
  | red =>
      have leftNil : left = .nil :=
        RedBlackRat.CLRS.RBLocal.no_right_shape terminalLocal
      subst left
      rcases delete_located_redLeaf_complete_correct legal terminalLocated with
        ⟨traceExists, afterRB, afterBST, keys⟩
      let trace := Classical.choice traceExists
      exact ⟨terminal, .red, key, .nil, terminal.plug .nil, trace,
        terminalLocated, maximum, afterRB, afterBST, keys,
        Or.inl ⟨rfl, rfl, rfl⟩⟩
  | black =>
      rcases RedBlackRat.CLRS.RBLocal.no_right_shape terminalLocal with leftNil |
        ⟨childKey, leftRed⟩
      · subst left
        rcases delete_located_blackLeaf_boundary_dichotomy
            legal terminalLocated terminalWithin with
          ⟨after, trace, afterRB, afterBST, keys, boundaryCases⟩
        exact ⟨terminal, .black, key, .nil, after, trace,
          terminalLocated, maximum, afterRB, afterBST, keys,
          Or.inr (Or.inr ⟨rfl, rfl, boundaryCases⟩)⟩
      · subst left
        rcases delete_located_black_with_redLeft_complete_correct
            legal terminalLocated terminalNonempty with
          ⟨traceExists, afterRB, afterBST, keys⟩
        let trace := Classical.choice traceExists
        exact ⟨terminal, .black, key,
          .node .red childKey .nil .nil,
          terminal.plug (.node .black childKey .nil .nil), trace,
          terminalLocated, maximum, afterRB, afterBST, keys,
          Or.inr (Or.inl ⟨rfl, childKey, rfl, rfl⟩)⟩

/-- Locality information needed by the no-arrival half of one DeleteAux
    deletion.  During fixup the selected boundary remains a cursor suffix;
    after loop exit the rebuilt whole literally factors through that cursor. -/
inductive DeleteBoundaryLocality (boundary : Cursor) :
    DeleteState → Prop where
  | fixup {state : DeleteState}
      (phase : state.phase = .fixup)
      (within : Cursor.AtOrBelow boundary state.cursor) :
      DeleteBoundaryLocality boundary state
  | rebuilt {state : DeleteState}
      (phase : state.phase = .rootFinalize ∨ state.phase = .done)
      (cursorEmpty : state.cursor = [])
      (factor : ∃ inside, state.focus = Cursor.plug boundary inside) :
      DeleteBoundaryLocality boundary state

/-- A genuine repair edge that does not consume the selected boundary frame
    preserves exact outer frames, even for redFocus at that cursor. -/
theorem DeleteBoundaryLocality.step
    {boundary : Cursor} {before after : DeleteState}
    (boundaryNonempty : boundary ≠ [])
    (boundaryRootBlack : Cursor.RootBlack boundary)
    (locality : DeleteBoundaryLocality boundary before)
    (notEngaged : ¬ (before.cursor = boundary ∧
      before.phase = .fixup ∧
      before.focus.rootColor = .black))
    (step : DeleteStep before after) :
    DeleteBoundaryLocality boundary after := by
  cases locality with
  | fixup phase within =>
      cases step with
      | descendLeft => cases phase
      | descendRight => cases phase
      | notFound => cases phase
      | eraseNoLeftRed => cases phase
      | eraseNoLeftBlack => cases phase
      | eraseNoRightRed => cases phase
      | eraseNoRightBlack => cases phase
      | seekSuccessor => cases phase
      | successorLeft => cases phase
      | removeSuccessorRed => cases phase
      | removeSuccessorBlack => cases phase
      | fixupAtRoot =>
          have boundaryEmpty := Cursor.AtOrBelow.boundary_eq_nil within
          exact False.elim (boundaryNonempty boundaryEmpty)
      | @fixupRed key focusKey left right frame outer =>
          rcases within with ⟨leading, cursorEq⟩
          change frame :: outer = leading ++ boundary at cursorEq
          exact .rebuilt (Or.inl rfl) rfl ⟨
            Cursor.plug leading
              (.node .black focusKey left right), by
            rw [cursorEq]
            exact Cursor.plug_append leading boundary
              (.node .black focusKey left right)⟩
      | @redSiblingLeft key focus parentKey siblingKey
          siblingLeft siblingRight outer focusBlack =>
          have sourceNe :
              Frame.left .black parentKey
                  (.node .red siblingKey siblingLeft siblingRight) :: outer ≠
                boundary := by
                  intro eq
                  exact notEngaged ⟨eq, rfl, focusBlack⟩
          have outerWithin : Cursor.AtOrBelow boundary outer :=
            (Cursor.AtOrBelow.pop_or_eq within).resolve_left sourceNe
          exact .fixup rfl
            (Cursor.AtOrBelow.cons
              (Cursor.AtOrBelow.cons outerWithin
                (Frame.left .black siblingKey siblingRight))
              (Frame.left .red parentKey siblingLeft))
      | @redSiblingRight key focus parentKey siblingKey
          siblingLeft siblingRight outer focusBlack =>
          have sourceNe :
              Frame.right .black parentKey
                  (.node .red siblingKey siblingLeft siblingRight) :: outer ≠
                boundary := by
                  intro eq
                  exact notEngaged ⟨eq, rfl, focusBlack⟩
          have outerWithin : Cursor.AtOrBelow boundary outer :=
            (Cursor.AtOrBelow.pop_or_eq within).resolve_left sourceNe
          exact .fixup rfl
            (Cursor.AtOrBelow.cons
              (Cursor.AtOrBelow.cons outerWithin
                (Frame.right .black siblingKey siblingLeft))
              (Frame.right .red parentKey siblingRight))
      | @blackSiblingChildrenBlackLeft key focus parentColor parentKey
          sibling outer focusBlack siblingBlack nearBlack farBlack =>
          have sourceNe : Frame.left parentColor parentKey sibling :: outer ≠
              boundary := by
                intro eq
                exact notEngaged ⟨eq, rfl, focusBlack⟩
          exact .fixup rfl ((Cursor.AtOrBelow.pop_or_eq within).resolve_left sourceNe)
      | @blackSiblingChildrenBlackRight key focus parentColor parentKey
          sibling outer focusBlack siblingBlack nearBlack farBlack =>
          have sourceNe : Frame.right parentColor parentKey sibling :: outer ≠
              boundary := by
                intro eq
                exact notEngaged ⟨eq, rfl, focusBlack⟩
          exact .fixup rfl ((Cursor.AtOrBelow.pop_or_eq within).resolve_left sourceNe)
      | @nearRedLeft key focus parentColor parentKey siblingKey nearKey
          nearLeft nearRight far outer focusBlack farBlack =>
          have sourceNe :
              Frame.left parentColor parentKey
                  (.node .black siblingKey
                    (.node .red nearKey nearLeft nearRight) far) :: outer ≠
                boundary := by
                  intro eq
                  exact notEngaged ⟨eq, rfl, focusBlack⟩
          have outerWithin := (Cursor.AtOrBelow.pop_or_eq within).resolve_left sourceNe
          exact .fixup rfl (Cursor.AtOrBelow.cons outerWithin _)
      | @nearRedRight key focus parentColor parentKey siblingKey far nearKey
          nearLeft nearRight outer focusBlack farBlack =>
          have sourceNe :
              Frame.right parentColor parentKey
                  (.node .black siblingKey far
                    (.node .red nearKey nearLeft nearRight)) :: outer ≠
                boundary := by
                  intro eq
                  exact notEngaged ⟨eq, rfl, focusBlack⟩
          have outerWithin := (Cursor.AtOrBelow.pop_or_eq within).resolve_left sourceNe
          exact .fixup rfl (Cursor.AtOrBelow.cons outerWithin _)
      | @farRedLeft key focus parentColor parentKey siblingKey near farKey
          farLeft farRight outer focusBlack =>
          have sourceNe :
              Frame.left parentColor parentKey
                  (.node .black siblingKey near
                    (.node .red farKey farLeft farRight)) :: outer ≠
                boundary := by
                  intro eq
                  exact notEngaged ⟨eq, rfl, focusBlack⟩
          have outerWithin : Cursor.AtOrBelow boundary outer :=
            (Cursor.AtOrBelow.pop_or_eq within).resolve_left sourceNe
          rcases outerWithin with ⟨leading, outerEq⟩
          subst outer
          exact .rebuilt (Or.inl rfl) rfl ⟨
            Cursor.plug leading
              (.node parentColor siblingKey
                (.node .black parentKey focus near)
                (.node .black farKey farLeft farRight)), by
            simp [Cursor.plug_append]⟩
      | @farRedRight key focus parentColor parentKey siblingKey farKey
          farLeft farRight near outer focusBlack =>
          have sourceNe :
              Frame.right parentColor parentKey
                  (.node .black siblingKey
                    (.node .red farKey farLeft farRight) near) :: outer ≠
                boundary := by
                  intro eq
                  exact notEngaged ⟨eq, rfl, focusBlack⟩
          have outerWithin : Cursor.AtOrBelow boundary outer :=
            (Cursor.AtOrBelow.pop_or_eq within).resolve_left sourceNe
          rcases outerWithin with ⟨leading, outerEq⟩
          subst outer
          exact .rebuilt (Or.inl rfl) rfl ⟨
            Cursor.plug leading
              (.node parentColor siblingKey
                (.node .black farKey farLeft farRight)
                (.node .black parentKey near focus)), by
            simp [Cursor.plug_append]⟩
      | finalizeRoot => cases phase
  | rebuilt phase cursorEmpty factor =>
      rcases phase with finalize | done
      · cases step with
        | descendLeft => cases finalize
        | descendRight => cases finalize
        | notFound => cases finalize
        | eraseNoLeftRed => cases finalize
        | eraseNoLeftBlack => cases finalize
        | eraseNoRightRed => cases finalize
        | eraseNoRightBlack => cases finalize
        | seekSuccessor => cases finalize
        | successorLeft => cases finalize
        | removeSuccessorRed => cases finalize
        | removeSuccessorBlack => cases finalize
        | fixupAtRoot => cases finalize
        | fixupRed => cases finalize
        | redSiblingLeft => cases finalize
        | redSiblingRight => cases finalize
        | blackSiblingChildrenBlackLeft => cases finalize
        | blackSiblingChildrenBlackRight => cases finalize
        | nearRedLeft => cases finalize
        | nearRedRight => cases finalize
        | farRedLeft => cases finalize
        | farRedRight => cases finalize
        | @finalizeRoot key tree =>
            rcases factor with ⟨inside, factorEq⟩
            change tree = Cursor.plug boundary inside at factorEq
            have treeBlack : tree.rootColor = .black := by
              rw [factorEq]
              apply boundaryRootBlack.plug
              intro impossible
              exact (boundaryNonempty impossible).elim
            have recolorEq : tree.recolor .black = tree :=
              Tree.recolor_black_eq_of_rootColor treeBlack
            exact .rebuilt (Or.inr rfl) rfl
              ⟨inside, by
                change tree.recolor .black = Cursor.plug boundary inside
                rw [recolorEq]
                exact factorEq⟩
      · exact False.elim (step.before_ne_done done)

/-- Exact boundary locality propagates through a genuine chain with no
    black-focus boundary engagement. Red-focus visits are permitted. -/
theorem DeleteChain.lastBoundaryLocality
    {boundary : Cursor} {states : List DeleteState}
    (chain : DeleteChain states) {first last : DeleteState}
    (begins : states.head? = some first)
    (ends : states.getLast? = some last)
    (boundaryNonempty : boundary ≠ [])
    (boundaryRootBlack : Cursor.RootBlack boundary)
    (initial : DeleteBoundaryLocality boundary first)
    (neverAtBoundary :
      ∀ state ∈ states,
        ¬ (state.cursor = boundary ∧ state.phase = .fixup ∧
          state.focus.rootColor = .black)) :
    DeleteBoundaryLocality boundary last := by
  induction chain generalizing first last with
  | singleton state =>
      simp only [List.head?_cons, List.getLast?_singleton,
        Option.some.injEq] at begins ends
      subst first
      subst last
      exact initial
  | @cons chainFirst second rest step tailChain induction =>
      simp only [List.head?_cons, Option.some.injEq] at begins
      subst first
      have sourceNotEngaged :
          ¬ (chainFirst.cursor = boundary ∧ chainFirst.phase = .fixup ∧
            chainFirst.focus.rootColor = .black) :=
        neverAtBoundary chainFirst (by simp)
      have nextLocality : DeleteBoundaryLocality boundary second :=
        initial.step boundaryNonempty boundaryRootBlack
          sourceNotEngaged step
      have tailNever :
          ∀ state ∈ second :: rest,
            ¬ (state.cursor = boundary ∧ state.phase = .fixup ∧
              state.focus.rootColor = .black) := by
        intro state member
        exact neverAtBoundary state (by simp [member])
      apply induction rfl ?_ nextLocality tailNever
      simpa only [List.getLast?_cons_cons] using ends

/-- No boundary-consuming source occurs anywhere in this repair chain, so
    every genuine intermediate fixup retains the selected cursor suffix. -/
theorem DeleteChain.everyBoundaryLocality
    {boundary : Cursor} {states : List DeleteState}
    (chain : DeleteChain states) {first : DeleteState}
    (begins : states.head? = some first)
    (boundaryNonempty : boundary ≠ [])
    (boundaryRootBlack : Cursor.RootBlack boundary)
    (initial : DeleteBoundaryLocality boundary first)
    (neverAtBoundary :
      ∀ state ∈ states,
        ¬ (state.cursor = boundary ∧ state.phase = .fixup ∧
          state.focus.rootColor = .black)) :
    ∀ state ∈ states, DeleteBoundaryLocality boundary state := by
  induction chain generalizing first with
  | singleton state =>
      simp only [List.head?_cons, Option.some.injEq] at begins
      subst first
      intro candidate member
      have equal : candidate = state := by simpa using member
      subst candidate
      exact initial
  | @cons source next rest step tail induction =>
      simp only [List.head?_cons, Option.some.injEq] at begins
      subst first
      have notEngaged :
          ¬ (source.cursor = boundary ∧ source.phase = .fixup ∧
            source.focus.rootColor = .black) :=
        neverAtBoundary source (by simp)
      have nextLocality : DeleteBoundaryLocality boundary next :=
        initial.step boundaryNonempty boundaryRootBlack notEngaged step
      have tailNever :
          ∀ state ∈ next :: rest,
            ¬ (state.cursor = boundary ∧ state.phase = .fixup ∧
              state.focus.rootColor = .black) := by
        intro state member
        exact neverAtBoundary state (by simp [member])
      intro candidate member
      rcases List.mem_cons.mp member with equal | later
      · subst candidate
        exact initial
      · exact induction rfl nextLocality tailNever candidate later

/-- Until the first black-focus consumption of a selected boundary, genuine
    repair steps preserve locality.  The consuming source is included; no
    claim is made yet about states after its transition. -/
theorem DeleteChain.locality_through_first_consumption
    {boundary : Cursor} {first boundaryState next : DeleteState}
    {leading rest : List DeleteState}
    (chain : DeleteChain
      (first :: leading ++ boundaryState :: next :: rest))
    (boundaryNonempty : boundary ≠ [])
    (boundaryRootBlack : Cursor.RootBlack boundary)
    (initial : DeleteBoundaryLocality boundary first)
    (neverBefore : ∀ state ∈ first :: leading,
      ¬ (state.cursor = boundary ∧ state.phase = .fixup ∧
        state.focus.rootColor = .black)) :
    ∀ state ∈ first :: leading ++ [boundaryState],
      DeleteBoundaryLocality boundary state := by
  induction leading generalizing first with
  | nil =>
      have step : DeleteStep first boundaryState := by
        cases chain with
        | cons step _ => exact step
      have notEngaged := neverBefore first (by simp)
      have atBoundary := initial.step boundaryNonempty
        boundaryRootBlack notEngaged step
      intro state member
      rcases List.mem_cons.mp member with rfl | later
      · exact initial
      · have equal : state = boundaryState := by simpa using later
        subst state
        exact atBoundary
  | cons second remaining induction =>
      have step : DeleteStep first second := by
        cases chain with
        | cons step _ => exact step
      have nextLocal := initial.step boundaryNonempty
        boundaryRootBlack (neverBefore first (by simp)) step
      have tailChain : DeleteChain
          (second :: remaining ++ boundaryState :: next :: rest) :=
        chain.tail
      have tailNever : ∀ state ∈ second :: remaining,
          ¬ (state.cursor = boundary ∧ state.phase = .fixup ∧
            state.focus.rootColor = .black) := by
        intro state member
        exact neverBefore state (by simp [member])
      have tailLocal := induction tailChain nextLocal tailNever
      intro state member
      rcases List.mem_cons.mp member with rfl | later
      · exact initial
      · exact tailLocal state (by simpa using later)

theorem DeleteChain.locality_before_boundary_decomposition
    {boundary : Cursor} {start boundaryState next : DeleteState}
    {tail prior rest : List DeleteState}
    (chain : DeleteChain (start :: tail))
    (decomposition : start :: tail =
      prior ++ boundaryState :: next :: rest)
    (boundaryNonempty : boundary ≠ [])
    (boundaryRootBlack : Cursor.RootBlack boundary)
    (initial : DeleteBoundaryLocality boundary start)
    (neverBefore : ∀ state ∈ prior,
      ¬ (state.cursor = boundary ∧ state.phase = .fixup ∧
        state.focus.rootColor = .black)) :
    ∀ state ∈ prior ++ [boundaryState],
      DeleteBoundaryLocality boundary state := by
  cases prior with
  | nil =>
      have startEq : start = boundaryState :=
        (List.cons.inj decomposition).1
      intro state member
      have stateEq : state = boundaryState := by simpa using member
      subst state
      rw [← startEq]
      exact initial
  | cons first leading =>
      have startEq : start = first :=
        (List.cons.inj decomposition).1
      have tailEq : tail =
          leading ++ boundaryState :: next :: rest :=
        (List.cons.inj decomposition).2
      subst first
      rw [tailEq] at chain
      have firstNever : ∀ state ∈ start :: leading,
          ¬ (state.cursor = boundary ∧ state.phase = .fixup ∧
            state.focus.rootColor = .black) := by
        intro state member
        exact neverBefore state (by simpa using member)
      exact chain.locality_through_first_consumption
        boundaryNonempty boundaryRootBlack initial firstNever

/-- In a no-consumption repair suffix, every fixup state lies at or below
    the literal boundary cursor, including red-focus visits there. -/
theorem DeleteChain.fixupWithin_of_no_boundary
    {boundary : Cursor} {states : List DeleteState}
    (chain : DeleteChain states) {first : DeleteState}
    (begins : states.head? = some first)
    (boundaryNonempty : boundary ≠ [])
    (boundaryRootBlack : Cursor.RootBlack boundary)
    (initial : DeleteBoundaryLocality boundary first)
    (neverAtBoundary :
      ∀ state ∈ states,
        ¬ (state.cursor = boundary ∧ state.phase = .fixup ∧
          state.focus.rootColor = .black)) :
    ∀ state ∈ states, state.phase = .fixup →
      Cursor.AtOrBelow boundary state.cursor := by
  intro state member phase
  have locality := chain.everyBoundaryLocality begins
    boundaryNonempty boundaryRootBlack initial neverAtBoundary
    state member
  cases locality with
  | fixup _ within => exact within
  | rebuilt exited _ _ =>
      rcases exited with finalized | done
      · exact False.elim (by cases phase.symm.trans finalized)
      · exact False.elim (by cases phase.symm.trans done)

/-- In particular, a complete no-consumption repair ends in a tree literally
    obtained by plugging a new internal subtree into the unchanged boundary. -/
theorem DeleteChain.factor_done_of_no_boundary
    {boundary : Cursor} {start : DeleteState} {tail : List DeleteState}
    {after : Tree} {key : Rat}
    (chain : DeleteChain (start :: tail))
    (ends : (start :: tail).getLast? =
      some (DeleteState.finished after key))
    (boundaryNonempty : boundary ≠ [])
    (boundaryRootBlack : Cursor.RootBlack boundary)
    (initial : DeleteBoundaryLocality boundary start)
    (neverAtBoundary :
      ∀ state ∈ start :: tail,
        ¬ (state.cursor = boundary ∧ state.phase = .fixup ∧
          state.focus.rootColor = .black)) :
    ∃ inside, after = Cursor.plug boundary inside := by
  have lastLocality := chain.lastBoundaryLocality rfl ends
    boundaryNonempty boundaryRootBlack initial neverAtBoundary
  cases lastLocality with
  | fixup phase within => cases phase
  | rebuilt phase cursorEmpty factor =>
      rcases factor with ⟨inside, factorEq⟩
      refine ⟨inside, ?_⟩
      simpa [DeleteState.finished] using factorEq

/-- Complete black-leaf progress at a selected non-root boundary. In the
    no-consumption case the same real trace literally keeps every boundary
    frame; otherwise it exposes the first consuming edge of that trace. -/
theorem delete_located_blackLeaf_boundary_progress
    {original : Tree} {context boundaryContext : Context} {key : Rat}
    (legal : RBTree original)
    (located : context.Locates original
      (.node .black key .nil .nil))
    (within : Cursor.AtOrBelow boundaryContext.cursor context.cursor)
    (boundaryNonempty : boundaryContext.cursor ≠ []) :
    ∃ (after : Tree) (trace : DeleteTrace original key after),
      RBTree after ∧ BST after ∧
      original.keys.Perm (key :: after.keys) ∧
      (((∀ state ∈ trace.states,
          ¬ (state.cursor = boundaryContext.cursor ∧
            state.phase = .fixup ∧
            state.focus.rootColor = .black)) ∧
          ∃ remaining,
            after = boundaryContext.plug remaining) ∨
        ∃ deficit, Nonempty
          (DeleteBoundaryConsumption trace boundaryContext deficit)) := by
  rcases delete_located_blackLeaf_complete legal located within with
    ⟨after, trace, searchStates, fixupStates, statesEq,
      initialExists, afterRB, afterBST, keys⟩
  let searchState : DeleteState :=
    ⟨key, .node .black key .nil .nil, context.cursor, .search⟩
  let deficitState : DeleteState :=
    ⟨key, .nil, context.cursor, .fixup⟩
  have boundaryRootBlack : Cursor.RootBlack boundaryContext.cursor := by
    rcases within with ⟨leading, cursorEq⟩
    have originalEq : original =
        Cursor.plug boundaryContext.cursor
          (Cursor.plug leading (.node .black key .nil .nil)) := by
      rw [located.1]
      simp only [Context.plug]
      rw [cursorEq, Cursor.plug_append]
    apply Cursor.rootBlack_of_plug
    rw [← originalEq]
    exact legal.2
  refine ⟨after, trace, afterRB, afterBST, keys, ?_⟩
  rcases trace.firstBoundaryConsumption_or_never boundaryContext boundaryNonempty with never |
    arrival
  · have suffixChain : DeleteChain (deficitState :: fixupStates) := by
      have wholeChain := trace.chain
      rw [statesEq] at wholeChain
      have regroup :
          searchStates ++ searchState :: deficitState :: fixupStates =
            (searchStates ++ [searchState]) ++
              deficitState :: fixupStates := by
        simp [List.append_assoc]
      rw [regroup] at wholeChain
      exact wholeChain.dropPrefix
    have suffixEnds : (deficitState :: fixupStates).getLast? =
        some (DeleteState.finished after key) := by
      have traceEnds := trace.ends
      rw [statesEq] at traceEnds
      simpa [searchState, deficitState] using traceEnds
    have suffixNever :
        ∀ state ∈ deficitState :: fixupStates,
          ¬ (state.cursor = boundaryContext.cursor ∧
            state.phase = .fixup ∧
            state.focus.rootColor = .black) := by
      intro state member
      apply never state
      rw [statesEq]
      simp [searchState, deficitState, member]
    rcases initialExists with ⟨initialInvariant⟩
    have initialLocality : DeleteBoundaryLocality
        boundaryContext.cursor deficitState :=
      .fixup rfl initialInvariant.withinBoundary
    rcases suffixChain.factor_done_of_no_boundary suffixEnds
        boundaryNonempty boundaryRootBlack initialLocality suffixNever with
      ⟨remaining, finalEq⟩
    exact Or.inl ⟨never, remaining, by
      simpa [Context.plug] using finalEq⟩
  · exact Or.inr arrival

/-- For deletion of a localized black leaf, a complete trace with no
    boundary-consuming state has every fixup cursor within that boundary.
    This conclusion applies to any trace witness by step determinism. -/
theorem delete_located_blackLeaf_no_consumption_within
    {original after : Tree} {context boundaryContext : Context}
    {key : Rat}
    (legal : RBTree original)
    (located : context.Locates original
      (.node .black key .nil .nil))
    (within : Cursor.AtOrBelow boundaryContext.cursor context.cursor)
    (boundaryNonempty : boundaryContext.cursor ≠ [])
    (trace : DeleteTrace original key after)
    (never :
      ∀ state ∈ trace.states,
        ¬ (state.cursor = boundaryContext.cursor ∧
          state.phase = .fixup ∧ state.focus.rootColor = .black)) :
    ∀ state ∈ trace.states, state.phase = .fixup →
      Cursor.AtOrBelow boundaryContext.cursor state.cursor := by
  rcases delete_located_blackLeaf_complete legal located within with
    ⟨canonicalAfter, canonical, searchStates, fixupStates,
      statesEq, ⟨initialInvariant⟩, finalRB, finalBST, finalKeys⟩
  have uniqueStates := trace.states_unique canonical
  let searchState : DeleteState :=
    ⟨key, .node .black key .nil .nil, context.cursor, .search⟩
  let deficitState : DeleteState :=
    ⟨key, .nil, context.cursor, .fixup⟩
  have canonicalNever :
      ∀ state ∈ canonical.states,
        ¬ (state.cursor = boundaryContext.cursor ∧
          state.phase = .fixup ∧ state.focus.rootColor = .black) := by
    intro state member
    exact never state (by rw [uniqueStates]; exact member)
  have searchOnly :
      ∀ state ∈ searchStates, state.phase = .search := by
    have chain := canonical.chain
    rw [statesEq] at chain
    exact chain.searchPrefix rfl
  have suffixChain : DeleteChain (deficitState :: fixupStates) := by
    have chain := canonical.chain
    rw [statesEq] at chain
    have regroup :
        searchStates ++ searchState :: deficitState :: fixupStates =
          (searchStates ++ [searchState]) ++
            deficitState :: fixupStates := by
      simp [List.append_assoc]
    rw [regroup] at chain
    exact chain.dropPrefix
  have boundaryRootBlack :
      Cursor.RootBlack boundaryContext.cursor := by
    rcases within with ⟨leading, cursorEq⟩
    have originalEq : original =
        Cursor.plug boundaryContext.cursor
          (Cursor.plug leading (.node .black key .nil .nil)) := by
      rw [located.1]
      simp only [Context.plug]
      rw [cursorEq, Cursor.plug_append]
    apply Cursor.rootBlack_of_plug
    rw [← originalEq]
    exact legal.2
  have suffixNever :
      ∀ state ∈ deficitState :: fixupStates,
        ¬ (state.cursor = boundaryContext.cursor ∧
          state.phase = .fixup ∧ state.focus.rootColor = .black) := by
    intro state member
    apply canonicalNever state
    rw [statesEq]
    simp [searchState, deficitState, member]
  have suffixWithin :=
    suffixChain.fixupWithin_of_no_boundary rfl boundaryNonempty
      boundaryRootBlack
      (DeleteBoundaryLocality.fixup rfl initialInvariant.withinBoundary)
      suffixNever
  intro state member phase
  have canonicalMember : state ∈ canonical.states := by
    rw [← uniqueStates]
    exact member
  rw [statesEq] at canonicalMember
  simp only [List.mem_append, List.mem_cons] at canonicalMember
  rcases canonicalMember with beforeSearch | atSearch | atDeficit | later
  · have searchPhase := searchOnly state beforeSearch
    cases phase.symm.trans searchPhase
  · subst state
    cases phase
  · subst state
    exact suffixWithin deficitState (by simp) rfl
  · exact suffixWithin state (by simp [later]) phase

/-- Align the localized black-leaf erase with the first actual consuming
    fixup edge.  Search states are excluded by their phase; every fixup
    state up to and including the consuming source retains the boundary
    cursor suffix. -/
theorem delete_located_blackLeaf_consumption_prefix_within
    {original after : Tree} {context boundaryContext : Context}
    {key : Rat}
    (legal : RBTree original)
    (located : context.Locates original
      (.node .black key .nil .nil))
    (within : Cursor.AtOrBelow boundaryContext.cursor context.cursor)
    (boundaryNonempty : boundaryContext.cursor ≠ [])
    (trace : DeleteTrace original key after)
    {deficit : Tree}
    (event : DeleteBoundaryConsumption trace boundaryContext deficit) :
    ∀ state ∈
        event.occurrence.beforeStates ++ [event.occurrence.boundary],
      state.phase = .fixup →
        Cursor.AtOrBelow boundaryContext.cursor state.cursor := by
  rcases delete_located_blackLeaf_complete legal located within with
    ⟨canonicalAfter, canonical, searchStates, fixupStates,
      statesEq, ⟨initialInvariant⟩, finalRB, finalBST, finalKeys⟩
  let searchState : DeleteState :=
    ⟨key, .node .black key .nil .nil, context.cursor, .search⟩
  let deficitState : DeleteState :=
    ⟨key, .nil, context.cursor, .fixup⟩
  have searchOnly : ∀ state ∈ searchStates,
      state.phase = .search := by
    have chain := canonical.chain
    rw [statesEq] at chain
    exact chain.searchPrefix rfl
  have searchPrefixOnly :
      ∀ state ∈ searchStates ++ [searchState],
        state.phase = .search := by
    intro state member
    rcases List.mem_append.mp member with earlier | last
    · exact searchOnly state earlier
    · have equal : state = searchState := by simpa using last
      subst state
      rfl
  have traceStatesEq : trace.states =
      (searchStates ++ [searchState]) ++
        deficitState :: fixupStates := by
    rw [trace.states_unique canonical, statesEq]
    simp [searchState, deficitState, List.append_assoc]
  have alignment :
      (searchStates ++ [searchState]) ++
          deficitState :: fixupStates =
        event.occurrence.beforeStates ++
          event.occurrence.boundary :: event.occurrence.next ::
            event.occurrence.afterStates :=
    traceStatesEq.symm.trans event.occurrence.decomposition
  rcases searchPrefix_before_fixup_occurrence alignment
      searchPrefixOnly event.atBoundary.2.2.2 with
    ⟨priorFixup, beforeEq, suffixEq⟩
  have suffixChain : DeleteChain (deficitState :: fixupStates) := by
    have chain := canonical.chain
    rw [statesEq] at chain
    have regroup :
        searchStates ++ searchState :: deficitState :: fixupStates =
          (searchStates ++ [searchState]) ++
            deficitState :: fixupStates := by
      simp [List.append_assoc]
    rw [regroup] at chain
    exact chain.dropPrefix
  have boundaryRootBlack :
      Cursor.RootBlack boundaryContext.cursor := by
    rcases within with ⟨leading, cursorEq⟩
    have originalEq : original =
        Cursor.plug boundaryContext.cursor
          (Cursor.plug leading (.node .black key .nil .nil)) := by
      rw [located.1]
      simp only [Context.plug]
      rw [cursorEq, Cursor.plug_append]
    apply Cursor.rootBlack_of_plug
    rw [← originalEq]
    exact legal.2
  have beforeNever : ∀ state ∈ priorFixup,
      ¬ (state.cursor = boundaryContext.cursor ∧
        state.phase = .fixup ∧ state.focus.rootColor = .black) := by
    intro state member
    apply event.firstConsumption state
    rw [beforeEq]
    simp [member]
  have initialLocality : DeleteBoundaryLocality
      boundaryContext.cursor deficitState :=
    .fixup rfl initialInvariant.withinBoundary
  have localities := suffixChain.locality_before_boundary_decomposition
    suffixEq boundaryNonempty boundaryRootBlack initialLocality beforeNever
  intro state member phase
  rw [beforeEq] at member
  have regroup :
      (searchStates ++ [searchState]) ++ priorFixup ++
          [event.occurrence.boundary] =
        (searchStates ++ [searchState]) ++
          (priorFixup ++ [event.occurrence.boundary]) := by
    simp [List.append_assoc]
  rw [regroup] at member
  rcases List.mem_append.mp member with searchMember | localMember
  · cases (searchPrefixOnly state searchMember).symm.trans phase
  · cases localities state localMember with
    | fixup _ within => exact within
    | rebuilt exited _ _ =>
        rcases exited with finalized | done
        · cases finalized.symm.trans phase
        · cases done.symm.trans phase

/-- A true consuming boundary event while deleting the greatest key of a
    localized auxiliary BST can only arise from the black-leaf case.  A red
    leaf has no fixup, and a black node with a red left child has only a red
    focus, which cannot consume the boundary frame. -/
theorem delete_maximal_consumption_is_blackLeaf
    {whole auxTree after : Tree} {boundary : Context} {key : Rat}
    (wholeRB : RBTree whole)
    (located : boundary.Locates whole auxTree)
    (keyMember : key ∈ auxTree.keys)
    (maximum : ∀ candidate ∈ auxTree.keys, candidate ≤ key)
    (boundaryNonempty : boundary.cursor ≠ [])
    (trace : DeleteTrace whole key after)
    {deficit : Tree}
    (event : DeleteBoundaryConsumption trace boundary deficit) :
    ∃ terminal : Context,
      terminal.Locates whole (.node .black key .nil .nil) ∧
      Cursor.AtOrBelow boundary.cursor terminal.cursor := by
  have auxNonempty : auxTree ≠ .nil := by
    intro empty
    subst auxTree
    simp [Tree.keys] at keyMember
  have auxBST : BST auxTree := located.localBST wholeRB.1.1
  rcases Context.Locates.exists_maximal_node
      located auxBST auxNonempty with
    ⟨terminal, color, terminalKey, left, terminalLocated,
      terminalMember, terminalMaximum, terminalWithin⟩
  have keyEq : key = terminalKey :=
    Rat.le_antisymm (terminalMaximum key keyMember)
      (maximum terminalKey terminalMember)
  subst key
  have terminalLocal : RBLocal
      (.node color terminalKey left .nil) :=
    Context.Locates.localRB terminalLocated wholeRB
  have boundaryMember : event.occurrence.boundary ∈ trace.states := by
    rw [event.occurrence.decomposition]
    simp
  cases color with
  | red =>
      have leftNil : left = .nil :=
        RBLocal.no_right_shape terminalLocal
      subst left
      rcases delete_located_redLeaf_no_fixup wholeRB terminalLocated with
        ⟨canonical, noFixup⟩
      have statesEq := trace.states_unique canonical
      have canonicalMember : event.occurrence.boundary ∈
          canonical.states := by
        rw [← statesEq]
        exact boundaryMember
      exact False.elim
        ((noFixup event.occurrence.boundary canonicalMember)
          event.atBoundary.2.2.2)
  | black =>
      rcases RBLocal.no_right_shape terminalLocal with
        leftNil | ⟨childKey, leftRed⟩
      · subst left
        exact ⟨terminal, terminalLocated, terminalWithin⟩
      · subst left
        have terminalNonempty : terminal.cursor ≠ [] := by
          intro empty
          have boundaryEmpty : boundary.cursor = [] :=
            Cursor.AtOrBelow.boundary_eq_nil
              (by simpa [empty] using terminalWithin)
          exact boundaryNonempty boundaryEmpty
        rcases delete_located_black_with_redLeft_fixup_shape
            wholeRB terminalLocated terminalNonempty with
          ⟨canonical, canonicalShape⟩
        have statesEq := trace.states_unique canonical
        have canonicalMember : event.occurrence.boundary ∈
            canonical.states := by
          rw [← statesEq]
          exact boundaryMember
        have focusRed := (canonicalShape event.occurrence.boundary
          canonicalMember event.atBoundary.2.2.2).2
        rw [event.focusBlack] at focusRed
        cases focusRed

theorem delete_maximal_consumption_prefix_within
    {whole auxTree after : Tree} {boundary : Context} {key : Rat}
    (wholeRB : RBTree whole)
    (located : boundary.Locates whole auxTree)
    (keyMember : key ∈ auxTree.keys)
    (maximum : ∀ candidate ∈ auxTree.keys, candidate ≤ key)
    (boundaryNonempty : boundary.cursor ≠ [])
    (trace : DeleteTrace whole key after)
    {deficit : Tree}
    (event : DeleteBoundaryConsumption trace boundary deficit) :
    ∀ state ∈
        event.occurrence.beforeStates ++ [event.occurrence.boundary],
      state.phase = .fixup →
        Cursor.AtOrBelow boundary.cursor state.cursor := by
  rcases delete_maximal_consumption_is_blackLeaf wholeRB located
      keyMember maximum boundaryNonempty trace event with
    ⟨terminal, terminalLocated, terminalWithin⟩
  exact delete_located_blackLeaf_consumption_prefix_within wholeRB
    terminalLocated terminalWithin boundaryNonempty trace event

/-- One completed greatest-key deletion that never consumes the selected
    boundary has all of its fixup states within that boundary.  The
    three possible rightmost-node shapes are handled by their real traces. -/
theorem delete_maximal_no_consumption_within
    {whole auxTree after : Tree} {boundary : Context} {key : Rat}
    (wholeRB : RBTree whole)
    (located : boundary.Locates whole auxTree)
    (keyMember : key ∈ auxTree.keys)
    (maximum : ∀ candidate ∈ auxTree.keys, candidate ≤ key)
    (boundaryNonempty : boundary.cursor ≠ [])
    (trace : DeleteTrace whole key after)
    (never :
      ∀ state ∈ trace.states,
        ¬ (state.cursor = boundary.cursor ∧
          state.phase = .fixup ∧ state.focus.rootColor = .black)) :
    ∀ state ∈ trace.states, state.phase = .fixup →
      Cursor.AtOrBelow boundary.cursor state.cursor := by
  have auxNonempty : auxTree ≠ .nil := by
    intro empty
    subst auxTree
    simp [Tree.keys] at keyMember
  have auxBST : BST auxTree := located.localBST wholeRB.1.1
  rcases Context.Locates.exists_maximal_node
      located auxBST auxNonempty with
    ⟨terminal, color, terminalKey, left, terminalLocated,
      terminalMember, terminalMaximum, terminalWithin⟩
  have keyEq : key = terminalKey :=
    Rat.le_antisymm (terminalMaximum key keyMember)
      (maximum terminalKey terminalMember)
  subst key
  have terminalLocal : RBLocal
      (.node color terminalKey left .nil) :=
    Context.Locates.localRB terminalLocated wholeRB
  cases color with
  | red =>
      have leftNil : left = .nil :=
        RBLocal.no_right_shape terminalLocal
      subst left
      rcases delete_located_redLeaf_no_fixup
          wholeRB terminalLocated with
        ⟨canonical, noFixup⟩
      have statesEq := trace.states_unique canonical
      intro state member phase
      have canonicalMember : state ∈ canonical.states := by
        rw [← statesEq]
        exact member
      exact False.elim ((noFixup state canonicalMember) phase)
  | black =>
      rcases RBLocal.no_right_shape terminalLocal with
        leftNil | ⟨childKey, leftRed⟩
      · subst left
        exact delete_located_blackLeaf_no_consumption_within
          wholeRB terminalLocated terminalWithin boundaryNonempty
          trace never
      · subst left
        have terminalNonempty : terminal.cursor ≠ [] := by
          intro empty
          have boundaryEmpty : boundary.cursor = [] :=
            Cursor.AtOrBelow.boundary_eq_nil
              (by simpa [empty] using terminalWithin)
          exact boundaryNonempty boundaryEmpty
        rcases delete_located_black_with_redLeft_fixup_cursor
            wholeRB terminalLocated terminalNonempty with
          ⟨canonical, canonicalCursor⟩
        have statesEq := trace.states_unique canonical
        intro state member phase
        have canonicalMember : state ∈ canonical.states := by
          rw [← statesEq]
          exact member
        have cursorEq :=
          canonicalCursor state canonicalMember phase
        rw [cursorEq]
        exact terminalWithin

/-- A checked local repair segment.  It exposes both endpoints, every genuine
    CLRS edge, and the fact that no state escapes the declared local range
    before global finalization. -/
structure DeleteRepairSegment
    (context : Context) (start finish : DeleteState) where
  states : List DeleteState
  chain : DeleteChain states
  begins : states.head? = some start
  ends : states.getLast? = some finish
  startFixup : start.phase = .fixup
  staysWithin :
    ∀ state ∈ states, state.WithinRepairContext context

end RedBlackRat.CLRS
