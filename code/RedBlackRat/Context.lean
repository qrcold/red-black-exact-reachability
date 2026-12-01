import RedBlackRat.RBProps

namespace RedBlackRat

inductive Bound where
  | negInf
  | finite (key : Rat)
  | posInf
deriving DecidableEq, Repr

namespace Bound

def Lt : Bound → Bound → Prop
  | .negInf, .negInf => False
  | .negInf, .finite _ => True
  | .negInf, .posInf => True
  | .finite _, .posInf => True
  | .posInf, _ => False
  | .finite _, .negInf => False
  | .finite left, .finite right => left < right

theorem Lt.trans {first second third : Bound}
    (firstSecond : first.Lt second) (secondThird : second.Lt third) :
    first.Lt third := by
  cases first <;> cases second <;> cases third <;>
    simp [Lt] at firstSecond secondThird ⊢ <;> grind

end Bound

structure KeyInterval where
  lower : Bound
  upper : Bound
deriving DecidableEq, Repr

namespace KeyInterval

def unbounded : KeyInterval := ⟨.negInf, .posInf⟩

def Valid (interval : KeyInterval) : Prop :=
  interval.lower.Lt interval.upper

def Contains (interval : KeyInterval) (key : Rat) : Prop :=
  interval.lower.Lt (Bound.finite key) ∧
  Bound.Lt (Bound.finite key) interval.upper

def leftOf (interval : KeyInterval) (pivot : Rat) : KeyInterval :=
  ⟨interval.lower, .finite pivot⟩

def rightOf (interval : KeyInterval) (pivot : Rat) : KeyInterval :=
  ⟨.finite pivot, interval.upper⟩

end KeyInterval

def Fits (interval : KeyInterval) (tree : Tree) : Prop :=
  ∀ key ∈ tree.keys, interval.Contains key

namespace Fits

theorem unbounded (tree : Tree) : Fits .unbounded tree := by
  intro key member
  exact ⟨trivial, trivial⟩

theorem node {interval : KeyInterval} {color : Color} {pivot : Rat}
    {left right : Tree}
    (pivotFits : interval.Contains pivot)
    (leftFits : Fits (interval.leftOf pivot) left)
    (rightFits : Fits (interval.rightOf pivot) right) :
    Fits interval (.node color pivot left right) := by
  intro key member
  simp only [Tree.keys, List.mem_cons, List.mem_append] at member
  rcases member with equal | inLeft | inRight
  · subst key
    exact pivotFits
  · have child := leftFits key inLeft
    exact ⟨child.1, child.2.trans pivotFits.2⟩
  · have child := rightFits key inRight
    exact ⟨pivotFits.1.trans child.1, child.2⟩

end Fits

/-- One zipper frame.  `side` says where the hole lies. -/
structure Frame where
  side : Side
  color : Color
  key : Rat
  sibling : Tree
deriving DecidableEq, Repr

namespace Frame

def left (color : Color) (key : Rat) (rightSibling : Tree) : Frame :=
  ⟨.left, color, key, rightSibling⟩

def right (color : Color) (key : Rat) (leftSibling : Tree) : Frame :=
  ⟨.right, color, key, leftSibling⟩

def plug (frame : Frame) (focus : Tree) : Tree :=
  match frame.side with
  | .left => .node frame.color frame.key focus frame.sibling
  | .right => .node frame.color frame.key frame.sibling focus

theorem nodeCount_lt_plug (frame : Frame) (focus : Tree) :
    focus.nodeCount < (frame.plug focus).nodeCount := by
  cases frame with
  | mk side color key sibling =>
      cases side <;> simp [plug, Tree.nodeCount] <;> omega

theorem plug_sameKeys {frame : Frame} {left right : Tree}
    (same : left.SameKeys right) :
    (frame.plug left).SameKeys (frame.plug right) := by
  intro key
  cases frame with
  | mk side color parent sibling =>
      cases side <;> simp only [plug, Tree.keys, List.mem_cons,
        List.mem_append]
      · rw [same key]
      · rw [same key]

theorem replaceBST {frame : Frame} {before after : Tree}
    (beforeBST : BST (frame.plug before))
    (afterBST : BST after) (same : before.SameKeys after) :
    BST (frame.plug after) := by
  cases frame with
  | mk side color parent sibling =>
      cases side with
      | left =>
          simp only [plug, BST] at beforeBST ⊢
          refine ⟨afterBST, beforeBST.2.1, ?_, beforeBST.2.2.2⟩
          intro key member
          exact beforeBST.2.2.1 key ((same key).mpr member)
      | right =>
          simp only [plug, BST] at beforeBST ⊢
          refine ⟨beforeBST.1, afterBST, beforeBST.2.2.1, ?_⟩
          intro key member
          exact beforeBST.2.2.2 key ((same key).mpr member)

theorem plug_sameBlackHeight {frame : Frame} {left right : Tree}
    (same : SameBlackHeight left right) :
    SameBlackHeight (frame.plug left) (frame.plug right) := by
  intro height
  constructor <;> intro blackHeight
  · cases frame with
    | mk side color parent sibling =>
        cases side with
        | left =>
            cases blackHeight with
            | red leftHeight rightHeight =>
                exact BlackHeight.red ((same _).mp leftHeight) rightHeight
            | black leftHeight rightHeight =>
                exact BlackHeight.black ((same _).mp leftHeight) rightHeight
        | right =>
            cases blackHeight with
            | red leftHeight rightHeight =>
                exact BlackHeight.red leftHeight ((same _).mp rightHeight)
            | black leftHeight rightHeight =>
                exact BlackHeight.black leftHeight ((same _).mp rightHeight)
  · cases frame with
    | mk side color parent sibling =>
        cases side with
        | left =>
            cases blackHeight with
            | red leftHeight rightHeight =>
                exact BlackHeight.red ((same _).mpr leftHeight) rightHeight
            | black leftHeight rightHeight =>
                exact BlackHeight.black ((same _).mpr leftHeight) rightHeight
        | right =>
            cases blackHeight with
            | red leftHeight rightHeight =>
                exact BlackHeight.red leftHeight ((same _).mpr rightHeight)
            | black leftHeight rightHeight =>
                exact BlackHeight.black leftHeight ((same _).mpr rightHeight)

theorem plug_preservesBlackHeight {frame : Frame} {before after : Tree}
    (preserves : ∀ height, BlackHeight before height →
      BlackHeight after height) :
    ∀ height, BlackHeight (frame.plug before) height →
      BlackHeight (frame.plug after) height := by
  intro height blackHeight
  cases frame with
  | mk side color parent sibling =>
      cases side with
      | left =>
          cases blackHeight with
          | red leftHeight rightHeight =>
              exact BlackHeight.red (preserves _ leftHeight) rightHeight
          | black leftHeight rightHeight =>
              exact BlackHeight.black (preserves _ leftHeight) rightHeight
      | right =>
          cases blackHeight with
          | red leftHeight rightHeight =>
              exact BlackHeight.red leftHeight (preserves _ rightHeight)
          | black leftHeight rightHeight =>
              exact BlackHeight.black leftHeight (preserves _ rightHeight)

end Frame

/-- Frames are stored from the focus outwards; the head is the parent. -/
abbrev Cursor := List Frame

namespace Cursor

def plug : Cursor → Tree → Tree
  | [], focus => focus
  | frame :: outer, focus => plug outer (frame.plug focus)

theorem nodeCount_le_plug (cursor : Cursor) (focus : Tree) :
    focus.nodeCount ≤ (cursor.plug focus).nodeCount := by
  induction cursor generalizing focus with
  | nil => exact Nat.le_refl _
  | cons frame outer ih =>
      exact Nat.le_trans (Nat.le_of_lt (frame.nodeCount_lt_plug focus)) (ih _)

theorem nodeCount_lt_plug_cons (frame : Frame) (outer : Cursor)
    (focus : Tree) :
    focus.nodeCount < (plug (frame :: outer) focus).nodeCount :=
  Nat.lt_of_lt_of_le (frame.nodeCount_lt_plug focus)
    (outer.nodeCount_le_plug _)

/-- The interval is the exact search interval induced by the cursor. -/
inductive FitsAt : Cursor → KeyInterval → Tree → Prop where
  | root {tree} (fits : Fits .unbounded tree) :
      FitsAt [] .unbounded tree
  | left {outer parentInterval color pivot sibling focus}
      (pivotFits : parentInterval.Contains pivot)
      (focusFits : Fits (parentInterval.leftOf pivot) focus)
      (siblingFits : Fits (parentInterval.rightOf pivot) sibling)
      (outerFits : FitsAt outer parentInterval
        (.node color pivot focus sibling)) :
      FitsAt (Frame.left color pivot sibling :: outer)
        (parentInterval.leftOf pivot) focus
  | right {outer parentInterval color pivot sibling focus}
      (pivotFits : parentInterval.Contains pivot)
      (siblingFits : Fits (parentInterval.leftOf pivot) sibling)
      (focusFits : Fits (parentInterval.rightOf pivot) focus)
      (outerFits : FitsAt outer parentInterval
        (.node color pivot sibling focus)) :
      FitsAt (Frame.right color pivot sibling :: outer)
        (parentInterval.rightOf pivot) focus

theorem FitsAt.focusFits {cursor interval tree}
    (localized : FitsAt cursor interval tree) : Fits interval tree := by
  cases localized with
  | root fits => exact fits
  | left _ focusFits _ _ => exact focusFits
  | right _ _ focusFits _ => exact focusFits

theorem FitsAt.intervalValid {cursor interval tree}
    (localized : FitsAt cursor interval tree) : interval.Valid := by
  cases localized with
  | root => trivial
  | left pivotFits => exact pivotFits.1
  | right pivotFits => exact pivotFits.2

theorem FitsAt.replace {cursor interval before}
    (localized : FitsAt cursor interval before) {after : Tree}
    (afterFits : Fits interval after) : FitsAt cursor interval after := by
  induction localized generalizing after with
  | root => exact FitsAt.root afterFits
  | left pivotFits focusFits siblingFits outerFits ih =>
      exact FitsAt.left pivotFits afterFits siblingFits
        (ih (Fits.node pivotFits afterFits siblingFits))
  | right pivotFits siblingFits focusFits outerFits ih =>
      exact FitsAt.right pivotFits siblingFits afterFits
        (ih (Fits.node pivotFits siblingFits afterFits))

theorem FitsAt.descendLeft {outer interval color parentKey left right key}
    (localized : FitsAt outer interval (.node color parentKey left right))
    (ordered : BST (.node color parentKey left right))
    (keyFits : interval.Contains key) (less : key < parentKey) :
    FitsAt (Frame.left color parentKey right :: outer)
        (interval.leftOf parentKey) left ∧
      (interval.leftOf parentKey).Contains key := by
  have wholeFits := localized.focusFits
  have pivotFits : interval.Contains parentKey :=
    wholeFits parentKey (by simp [Tree.keys])
  have leftFits : Fits (interval.leftOf parentKey) left := by
    intro child member
    have inWhole := wholeFits child (by simp [Tree.keys, member])
    exact ⟨inWhole.1, ordered.2.2.1 child member⟩
  have rightFits : Fits (interval.rightOf parentKey) right := by
    intro child member
    have inWhole := wholeFits child (by simp [Tree.keys, member])
    exact ⟨ordered.2.2.2 child member, inWhole.2⟩
  exact ⟨FitsAt.left pivotFits leftFits rightFits localized,
    ⟨keyFits.1, less⟩⟩

theorem FitsAt.descendRight {outer interval color parentKey left right key}
    (localized : FitsAt outer interval (.node color parentKey left right))
    (ordered : BST (.node color parentKey left right))
    (keyFits : interval.Contains key) (less : parentKey < key) :
    FitsAt (Frame.right color parentKey left :: outer)
        (interval.rightOf parentKey) right ∧
      (interval.rightOf parentKey).Contains key := by
  have wholeFits := localized.focusFits
  have pivotFits : interval.Contains parentKey :=
    wholeFits parentKey (by simp [Tree.keys])
  have leftFits : Fits (interval.leftOf parentKey) left := by
    intro child member
    have inWhole := wholeFits child (by simp [Tree.keys, member])
    exact ⟨inWhole.1, ordered.2.2.1 child member⟩
  have rightFits : Fits (interval.rightOf parentKey) right := by
    intro child member
    have inWhole := wholeFits child (by simp [Tree.keys, member])
    exact ⟨ordered.2.2.2 child member, inWhole.2⟩
  exact ⟨FitsAt.right pivotFits leftFits rightFits localized,
    ⟨less, keyFits.2⟩⟩

/-- Localize the right child without choosing an insertion key. -/
theorem FitsAt.rightChild {outer interval color parentKey left right}
    (localized : FitsAt outer interval
      (.node color parentKey left right))
    (ordered : BST (.node color parentKey left right)) :
    FitsAt (Frame.right color parentKey left :: outer)
      (interval.rightOf parentKey) right := by
  have wholeFits := localized.focusFits
  have pivotFits : interval.Contains parentKey :=
    wholeFits parentKey (by simp [Tree.keys])
  have leftFits : Fits (interval.leftOf parentKey) left := by
    intro child member
    have inWhole := wholeFits child (by simp [Tree.keys, member])
    exact ⟨inWhole.1, ordered.2.2.1 child member⟩
  have rightFits : Fits (interval.rightOf parentKey) right := by
    intro child member
    have inWhole := wholeFits child (by simp [Tree.keys, member])
    exact ⟨ordered.2.2.2 child member, inWhole.2⟩
  exact FitsAt.right pivotFits leftFits rightFits localized

theorem key_mem_plug {cursor : Cursor} {focus : Tree} {key : Rat}
    (member : key ∈ focus.keys) : key ∈ (plug cursor focus).keys := by
  induction cursor generalizing focus with
  | nil => exact member
  | cons frame outer ih =>
      apply ih
      cases frame with
      | mk side color parent sibling =>
          cases side <;> simp [Frame.plug, Tree.keys, member]

theorem bst_focus {cursor : Cursor} {focus : Tree}
    (wholeBST : BST (plug cursor focus)) : BST focus := by
  induction cursor generalizing focus with
  | nil => exact wholeBST
  | cons frame outer ih =>
      have frameBST : BST (frame.plug focus) := ih wholeBST
      cases frame with
      | mk side color parent sibling =>
          cases side <;> simp [Frame.plug, BST] at frameBST
          · exact frameBST.1
          · exact frameBST.2.1

theorem FitsAt.replaceBST {cursor interval before}
    (localized : FitsAt cursor interval before)
    (wholeBST : BST (plug cursor before)) {after : Tree}
    (afterBST : BST after) (afterFits : Fits interval after) :
    BST (plug cursor after) := by
  induction localized generalizing after with
  | root => exact afterBST
  | @left outer parentInterval color pivot sibling focus
      pivotFits focusFits siblingFits outerFits ih =>
      have oldParentBST : BST (.node color pivot focus sibling) :=
        bst_focus (cursor := outer) wholeBST
      have newParentBST : BST (.node color pivot after sibling) := by
        refine ⟨afterBST, oldParentBST.2.1, ?_, ?_⟩
        · intro key member
          exact (afterFits key member).2
        · intro key member
          exact (siblingFits key member).1
      exact ih wholeBST newParentBST
        (Fits.node pivotFits afterFits siblingFits)
  | @right outer parentInterval color pivot sibling focus
      pivotFits siblingFits focusFits outerFits ih =>
      have oldParentBST : BST (.node color pivot sibling focus) :=
        bst_focus (cursor := outer) wholeBST
      have newParentBST : BST (.node color pivot sibling after) := by
        refine ⟨oldParentBST.1, afterBST, ?_, ?_⟩
        · intro key member
          exact (siblingFits key member).2
        · intro key member
          exact (afterFits key member).1
      exact ih wholeBST newParentBST
        (Fits.node pivotFits siblingFits afterFits)

theorem plug_sameKeys {cursor : Cursor} {left right : Tree}
    (same : left.SameKeys right) :
    (plug cursor left).SameKeys (plug cursor right) := by
  induction cursor generalizing left right with
  | nil => exact same
  | cons frame outer ih =>
      exact ih (Frame.plug_sameKeys same)

theorem replaceBST {cursor : Cursor} {before after : Tree}
    (wholeBST : BST (plug cursor before))
    (afterBST : BST after) (same : before.SameKeys after) :
    BST (plug cursor after) := by
  induction cursor generalizing before after with
  | nil => exact afterBST
  | cons frame outer ih =>
      have beforeFrameBST : BST (frame.plug before) :=
        bst_focus (cursor := outer) wholeBST
      have afterFrameBST : BST (frame.plug after) :=
        frame.replaceBST beforeFrameBST afterBST same
      exact ih wholeBST afterFrameBST (frame.plug_sameKeys same)

theorem plug_sameBlackHeight {cursor : Cursor} {left right : Tree}
    (same : SameBlackHeight left right) :
    SameBlackHeight (plug cursor left) (plug cursor right) := by
  induction cursor generalizing left right with
  | nil => exact same
  | cons frame outer ih =>
      exact ih (frame.plug_sameBlackHeight same)

theorem plug_preservesBlackHeight {cursor : Cursor} {before after : Tree}
    (preserves : ∀ height, BlackHeight before height →
      BlackHeight after height) :
    ∀ height, BlackHeight (plug cursor before) height →
      BlackHeight (plug cursor after) height := by
  induction cursor generalizing before after with
  | nil => exact preserves
  | cons frame outer ih =>
      exact ih (frame.plug_preservesBlackHeight preserves)

end Cursor

structure Context where
  cursor : Cursor
  interval : KeyInterval
deriving DecidableEq, Repr

namespace Context

def plug (context : Context) (subtree : Tree) : Tree :=
  context.cursor.plug subtree

def Locates (context : Context) (whole subtree : Tree) : Prop :=
  whole = context.plug subtree ∧
  Cursor.FitsAt context.cursor context.interval subtree

theorem Locates.nodeCount_le_whole
    {context : Context} {whole subtree : Tree}
    (located : context.Locates whole subtree) :
    subtree.nodeCount ≤ whole.nodeCount := by
  rw [located.1]
  exact context.cursor.nodeCount_le_plug subtree

theorem Locates.fits {context : Context} {whole subtree : Tree}
    (located : context.Locates whole subtree) :
    Fits context.interval subtree :=
  located.2.focusFits

theorem Locates.intervalValid {context : Context} {whole subtree : Tree}
    (located : context.Locates whole subtree) : context.interval.Valid :=
  located.2.intervalValid

theorem Locates.key_mem_whole {context : Context} {whole subtree : Tree}
    (located : context.Locates whole subtree) {key : Rat}
    (member : key ∈ subtree.keys) : key ∈ whole.keys := by
  rcases located with ⟨rfl, _⟩
  exact Cursor.key_mem_plug member

theorem Locates.localBST {context : Context} {whole subtree : Tree}
    (located : context.Locates whole subtree) (wholeBST : BST whole) :
    BST subtree := by
  rw [located.1] at wholeBST
  exact Cursor.bst_focus wholeBST

end Context

end RedBlackRat
