import RedBlackRat.Core

namespace RedBlackRat

/-- Strict BST ordering.  It implies key uniqueness. -/
def BST : Tree → Prop
  | .nil => True
  | .node _ key left right =>
      BST left ∧ BST right ∧
      (∀ childKey ∈ left.keys, childKey < key) ∧
      (∀ childKey ∈ right.keys, key < childKey)

namespace BST

theorem recolor {tree : Tree} (ordered : BST tree) (color : Color) :
    BST (tree.recolor color) := by
  cases tree <;> simpa [Tree.recolor, BST] using ordered

end BST

/-- Every actual child of a red node is black, recursively. -/
def RedChildrenBlack : Tree → Prop
  | .nil => True
  | .node color _ left right =>
      RedChildrenBlack left ∧ RedChildrenBlack right ∧
      (color = .red → left.rootColor = .black ∧ right.rootColor = .black)

namespace RedChildrenBlack

theorem recolorBlack {tree : Tree} (valid : RedChildrenBlack tree) :
    RedChildrenBlack (tree.recolor .black) := by
  cases tree with
  | nil => trivial
  | node color key left right =>
      simpa [Tree.recolor, RedChildrenBlack] using
        And.intro valid.1 valid.2.1

end RedChildrenBlack

/-- Relational black height.  NIL has black height zero. -/
inductive BlackHeight : Tree → Nat → Prop where
  | nil : BlackHeight .nil 0
  | red {key left right height} :
      BlackHeight left height →
      BlackHeight right height →
      BlackHeight (.node .red key left right) height
  | black {key left right height} :
      BlackHeight left height →
      BlackHeight right height →
      BlackHeight (.node .black key left right) (height + 1)

def SameBlackHeight (left right : Tree) : Prop :=
  ∀ height, BlackHeight left height ↔ BlackHeight right height

namespace SameBlackHeight

theorem refl (tree : Tree) : SameBlackHeight tree tree := by
  intro height
  rfl

theorem symm {left right : Tree} (same : SameBlackHeight left right) :
    SameBlackHeight right left := by
  intro height
  exact (same height).symm

theorem trans {first second third : Tree}
    (firstSecond : SameBlackHeight first second)
    (secondThird : SameBlackHeight second third) :
    SameBlackHeight first third := by
  intro height
  exact (firstSecond height).trans (secondThird height)

end SameBlackHeight

def colorWeight : Color → Nat
  | .red => 0
  | .black => 1

/-- Computable black height; `none` means the two branches disagree somewhere. -/
def blackHeight? : Tree → Option Nat
  | .nil => some 0
  | .node color _ left right =>
      match blackHeight? left, blackHeight? right with
      | some leftHeight, some rightHeight =>
          if leftHeight = rightHeight then
            some (leftHeight + colorWeight color)
          else
            none
      | _, _ => none

/-- Local red-black validity.  The local root is allowed to be red. -/
def RBLocal (tree : Tree) : Prop :=
  BST tree ∧ RedChildrenBlack tree ∧ ∃ height, BlackHeight tree height

/-- Complete red-black tree validity, including a black global root. -/
def RBTree (tree : Tree) : Prop :=
  RBLocal tree ∧ tree.rootColor = .black

end RedBlackRat
