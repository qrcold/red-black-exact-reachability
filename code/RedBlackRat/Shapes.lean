import RedBlackRat.Context

namespace RedBlackRat

/-- Pure shape-and-color predicate for the all-black perfect tree E_h.
    It intentionally contains no BST condition. -/
inductive IsE : Nat → Tree → Prop where
  | zero : IsE 0 .nil
  | succ {height key left right} :
      IsE height left → IsE height right →
      IsE (height + 1) (.node .black key left right)

/-- Pure shape-and-color predicate U_0=NIL and
    U_(h+1)=B(E_h,R(E_h,U_h)). -/
inductive IsU : Nat → Tree → Prop where
  | zero : IsU 0 .nil
  | succ {height rootKey redKey left redLeft redRight}
      (leftE : IsE height left)
      (redLeftE : IsE height redLeft)
      (redRightU : IsU height redRight) :
      IsU (height + 1)
        (.node .black rootKey left
          (.node .red redKey redLeft redRight))

/-- Approved, still-unproved shape theorem interfaces.  The BST hypothesis is
    separate because `IsE` and `IsU` deliberately contain no key ordering. -/
def IsEToRBLocalStatement : Prop :=
  ∀ height tree, IsE height tree → BST tree → RBLocal tree

def IsUToRBLocalStatement : Prop :=
  ∀ height tree, IsU height tree → BST tree → RBLocal tree

namespace IsE

theorem rootBlack {height tree} (shape : IsE height tree) :
    tree.rootColor = .black := by
  cases shape <;> rfl

theorem blackHeight {height tree} (shape : IsE height tree) :
    BlackHeight tree height := by
  induction shape with
  | zero => exact BlackHeight.nil
  | succ left right leftIH rightIH =>
      exact BlackHeight.black leftIH rightIH

theorem redChildrenBlack {height tree} (shape : IsE height tree) :
    RedChildrenBlack tree := by
  induction shape with
  | zero => trivial
  | succ left right leftIH rightIH =>
      simp only [RedChildrenBlack]
      exact ⟨leftIH, rightIH, by intro impossible; contradiction⟩

theorem nodeCount {height tree} (shape : IsE height tree) :
    tree.nodeCount = 2 ^ height - 1 := by
  induction shape with
  | zero => rfl
  | @succ height key left right leftShape rightShape leftIH rightIH =>
      simp only [Tree.nodeCount, leftIH, rightIH]
      have powerPos : 0 < 2 ^ height := Nat.pow_pos (by decide)
      rw [Nat.pow_succ]
      omega

theorem toRBLocal {height tree} (shape : IsE height tree)
    (ordered : BST tree) : RBLocal tree :=
  ⟨ordered, shape.redChildrenBlack, ⟨height, shape.blackHeight⟩⟩

end IsE

namespace IsU

theorem rootBlack {height tree} (shape : IsU height tree) :
    tree.rootColor = .black := by
  cases shape <;> rfl

theorem blackHeight {height tree} (shape : IsU height tree) :
    BlackHeight tree height := by
  induction shape with
  | zero => exact BlackHeight.nil
  | succ leftE redLeftE redRightU rightIH =>
      exact BlackHeight.black leftE.blackHeight
        (BlackHeight.red redLeftE.blackHeight rightIH)

theorem redChildrenBlack {height tree} (shape : IsU height tree) :
    RedChildrenBlack tree := by
  induction shape with
  | zero => trivial
  | succ leftE redLeftE redRightU rightIH =>
      simp only [RedChildrenBlack]
      refine ⟨leftE.redChildrenBlack, ?_, by intro impossible; contradiction⟩
      exact ⟨redLeftE.redChildrenBlack, rightIH,
        by
          intro _
          exact ⟨redLeftE.rootBlack, redRightU.rootBlack⟩⟩

theorem nodeCount {height tree} (shape : IsU height tree) :
    tree.nodeCount = 2 ^ (height + 1) - 2 := by
  induction shape with
  | zero => rfl
  | @succ height rootKey redKey left redLeft redRight
      leftE redLeftE redRightU rightIH =>
      simp only [Tree.nodeCount, leftE.nodeCount,
        redLeftE.nodeCount, rightIH]
      have powerPos : 0 < 2 ^ height := Nat.pow_pos (by decide)
      rw [show height + 1 + 1 = height + 2 by omega, Nat.pow_succ,
        Nat.pow_succ]
      omega

theorem toRBLocal {height tree} (shape : IsU height tree)
    (ordered : BST tree) : RBLocal tree :=
  ⟨ordered, shape.redChildrenBlack, ⟨height, shape.blackHeight⟩⟩

end IsU

theorem isEToRBLocal_correct : IsEToRBLocalStatement := by
  intro height tree shape ordered
  exact shape.toRBLocal ordered

theorem isUToRBLocal_correct : IsUToRBLocalStatement := by
  intro height tree shape ordered
  exact shape.toRBLocal ordered

end RedBlackRat
