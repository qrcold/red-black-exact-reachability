import RedBlackRat.Context

namespace RedBlackRat.CLRS

/-- Standard structural left rotation.  Keys and colors stay attached to nodes. -/
def rotateLeft : Tree → Option Tree
  | .node parentColor parentKey left
      (.node childColor childKey middle right) =>
      some (.node childColor childKey
        (.node parentColor parentKey left middle) right)
  | _ => none

/-- Standard structural right rotation.  Keys and colors stay attached to nodes. -/
def rotateRight : Tree → Option Tree
  | .node parentColor parentKey
      (.node childColor childKey left middle) right =>
      some (.node childColor childKey left
        (.node parentColor parentKey middle right))
  | _ => none

theorem left_sameKeys (parentColor childColor : Color)
    (parentKey childKey : Rat) (left middle right : Tree) :
    Tree.SameKeys
      (.node parentColor parentKey left
        (.node childColor childKey middle right))
      (.node childColor childKey
        (.node parentColor parentKey left middle) right) := by
  intro key
  simp [Tree.keys, or_assoc, or_left_comm, or_comm]

theorem right_sameKeys (parentColor childColor : Color)
    (parentKey childKey : Rat) (left middle right : Tree) :
    Tree.SameKeys
      (.node parentColor parentKey
        (.node childColor childKey left middle) right)
      (.node childColor childKey left
        (.node parentColor parentKey middle right)) := by
  intro key
  simp [Tree.keys, or_assoc, or_left_comm, or_comm]

theorem left_preservesBST {parentColor childColor : Color}
    {parentKey childKey : Rat} {left middle right : Tree}
    (ordered : BST
      (.node parentColor parentKey left
        (.node childColor childKey middle right))) :
    BST
      (.node childColor childKey
        (.node parentColor parentKey left middle) right) := by
  rcases ordered with ⟨leftBST, childBST, leftLtParent, parentLtChildTree⟩
  rcases childBST with ⟨middleBST, rightBST, middleLtChild, childLtRight⟩
  have parentLtChild : parentKey < childKey :=
    parentLtChildTree childKey (by simp [Tree.keys])
  refine ⟨⟨leftBST, middleBST, leftLtParent, ?_⟩,
    rightBST, ?_, childLtRight⟩
  · intro key member
    exact parentLtChildTree key (by simp [Tree.keys, member])
  · intro key member
    simp only [Tree.keys, List.mem_cons, List.mem_append] at member
    rcases member with equal | inLeft | inMiddle
    · subst key
      exact parentLtChild
    · have keyLtParent := leftLtParent key inLeft
      grind
    · exact middleLtChild key inMiddle

theorem right_preservesBST {parentColor childColor : Color}
    {parentKey childKey : Rat} {left middle right : Tree}
    (ordered : BST
      (.node parentColor parentKey
        (.node childColor childKey left middle) right)) :
    BST
      (.node childColor childKey left
        (.node parentColor parentKey middle right)) := by
  rcases ordered with ⟨childBST, rightBST, childTreeLtParent, parentLtRight⟩
  rcases childBST with ⟨leftBST, middleBST, leftLtChild, childLtMiddle⟩
  have childLtParent : childKey < parentKey :=
    childTreeLtParent childKey (by simp [Tree.keys])
  refine ⟨leftBST, ⟨middleBST, rightBST, ?_, parentLtRight⟩,
    leftLtChild, ?_⟩
  · intro key member
    exact childTreeLtParent key (by simp [Tree.keys, member])
  · intro key member
    simp only [Tree.keys, List.mem_cons, List.mem_append] at member
    rcases member with equal | inMiddle | inRight
    · subst key
      exact childLtParent
    · exact childLtMiddle key inMiddle
    · have parentLtKey := parentLtRight key inRight
      grind

end RedBlackRat.CLRS
