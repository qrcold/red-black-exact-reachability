import RedBlackRat.CLRS.DeleteState

namespace RedBlackRat.CLRS

/-- One genuine small step of bottom-up CLRS deletion.  The `fixup` focus is
    the node carrying the black-height deficit; NIL is represented by
    `Tree.nil` together with its cursor, so left and right NIL occurrences
    remain distinguishable. -/
inductive DeleteStep : DeleteState → DeleteState → Prop where
  | descendLeft {key parentKey color left right outer}
      (less : key < parentKey) :
      DeleteStep
        ⟨key, .node color parentKey left right, outer, .search⟩
        ⟨key, left, Frame.left color parentKey right :: outer, .search⟩
  | descendRight {key parentKey color left right outer}
      (less : parentKey < key) :
      DeleteStep
        ⟨key, .node color parentKey left right, outer, .search⟩
        ⟨key, right, Frame.right color parentKey left :: outer, .search⟩

  /-- A missing key is the standard no-op deletion. -/
  | notFound {key outer} :
      DeleteStep
        ⟨key, .nil, outer, .search⟩
        ⟨key, Cursor.plug outer .nil, [], .rootFinalize⟩

  /- Target with no left child: transplant its right child. -/
  | eraseNoLeftRed {key right outer} :
      DeleteStep
        ⟨key, .node .red key .nil right, outer, .search⟩
        ⟨key, Cursor.plug outer right, [], .rootFinalize⟩
  | eraseNoLeftBlack {key right outer} :
      DeleteStep
        ⟨key, .node .black key .nil right, outer, .search⟩
        ⟨key, right, outer, .fixup⟩

  /- Target with a non-NIL left child and no right child. -/
  | eraseNoRightRed {key leftColor leftKey leftLeft leftRight outer} :
      DeleteStep
        ⟨key,
          .node .red key
            (.node leftColor leftKey leftLeft leftRight) .nil,
          outer, .search⟩
        ⟨key,
          Cursor.plug outer (.node leftColor leftKey leftLeft leftRight),
          [], .rootFinalize⟩
  | eraseNoRightBlack {key leftColor leftKey leftLeft leftRight outer} :
      DeleteStep
        ⟨key,
          .node .black key
            (.node leftColor leftKey leftLeft leftRight) .nil,
          outer, .search⟩
        ⟨key, .node leftColor leftKey leftLeft leftRight,
          outer, .fixup⟩

  /-- With two non-NIL children, suspend the target and begin the standard
      search for the minimum of its right subtree. -/
  | seekSuccessor {key targetColor
      leftColor leftKey leftLeft leftRight
      rightColor rightKey rightLeft rightRight outer} :
      DeleteStep
        ⟨key,
          .node targetColor key
            (.node leftColor leftKey leftLeft leftRight)
            (.node rightColor rightKey rightLeft rightRight),
          outer, .search⟩
        ⟨key, .node rightColor rightKey rightLeft rightRight, [],
          .successor targetColor
            (.node leftColor leftKey leftLeft leftRight) outer⟩

  | successorLeft {key targetColor targetLeft targetOuter
      successorKey successorColor
      leftColor leftKey leftLeft leftRight right inner} :
      DeleteStep
        ⟨key,
          .node successorColor successorKey
            (.node leftColor leftKey leftLeft leftRight) right,
          inner, .successor targetColor targetLeft targetOuter⟩
        ⟨key, .node leftColor leftKey leftLeft leftRight,
          Frame.left successorColor successorKey right :: inner,
          .successor targetColor targetLeft targetOuter⟩

  /-- Remove the successor, transplant its right child, and move the
      successor key to the suspended target. -/
  | removeSuccessorRed {key targetColor targetLeft targetOuter
      successorKey successorRight inner} :
      DeleteStep
        ⟨key, .node .red successorKey .nil successorRight, inner,
          .successor targetColor targetLeft targetOuter⟩
        ⟨key,
          Cursor.plug
            (inner ++ Frame.right targetColor successorKey targetLeft ::
              targetOuter)
            successorRight,
          [], .rootFinalize⟩
  | removeSuccessorBlack {key targetColor targetLeft targetOuter
      successorKey successorRight inner} :
      DeleteStep
        ⟨key, .node .black successorKey .nil successorRight, inner,
          .successor targetColor targetLeft targetOuter⟩
        ⟨key, successorRight,
          inner ++ Frame.right targetColor successorKey targetLeft ::
            targetOuter,
          .fixup⟩

  /- The while-loop guard is false at the root or at a red focus. -/
  | fixupAtRoot {key focus} :
      DeleteStep
        ⟨key, focus, [], .fixup⟩
        ⟨key, focus, [], .rootFinalize⟩
  | fixupRed {key focusKey left right frame outer} :
      DeleteStep
        ⟨key, .node .red focusKey left right, frame :: outer, .fixup⟩
        ⟨key,
          Cursor.plug (frame :: outer) (.node .black focusKey left right),
          [], .rootFinalize⟩

  /- Case 1: red sibling.  Rotate it above the black parent and continue. -/
  | redSiblingLeft {key focus parentKey siblingKey
      siblingLeft siblingRight outer}
      (focusBlack : focus.rootColor = .black) :
      DeleteStep
        ⟨key, focus,
          Frame.left .black parentKey
            (.node .red siblingKey siblingLeft siblingRight) :: outer,
          .fixup⟩
        ⟨key, focus,
          Frame.left .red parentKey siblingLeft ::
          Frame.left .black siblingKey siblingRight :: outer,
          .fixup⟩
  | redSiblingRight {key focus parentKey siblingKey
      siblingLeft siblingRight outer}
      (focusBlack : focus.rootColor = .black) :
      DeleteStep
        ⟨key, focus,
          Frame.right .black parentKey
            (.node .red siblingKey siblingLeft siblingRight) :: outer,
          .fixup⟩
        ⟨key, focus,
          Frame.right .red parentKey siblingRight ::
          Frame.right .black siblingKey siblingLeft :: outer,
          .fixup⟩

  /- Case 2: black sibling with two black children.  Recolor it red and
     propagate the deficit to the parent.  `nil.recolor red = nil`, matching
     the immutable black NIL sentinel. -/
  | blackSiblingChildrenBlackLeft {key focus parentColor parentKey
      sibling outer}
      (focusBlack : focus.rootColor = .black)
      (siblingBlack : sibling.rootColor = .black)
      (nearBlack : sibling.left.rootColor = .black)
      (farBlack : sibling.right.rootColor = .black) :
      DeleteStep
        ⟨key, focus,
          Frame.left parentColor parentKey sibling :: outer, .fixup⟩
        ⟨key,
          .node parentColor parentKey focus (sibling.recolor .red),
          outer, .fixup⟩
  | blackSiblingChildrenBlackRight {key focus parentColor parentKey
      sibling outer}
      (focusBlack : focus.rootColor = .black)
      (siblingBlack : sibling.rootColor = .black)
      (nearBlack : sibling.right.rootColor = .black)
      (farBlack : sibling.left.rootColor = .black) :
      DeleteStep
        ⟨key, focus,
          Frame.right parentColor parentKey sibling :: outer, .fixup⟩
        ⟨key,
          .node parentColor parentKey (sibling.recolor .red) focus,
          outer, .fixup⟩

  /- Case 3: the near nephew is red and the far nephew is black. -/
  | nearRedLeft {key focus parentColor parentKey siblingKey
      nearKey nearLeft nearRight far outer}
      (focusBlack : focus.rootColor = .black)
      (farBlack : far.rootColor = .black) :
      DeleteStep
        ⟨key, focus,
          Frame.left parentColor parentKey
            (.node .black siblingKey
              (.node .red nearKey nearLeft nearRight) far) :: outer,
          .fixup⟩
        ⟨key, focus,
          Frame.left parentColor parentKey
            (.node .black nearKey nearLeft
              (.node .red siblingKey nearRight far)) :: outer,
          .fixup⟩
  | nearRedRight {key focus parentColor parentKey siblingKey
      far nearKey nearLeft nearRight outer}
      (focusBlack : focus.rootColor = .black)
      (farBlack : far.rootColor = .black) :
      DeleteStep
        ⟨key, focus,
          Frame.right parentColor parentKey
            (.node .black siblingKey far
              (.node .red nearKey nearLeft nearRight)) :: outer,
          .fixup⟩
        ⟨key, focus,
          Frame.right parentColor parentKey
            (.node .black nearKey
              (.node .red siblingKey far nearLeft) nearRight) :: outer,
          .fixup⟩

  /- Case 4: the far nephew is red.  Perform the final rotation and end the
     deficit loop. -/
  | farRedLeft {key focus parentColor parentKey siblingKey near
      farKey farLeft farRight outer}
      (focusBlack : focus.rootColor = .black) :
      DeleteStep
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
          [], .rootFinalize⟩
  | farRedRight {key focus parentColor parentKey siblingKey
      farKey farLeft farRight near outer}
      (focusBlack : focus.rootColor = .black) :
      DeleteStep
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
          [], .rootFinalize⟩

  /-- The mandatory final root blackening. -/
  | finalizeRoot {key tree} :
      DeleteStep
        ⟨key, tree, [], .rootFinalize⟩
        ⟨key, tree.recolor .black, [], .done⟩

theorem DeleteStep.deletedKey_eq {before after : DeleteState}
    (step : DeleteStep before after) :
    before.deletedKey = after.deletedKey := by
  cases step <;> rfl

end RedBlackRat.CLRS
