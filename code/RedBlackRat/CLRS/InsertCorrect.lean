import RedBlackRat.CLRS.Insert

namespace RedBlackRat.CLRS

/-- Red-node conditions along a zipper path.  Only the nearest edge may be
    exempted; all siblings and every higher path edge remain fully valid. -/
def RedPathOK (allowNearest : Prop) : Cursor → Tree → Prop
  | [], _ => True
  | frame :: outer, focus =>
      RedChildrenBlack frame.sibling ∧
      (frame.color = .red →
        frame.sibling.rootColor = .black ∧
        (allowNearest ∨ focus.rootColor = .black)) ∧
      RedPathOK False outer (frame.plug focus)

theorem redChildrenBlack_of_path {cursor : Cursor} {focus : Tree}
    (focusOK : RedChildrenBlack focus)
    (pathOK : RedPathOK False cursor focus) :
    RedChildrenBlack (Cursor.plug cursor focus) := by
  induction cursor generalizing focus with
  | nil => exact focusOK
  | cons frame outer ih =>
      rcases pathOK with ⟨siblingOK, edgeOK, outerOK⟩
      have parentOK : RedChildrenBlack (frame.plug focus) := by
        cases frame with
        | mk side color parent sibling =>
            cases side <;> simp only [Frame.plug, RedChildrenBlack]
            · refine ⟨focusOK, siblingOK, ?_⟩
              intro red
              exact ⟨(edgeOK red).2.resolve_left id, (edgeOK red).1⟩
            · refine ⟨siblingOK, focusOK, ?_⟩
              intro red
              exact ⟨(edgeOK red).1, (edgeOK red).2.resolve_left id⟩
      exact ih parentOK outerOK

theorem redChildrenBlack_of_blackParent {frame : Frame} {outer : Cursor}
    {focus : Tree} (parentBlack : frame.color = .black)
    (focusOK : RedChildrenBlack focus)
    (pathOK : RedPathOK True (frame :: outer) focus) :
    RedChildrenBlack (Cursor.plug (frame :: outer) focus) := by
  rcases pathOK with ⟨siblingOK, edgeOK, outerOK⟩
  apply redChildrenBlack_of_path focusOK
  exact ⟨siblingOK, by intro red; rw [parentBlack] at red; contradiction,
    outerOK⟩

/-- The standard insertion-fixup invariant.  The only permitted red-red edge
    is from the nearest zipper frame to the red focus. -/
structure FixupInvariant (state : InsertState) : Prop where
  phase : state.phase = .fixup
  focusRed : state.focus.rootColor = .red
  focusOK : RedChildrenBlack state.focus
  pathOK : RedPathOK True state.cursor state.focus
  ordered : BST state.whole
  balanced : ∃ height, BlackHeight state.whole height

/-- During descent the whole tree is still the input RB tree, while the
    cursor records the exact BST interval containing the fresh key. -/
structure DescentInvariant (state : InsertState) : Prop where
  phase : state.phase = .descend
  legal : RBTree state.whole
  localized : ∃ interval,
    Cursor.FitsAt state.cursor interval state.focus ∧
    interval.Contains state.insertedKey

/-- After the fixup loop stops, only the mandatory root-black assignment
    remains. -/
structure FinalizeInvariant (state : InsertState) : Prop where
  phase : state.phase = .rootFinalize
  ordered : BST state.whole
  redChildren : RedChildrenBlack state.whole
  balanced : ∃ height, BlackHeight state.whole height

structure DoneInvariant (state : InsertState) : Prop where
  phase : state.phase = .done
  legal : RBTree state.whole

inductive InsertInvariant : InsertState → Prop where
  | descend {state} : DescentInvariant state → InsertInvariant state
  | fixup {state} : FixupInvariant state → InsertInvariant state
  | finalize {state} : FinalizeInvariant state → InsertInvariant state
  | done {state} : DoneInvariant state → InsertInvariant state

theorem redPathOK_relax {cursor : Cursor} {focus : Tree}
    (pathOK : RedPathOK False cursor focus) :
    RedPathOK True cursor focus := by
  cases cursor with
  | nil => trivial
  | cons frame outer =>
      rcases pathOK with ⟨siblingOK, edgeOK, outerOK⟩
      exact ⟨siblingOK, by intro red; exact ⟨(edgeOK red).1,
        Or.inl trivial⟩, outerOK⟩

theorem redPathOK_of_plug {cursor : Cursor} {focus : Tree}
    (wholeOK : RedChildrenBlack (Cursor.plug cursor focus)) :
    RedChildrenBlack focus ∧ RedPathOK False cursor focus := by
  induction cursor generalizing focus with
  | nil => exact ⟨wholeOK, trivial⟩
  | cons frame outer ih =>
      rcases ih wholeOK with ⟨parentOK, outerOK⟩
      cases frame with
      | mk side color parent sibling =>
          cases side with
          | left =>
              rcases parentOK with ⟨focusOK, siblingOK, edgeOK⟩
              exact ⟨focusOK, siblingOK,
                by intro red; exact ⟨(edgeOK red).2,
                  Or.inr (edgeOK red).1⟩,
                outerOK⟩
          | right =>
              rcases parentOK with ⟨siblingOK, focusOK, edgeOK⟩
              exact ⟨focusOK, siblingOK,
                by intro red; exact ⟨(edgeOK red).1,
                  Or.inr (edgeOK red).2⟩,
                outerOK⟩

theorem redPathOK_congr {allowNearest : Prop} {cursor : Cursor}
    {before after : Tree} (sameRoot : before.rootColor = after.rootColor)
    (pathOK : RedPathOK allowNearest cursor before) :
    RedPathOK allowNearest cursor after := by
  induction cursor generalizing allowNearest before after with
  | nil => trivial
  | cons frame outer ih =>
      rcases pathOK with ⟨siblingOK, edgeOK, outerOK⟩
      refine ⟨siblingOK, ?_, ih (before := frame.plug before)
        (after := frame.plug after) (by
          cases frame with
          | mk side color parent sibling => cases side <;> rfl)
        outerOK⟩
      intro red
      rcases edgeOK red with ⟨siblingBlack, allowed⟩
      refine ⟨siblingBlack, ?_⟩
      rcases allowed with nearest | beforeBlack
      · exact Or.inl nearest
      · exact Or.inr (sameRoot.symm.trans beforeBlack)

theorem redPathOK_replaceNearest {cursor : Cursor} {before after : Tree}
    (pathOK : RedPathOK True cursor before) :
    RedPathOK True cursor after := by
  cases cursor with
  | nil => trivial
  | cons frame outer =>
      rcases pathOK with ⟨siblingOK, edgeOK, outerOK⟩
      exact ⟨siblingOK, by intro red; exact ⟨(edgeOK red).1, Or.inl trivial⟩,
        redPathOK_congr (by
          cases frame with
          | mk side color parent sibling => cases side <;> rfl) outerOK⟩

theorem redPathOK_blackenFocus {cursor : Cursor} {focus : Tree}
    (pathOK : RedPathOK True cursor focus) :
    RedPathOK False cursor (focus.recolor .black) := by
  cases cursor with
  | nil => trivial
  | cons frame outer =>
      rcases pathOK with ⟨siblingOK, edgeOK, outerOK⟩
      refine ⟨siblingOK, ?_, ?_⟩
      · intro red
        exact ⟨(edgeOK red).1, Or.inr (by cases focus <;> rfl)⟩
      · exact redPathOK_congr
          (by
            cases frame with
            | mk side color parent sibling => cases side <;> rfl) outerOK

theorem DescentInvariant.start {tree : Tree} {key : Rat}
    (legal : RBTree tree) :
    DescentInvariant (InsertState.start tree key) := by
  refine ⟨rfl, legal, .unbounded, Cursor.FitsAt.root (Fits.unbounded tree), ?_⟩
  exact ⟨trivial, trivial⟩

theorem DescentInvariant.descendLeft {key parentKey color left right outer}
    (invariant : DescentInvariant
      ⟨key, .node color parentKey left right, outer, .descend⟩)
    (less : key < parentKey) :
    DescentInvariant
      ⟨key, left, Frame.left color parentKey right :: outer, .descend⟩ := by
  rcases invariant.localized with ⟨interval, localized, keyFits⟩
  have localBST : BST (.node color parentKey left right) :=
    Cursor.bst_focus invariant.legal.1.1
  rcases localized.descendLeft localBST keyFits less with
    ⟨localized', keyFits'⟩
  exact ⟨rfl, invariant.legal, interval.leftOf parentKey,
    localized', keyFits'⟩

theorem DescentInvariant.descendRight {key parentKey color left right outer}
    (invariant : DescentInvariant
      ⟨key, .node color parentKey left right, outer, .descend⟩)
    (less : parentKey < key) :
    DescentInvariant
      ⟨key, right, Frame.right color parentKey left :: outer, .descend⟩ := by
  rcases invariant.localized with ⟨interval, localized, keyFits⟩
  have localBST : BST (.node color parentKey left right) :=
    Cursor.bst_focus invariant.legal.1.1
  rcases localized.descendRight localBST keyFits less with
    ⟨localized', keyFits'⟩
  exact ⟨rfl, invariant.legal, interval.rightOf parentKey,
    localized', keyFits'⟩

theorem nil_to_redLeaf_preservesBlackHeight (key : Rat) :
    ∀ height, BlackHeight .nil height →
      BlackHeight (.node .red key .nil .nil) height := by
  intro height blackHeight
  cases blackHeight
  exact BlackHeight.red .nil .nil

theorem DescentInvariant.place {key : Rat} {outer : Cursor}
    (invariant : DescentInvariant ⟨key, .nil, outer, .descend⟩) :
    FixupInvariant
      ⟨key, .node .red key .nil .nil, outer, .fixup⟩ := by
  rcases invariant.localized with ⟨interval, localized, keyFits⟩
  have newFits : Fits interval (.node .red key .nil .nil) := by
    exact Fits.node keyFits
      (by intro child member; exact False.elim (by simpa [Tree.keys] using member))
      (by intro child member; exact False.elim (by simpa [Tree.keys] using member))
  have newBST : BST
      (Cursor.plug outer (.node .red key .nil .nil)) :=
    localized.replaceBST invariant.legal.1.1
      (by exact ⟨trivial, trivial,
        by intro child member; exact False.elim (by simpa [Tree.keys] using member),
        by intro child member; exact False.elim (by simpa [Tree.keys] using member)⟩)
      newFits
  rcases redPathOK_of_plug invariant.legal.1.2.1 with
    ⟨_, pathOK⟩
  rcases invariant.legal.1.2.2 with ⟨height, blackHeight⟩
  exact ⟨rfl, rfl, by simp [RedChildrenBlack, Tree.rootColor],
    redPathOK_replaceNearest (redPathOK_relax pathOK), newBST,
    ⟨height, Cursor.plug_preservesBlackHeight
      (nil_to_redLeaf_preservesBlackHeight key) height blackHeight⟩⟩

theorem FixupInvariant.atRoot {key : Rat} {focus : Tree}
    (invariant : FixupInvariant ⟨key, focus, [], .fixup⟩) :
    FinalizeInvariant ⟨key, focus, [], .rootFinalize⟩ := by
  exact ⟨rfl, invariant.ordered, invariant.focusOK, invariant.balanced⟩

theorem FixupInvariant.parentBlack {key : Rat} {focus : Tree}
    {side : Side} {parentKey : Rat} {sibling : Tree} {outer : Cursor}
    (invariant : FixupInvariant
      ⟨key, focus, ⟨side, .black, parentKey, sibling⟩ :: outer,
        .fixup⟩) :
    FinalizeInvariant
      ⟨key,
        Cursor.plug outer
          ((⟨side, .black, parentKey, sibling⟩ : Frame).plug focus),
        [], .rootFinalize⟩ := by
  exact ⟨rfl, invariant.ordered,
    redChildrenBlack_of_blackParent rfl invariant.focusOK invariant.pathOK,
    invariant.balanced⟩

theorem blackHeight_recolorBlack_exists {tree : Tree}
    (balanced : ∃ height, BlackHeight tree height) :
    ∃ height, BlackHeight (tree.recolor .black) height := by
  rcases balanced with ⟨height, blackHeight⟩
  cases tree with
  | nil => exact ⟨0, .nil⟩
  | node color key left right =>
      cases blackHeight with
      | red leftHeight rightHeight =>
          exact ⟨_, .black leftHeight rightHeight⟩
      | black leftHeight rightHeight =>
          exact ⟨_, .black leftHeight rightHeight⟩

theorem FinalizeInvariant.finalizeRoot {key : Rat} {tree : Tree}
    (invariant : FinalizeInvariant ⟨key, tree, [], .rootFinalize⟩) :
    DoneInvariant ⟨key, tree.recolor .black, [], .done⟩ := by
  refine ⟨rfl, ⟨BST.recolor invariant.ordered .black,
    invariant.redChildren.recolorBlack,
    blackHeight_recolorBlack_exists invariant.balanced⟩, ?_⟩
  cases tree <;> rfl

theorem recolorBlack_rootColor (tree : Tree) :
    (tree.recolor .black).rootColor = .black := by
  cases tree <;> rfl

theorem Tree.recolor_black_eq_of_rootColor {tree : Tree}
    (rootBlack : tree.rootColor = .black) :
    tree.recolor .black = tree := by
  cases tree with
  | nil => rfl
  | node color key left right =>
      simp only [Tree.rootColor] at rootBlack
      subst color
      rfl

theorem redChildrenBlack_frameBlack {frame : Frame} {focus : Tree}
    (focusOK : RedChildrenBlack focus)
    (siblingOK : RedChildrenBlack frame.sibling) :
    RedChildrenBlack ((frame.plug focus).recolor .black) := by
  cases frame with
  | mk side color parent sibling =>
      cases side with
      | left => exact ⟨focusOK, siblingOK, by simp⟩
      | right => exact ⟨siblingOK, focusOK, by simp⟩

theorem bst_recolorChildren {color newColor leftColor rightColor : Color}
    {key : Rat} {left right : Tree}
    (ordered : BST (.node color key left right)) :
    BST (.node newColor key (left.recolor leftColor) (right.recolor rightColor)) := by
  refine ⟨BST.recolor ordered.1 leftColor,
    BST.recolor ordered.2.1 rightColor, ?_, ?_⟩
  · intro child member
    exact ordered.2.2.1 child ((Tree.recolor_sameKeys left leftColor child).mpr member)
  · intro child member
    exact ordered.2.2.2 child ((Tree.recolor_sameKeys right rightColor child).mpr member)

theorem node_recolorChildren_sameKeys
    (color newColor leftColor rightColor : Color)
    (key : Rat) (left right : Tree) :
    Tree.SameKeys (.node color key left right)
      (.node newColor key (left.recolor leftColor) (right.recolor rightColor)) := by
  intro memberKey
  simp only [Tree.keys, List.mem_cons, List.mem_append]
  rw [Tree.recolor_sameKeys left leftColor memberKey,
    Tree.recolor_sameKeys right rightColor memberKey]

theorem blackHeight_recolorBlack_of_redRoot {tree : Tree} {height : Nat}
    (rootRed : tree.rootColor = .red)
    (blackHeight : BlackHeight tree height) :
    BlackHeight (tree.recolor .black) (height + 1) := by
  cases tree with
  | nil => simp [Tree.rootColor] at rootRed
  | node color key left right =>
      cases color with
      | red =>
          cases blackHeight with
          | red leftHeight rightHeight =>
              exact .black leftHeight rightHeight
      | black => simp [Tree.rootColor] at rootRed

theorem uncleRedLeft_preservesBlackHeight
    {focus : Tree} {currentSide : Side} {parentKey : Rat}
    {parentSibling : Tree} {grandKey : Rat} {uncle : Tree}
    (focusRed : focus.rootColor = .red)
    (uncleRed : uncle.rootColor = .red) :
    ∀ height,
      BlackHeight
        (.node .black grandKey
          ((⟨currentSide, .red, parentKey, parentSibling⟩ : Frame).plug focus)
          uncle) height →
      BlackHeight
        (.node .red grandKey
          (((⟨currentSide, .red, parentKey, parentSibling⟩ : Frame).plug focus).recolor .black)
          (uncle.recolor .black)) height := by
  intro height blackHeight
  have parentRed :
      (((⟨currentSide, .red, parentKey, parentSibling⟩ : Frame).plug focus).rootColor) =
        .red := by
    cases currentSide <;> rfl
  cases blackHeight with
  | black parentHeight uncleHeight =>
      exact .red
        (blackHeight_recolorBlack_of_redRoot parentRed parentHeight)
        (blackHeight_recolorBlack_of_redRoot uncleRed uncleHeight)

theorem uncleRedRight_preservesBlackHeight
    {focus : Tree} {currentSide : Side} {parentKey : Rat}
    {parentSibling : Tree} {grandKey : Rat} {uncle : Tree}
    (focusRed : focus.rootColor = .red)
    (uncleRed : uncle.rootColor = .red) :
    ∀ height,
      BlackHeight
        (.node .black grandKey uncle
          ((⟨currentSide, .red, parentKey, parentSibling⟩ : Frame).plug focus))
        height →
      BlackHeight
        (.node .red grandKey
          (uncle.recolor .black)
          (((⟨currentSide, .red, parentKey, parentSibling⟩ : Frame).plug focus).recolor .black))
        height := by
  intro height blackHeight
  have parentRed :
      (((⟨currentSide, .red, parentKey, parentSibling⟩ : Frame).plug focus).rootColor) =
        .red := by
    cases currentSide <;> rfl
  cases blackHeight with
  | black uncleHeight parentHeight =>
      exact .red
        (blackHeight_recolorBlack_of_redRoot uncleRed uncleHeight)
        (blackHeight_recolorBlack_of_redRoot parentRed parentHeight)

theorem FixupInvariant.uncleRedLeft
    {key : Rat} {focus : Tree} {currentSide : Side} {parentKey : Rat}
    {parentSibling : Tree} {grandKey : Rat} {uncle : Tree}
    {outer : Cursor}
    (invariant : FixupInvariant
      ⟨key, focus,
        ⟨currentSide, .red, parentKey, parentSibling⟩ ::
        Frame.left .black grandKey uncle :: outer, .fixup⟩)
    (focusRed : focus.rootColor = .red)
    (uncleRed : uncle.rootColor = .red) :
    FixupInvariant
      ⟨key,
        .node .red grandKey
          (((⟨currentSide, .red, parentKey, parentSibling⟩ : Frame).plug focus).recolor .black)
          (uncle.recolor .black),
        outer, .fixup⟩ := by
  rcases invariant.pathOK with
    ⟨parentSiblingOK, parentEdge, uncleOK, grandEdge, outerOK⟩
  have newFocusOK : RedChildrenBlack
      (.node .red grandKey
        (((⟨currentSide, .red, parentKey, parentSibling⟩ : Frame).plug focus).recolor .black)
        (uncle.recolor .black)) := by
    refine ⟨redChildrenBlack_frameBlack invariant.focusOK parentSiblingOK,
      uncleOK.recolorBlack, ?_⟩
    intro red
    exact ⟨recolorBlack_rootColor _, recolorBlack_rootColor _⟩
  have oldLocalBST : BST
      (.node .black grandKey
        ((⟨currentSide, .red, parentKey, parentSibling⟩ : Frame).plug focus)
        uncle) := Cursor.bst_focus invariant.ordered
  have newLocalBST : BST
      (.node .red grandKey
        (((⟨currentSide, .red, parentKey, parentSibling⟩ : Frame).plug focus).recolor .black)
        (uncle.recolor .black)) :=
    bst_recolorChildren oldLocalBST
  have sameLocal : Tree.SameKeys
      (.node .black grandKey
        ((⟨currentSide, .red, parentKey, parentSibling⟩ : Frame).plug focus)
        uncle)
      (.node .red grandKey
        (((⟨currentSide, .red, parentKey, parentSibling⟩ : Frame).plug focus).recolor .black)
        (uncle.recolor .black)) :=
    node_recolorChildren_sameKeys _ _ _ _ _ _ _
  rcases invariant.balanced with ⟨height, blackHeight⟩
  exact ⟨rfl, rfl, newFocusOK,
    redPathOK_replaceNearest (redPathOK_relax outerOK),
    Cursor.replaceBST invariant.ordered newLocalBST sameLocal,
    ⟨height, Cursor.plug_preservesBlackHeight
      (uncleRedLeft_preservesBlackHeight focusRed uncleRed)
      height blackHeight⟩⟩

theorem FixupInvariant.uncleRedRight
    {key : Rat} {focus : Tree} {currentSide : Side} {parentKey : Rat}
    {parentSibling : Tree} {grandKey : Rat} {uncle : Tree}
    {outer : Cursor}
    (invariant : FixupInvariant
      ⟨key, focus,
        ⟨currentSide, .red, parentKey, parentSibling⟩ ::
        Frame.right .black grandKey uncle :: outer, .fixup⟩)
    (focusRed : focus.rootColor = .red)
    (uncleRed : uncle.rootColor = .red) :
    FixupInvariant
      ⟨key,
        .node .red grandKey
          (uncle.recolor .black)
          (((⟨currentSide, .red, parentKey, parentSibling⟩ : Frame).plug focus).recolor .black),
        outer, .fixup⟩ := by
  rcases invariant.pathOK with
    ⟨parentSiblingOK, parentEdge, uncleOK, grandEdge, outerOK⟩
  have newFocusOK : RedChildrenBlack
      (.node .red grandKey
        (uncle.recolor .black)
        (((⟨currentSide, .red, parentKey, parentSibling⟩ : Frame).plug focus).recolor .black)) := by
    refine ⟨uncleOK.recolorBlack,
      redChildrenBlack_frameBlack invariant.focusOK parentSiblingOK, ?_⟩
    intro red
    exact ⟨recolorBlack_rootColor _, recolorBlack_rootColor _⟩
  have oldLocalBST : BST
      (.node .black grandKey uncle
        ((⟨currentSide, .red, parentKey, parentSibling⟩ : Frame).plug focus)) :=
    Cursor.bst_focus invariant.ordered
  have newLocalBST : BST
      (.node .red grandKey
        (uncle.recolor .black)
        (((⟨currentSide, .red, parentKey, parentSibling⟩ : Frame).plug focus).recolor .black)) :=
    bst_recolorChildren oldLocalBST
  have sameLocal : Tree.SameKeys
      (.node .black grandKey uncle
        ((⟨currentSide, .red, parentKey, parentSibling⟩ : Frame).plug focus))
      (.node .red grandKey
        (uncle.recolor .black)
        (((⟨currentSide, .red, parentKey, parentSibling⟩ : Frame).plug focus).recolor .black)) :=
    node_recolorChildren_sameKeys _ _ _ _ _ _ _
  rcases invariant.balanced with ⟨height, blackHeight⟩
  exact ⟨rfl, rfl, newFocusOK,
    redPathOK_replaceNearest (redPathOK_relax outerOK),
    Cursor.replaceBST invariant.ordered newLocalBST sameLocal,
    ⟨height, Cursor.plug_preservesBlackHeight
      (uncleRedRight_preservesBlackHeight focusRed uncleRed)
      height blackHeight⟩⟩

theorem triangleLeft_preservesBlackHeight
    {zKey parentKey grandKey : Rat} {zLeft zRight parentLeft uncle : Tree} :
    ∀ height,
      BlackHeight
        (.node .black grandKey
          (.node .red parentKey parentLeft
            (.node .red zKey zLeft zRight)) uncle) height →
      BlackHeight
        (.node .black grandKey
          (.node .red zKey
            (.node .red parentKey parentLeft zLeft) zRight) uncle) height := by
  intro height blackHeight
  cases blackHeight with
  | black parentHeight uncleHeight =>
      cases parentHeight with
      | red parentLeftHeight focusHeight =>
          cases focusHeight with
          | red zLeftHeight zRightHeight =>
              exact .black
                (.red (.red parentLeftHeight zLeftHeight) zRightHeight)
                uncleHeight

theorem triangleRight_preservesBlackHeight
    {zKey parentKey grandKey : Rat} {zLeft zRight parentRight uncle : Tree} :
    ∀ height,
      BlackHeight
        (.node .black grandKey uncle
          (.node .red parentKey
            (.node .red zKey zLeft zRight) parentRight)) height →
      BlackHeight
        (.node .black grandKey uncle
          (.node .red zKey zLeft
            (.node .red parentKey zRight parentRight))) height := by
  intro height blackHeight
  cases blackHeight with
  | black uncleHeight parentHeight =>
      cases parentHeight with
      | red focusHeight parentRightHeight =>
          cases focusHeight with
          | red zLeftHeight zRightHeight =>
              exact .black uncleHeight
                (.red zLeftHeight (.red zRightHeight parentRightHeight))

theorem FixupInvariant.triangleLeft
    {key zKey : Rat} {zLeft zRight : Tree} {parentKey : Rat}
    {parentLeft : Tree} {grandKey : Rat} {uncle : Tree} {outer : Cursor}
    (invariant : FixupInvariant
      ⟨key, .node .red zKey zLeft zRight,
        Frame.right .red parentKey parentLeft ::
        Frame.left .black grandKey uncle :: outer, .fixup⟩) :
    FixupInvariant
      ⟨key, .node .red parentKey parentLeft zLeft,
        Frame.left .red zKey zRight ::
        Frame.left .black grandKey uncle :: outer, .fixup⟩ := by
  rcases invariant.focusOK with ⟨zLeftOK, zRightOK, zChildrenBlack⟩
  rcases invariant.pathOK with
    ⟨parentLeftOK, parentEdge, uncleOK, grandEdge, outerOK⟩
  have parentLeftBlack := (parentEdge rfl).1
  have zLeftBlack := (zChildrenBlack rfl).1
  have zRightBlack := (zChildrenBlack rfl).2
  have newFocusOK : RedChildrenBlack
      (.node .red parentKey parentLeft zLeft) := by
    refine ⟨parentLeftOK, zLeftOK, ?_⟩
    intro red
    exact ⟨parentLeftBlack, zLeftBlack⟩
  have newPathOK : RedPathOK True
      (Frame.left .red zKey zRight ::
        Frame.left .black grandKey uncle :: outer)
      (.node .red parentKey parentLeft zLeft) := by
    refine ⟨zRightOK, ?_, uncleOK, ?_,
      redPathOK_congr
        (before := .node .black grandKey
          (.node .red parentKey parentLeft (.node .red zKey zLeft zRight))
          uncle)
        (after := .node .black grandKey
          (.node .red zKey (.node .red parentKey parentLeft zLeft) zRight)
          uncle) rfl outerOK⟩
    · intro red
      exact ⟨zRightBlack, Or.inl trivial⟩
    · intro red
      contradiction
  have oldGrandBST : BST
      (.node .black grandKey
        (.node .red parentKey parentLeft (.node .red zKey zLeft zRight))
        uncle) := Cursor.bst_focus invariant.ordered
  have innerSame : Tree.SameKeys
      (.node .red parentKey parentLeft (.node .red zKey zLeft zRight))
      (.node .red zKey (.node .red parentKey parentLeft zLeft) zRight) :=
    left_sameKeys _ _ _ _ _ _ _
  have newInnerBST : BST
      (.node .red zKey (.node .red parentKey parentLeft zLeft) zRight) :=
    left_preservesBST oldGrandBST.1
  have newGrandBST : BST
      (.node .black grandKey
        (.node .red zKey (.node .red parentKey parentLeft zLeft) zRight)
        uncle) :=
    (Frame.left .black grandKey uncle).replaceBST oldGrandBST
      newInnerBST innerSame
  have sameGrand : Tree.SameKeys
      (.node .black grandKey
        (.node .red parentKey parentLeft (.node .red zKey zLeft zRight))
        uncle)
      (.node .black grandKey
        (.node .red zKey (.node .red parentKey parentLeft zLeft) zRight)
        uncle) := (Frame.left .black grandKey uncle).plug_sameKeys innerSame
  rcases invariant.balanced with ⟨height, blackHeight⟩
  exact ⟨rfl, rfl, newFocusOK, newPathOK,
    Cursor.replaceBST (cursor := outer)
      (before := .node .black grandKey
        (.node .red parentKey parentLeft (.node .red zKey zLeft zRight))
        uncle)
      (after := .node .black grandKey
        (.node .red zKey (.node .red parentKey parentLeft zLeft) zRight)
        uncle)
      invariant.ordered newGrandBST sameGrand,
    ⟨height, Cursor.plug_preservesBlackHeight
      triangleLeft_preservesBlackHeight height blackHeight⟩⟩

theorem FixupInvariant.triangleRight
    {key zKey : Rat} {zLeft zRight : Tree} {parentKey : Rat}
    {parentRight : Tree} {grandKey : Rat} {uncle : Tree} {outer : Cursor}
    (invariant : FixupInvariant
      ⟨key, .node .red zKey zLeft zRight,
        Frame.left .red parentKey parentRight ::
        Frame.right .black grandKey uncle :: outer, .fixup⟩) :
    FixupInvariant
      ⟨key, .node .red parentKey zRight parentRight,
        Frame.right .red zKey zLeft ::
        Frame.right .black grandKey uncle :: outer, .fixup⟩ := by
  rcases invariant.focusOK with ⟨zLeftOK, zRightOK, zChildrenBlack⟩
  rcases invariant.pathOK with
    ⟨parentRightOK, parentEdge, uncleOK, grandEdge, outerOK⟩
  have parentRightBlack := (parentEdge rfl).1
  have zLeftBlack := (zChildrenBlack rfl).1
  have zRightBlack := (zChildrenBlack rfl).2
  have newFocusOK : RedChildrenBlack
      (.node .red parentKey zRight parentRight) := by
    refine ⟨zRightOK, parentRightOK, ?_⟩
    intro red
    exact ⟨zRightBlack, parentRightBlack⟩
  have newPathOK : RedPathOK True
      (Frame.right .red zKey zLeft ::
        Frame.right .black grandKey uncle :: outer)
      (.node .red parentKey zRight parentRight) := by
    refine ⟨zLeftOK, ?_, uncleOK, ?_,
      redPathOK_congr
        (before := .node .black grandKey uncle
          (.node .red parentKey (.node .red zKey zLeft zRight) parentRight))
        (after := .node .black grandKey uncle
          (.node .red zKey zLeft (.node .red parentKey zRight parentRight)))
        rfl outerOK⟩
    · intro red
      exact ⟨zLeftBlack, Or.inl trivial⟩
    · intro red
      contradiction
  have oldGrandBST : BST
      (.node .black grandKey uncle
        (.node .red parentKey (.node .red zKey zLeft zRight) parentRight)) :=
    Cursor.bst_focus invariant.ordered
  have innerSame : Tree.SameKeys
      (.node .red parentKey (.node .red zKey zLeft zRight) parentRight)
      (.node .red zKey zLeft (.node .red parentKey zRight parentRight)) :=
    right_sameKeys _ _ _ _ _ _ _
  have newInnerBST : BST
      (.node .red zKey zLeft (.node .red parentKey zRight parentRight)) :=
    right_preservesBST oldGrandBST.2.1
  have newGrandBST : BST
      (.node .black grandKey uncle
        (.node .red zKey zLeft (.node .red parentKey zRight parentRight))) :=
    (Frame.right .black grandKey uncle).replaceBST oldGrandBST
      newInnerBST innerSame
  have sameGrand : Tree.SameKeys
      (.node .black grandKey uncle
        (.node .red parentKey (.node .red zKey zLeft zRight) parentRight))
      (.node .black grandKey uncle
        (.node .red zKey zLeft (.node .red parentKey zRight parentRight))) :=
    (Frame.right .black grandKey uncle).plug_sameKeys innerSame
  rcases invariant.balanced with ⟨height, blackHeight⟩
  exact ⟨rfl, rfl, newFocusOK, newPathOK,
    Cursor.replaceBST (cursor := outer)
      (before := .node .black grandKey uncle
        (.node .red parentKey (.node .red zKey zLeft zRight) parentRight))
      (after := .node .black grandKey uncle
        (.node .red zKey zLeft (.node .red parentKey zRight parentRight)))
      invariant.ordered newGrandBST sameGrand,
    ⟨height, Cursor.plug_preservesBlackHeight
      triangleRight_preservesBlackHeight height blackHeight⟩⟩

theorem lineLeft_preservesBlackHeight
    {focus parentRight uncle : Tree} {parentKey grandKey : Rat} :
    ∀ height,
      BlackHeight
        (.node .black grandKey
          (.node .red parentKey focus parentRight) uncle) height →
      BlackHeight
        (.node .black parentKey focus
          (.node .red grandKey parentRight uncle)) height := by
  intro height blackHeight
  cases blackHeight with
  | black parentHeight uncleHeight =>
      cases parentHeight with
      | red focusHeight parentRightHeight =>
          exact .black focusHeight (.red parentRightHeight uncleHeight)

theorem FixupInvariant.lineLeft
    {key : Rat} {focus : Tree} {parentKey : Rat} {parentRight : Tree}
    {grandKey : Rat} {uncle : Tree} {outer : Cursor}
    (invariant : FixupInvariant
      ⟨key, focus,
        Frame.left .red parentKey parentRight ::
        Frame.left .black grandKey uncle :: outer, .fixup⟩)
    (focusRed : focus.rootColor = .red)
    (uncleBlack : uncle.rootColor = .black) :
    FixupInvariant
      ⟨key, focus,
        Frame.left .black parentKey
          (.node .red grandKey parentRight uncle) :: outer, .fixup⟩ := by
  rcases invariant.pathOK with
    ⟨parentRightOK, parentEdge, uncleOK, grandEdge, outerOK⟩
  have parentRightBlack := (parentEdge rfl).1
  have newSiblingOK : RedChildrenBlack
      (.node .red grandKey parentRight uncle) := by
    refine ⟨parentRightOK, uncleOK, ?_⟩
    intro red
    exact ⟨parentRightBlack, uncleBlack⟩
  have newPathOK : RedPathOK True
      (Frame.left .black parentKey
        (.node .red grandKey parentRight uncle) :: outer) focus := by
    refine ⟨newSiblingOK, ?_,
      redPathOK_congr
        (before := .node .black grandKey
          (.node .red parentKey focus parentRight) uncle)
        (after := .node .black parentKey focus
          (.node .red grandKey parentRight uncle))
        rfl outerOK⟩
    intro red
    contradiction
  have oldLocalBST : BST
      (.node .black grandKey
        (.node .red parentKey focus parentRight) uncle) :=
    Cursor.bst_focus invariant.ordered
  have newLocalBST : BST
      (.node .black parentKey focus
        (.node .red grandKey parentRight uncle)) := by
    simpa only [BST, Tree.keys] using right_preservesBST oldLocalBST
  have sameLocal : Tree.SameKeys
      (.node .black grandKey
        (.node .red parentKey focus parentRight) uncle)
      (.node .black parentKey focus
        (.node .red grandKey parentRight uncle)) := by
    simpa only [Tree.SameKeys, Tree.keys] using
      (right_sameKeys .black .red grandKey parentKey
        focus parentRight uncle)
  rcases invariant.balanced with ⟨height, blackHeight⟩
  exact ⟨rfl, focusRed, invariant.focusOK, newPathOK,
    Cursor.replaceBST (cursor := outer)
      (before := .node .black grandKey
        (.node .red parentKey focus parentRight) uncle)
      (after := .node .black parentKey focus
        (.node .red grandKey parentRight uncle))
      invariant.ordered newLocalBST sameLocal,
    ⟨height, Cursor.plug_preservesBlackHeight
      lineLeft_preservesBlackHeight height blackHeight⟩⟩

theorem lineRight_preservesBlackHeight
    {focus parentLeft uncle : Tree} {parentKey grandKey : Rat} :
    ∀ height,
      BlackHeight
        (.node .black grandKey uncle
          (.node .red parentKey parentLeft focus)) height →
      BlackHeight
        (.node .black parentKey
          (.node .red grandKey uncle parentLeft) focus) height := by
  intro height blackHeight
  cases blackHeight with
  | black uncleHeight parentHeight =>
      cases parentHeight with
      | red parentLeftHeight focusHeight =>
          exact .black (.red uncleHeight parentLeftHeight) focusHeight

theorem FixupInvariant.lineRight
    {key : Rat} {focus : Tree} {parentKey : Rat} {parentLeft : Tree}
    {grandKey : Rat} {uncle : Tree} {outer : Cursor}
    (invariant : FixupInvariant
      ⟨key, focus,
        Frame.right .red parentKey parentLeft ::
        Frame.right .black grandKey uncle :: outer, .fixup⟩)
    (focusRed : focus.rootColor = .red)
    (uncleBlack : uncle.rootColor = .black) :
    FixupInvariant
      ⟨key, focus,
        Frame.right .black parentKey
          (.node .red grandKey uncle parentLeft) :: outer, .fixup⟩ := by
  rcases invariant.pathOK with
    ⟨parentLeftOK, parentEdge, uncleOK, grandEdge, outerOK⟩
  have parentLeftBlack := (parentEdge rfl).1
  have newSiblingOK : RedChildrenBlack
      (.node .red grandKey uncle parentLeft) := by
    refine ⟨uncleOK, parentLeftOK, ?_⟩
    intro red
    exact ⟨uncleBlack, parentLeftBlack⟩
  have newPathOK : RedPathOK True
      (Frame.right .black parentKey
        (.node .red grandKey uncle parentLeft) :: outer) focus := by
    refine ⟨newSiblingOK, ?_,
      redPathOK_congr
        (before := .node .black grandKey uncle
          (.node .red parentKey parentLeft focus))
        (after := .node .black parentKey
          (.node .red grandKey uncle parentLeft) focus)
        rfl outerOK⟩
    intro red
    contradiction
  have oldLocalBST : BST
      (.node .black grandKey uncle
        (.node .red parentKey parentLeft focus)) :=
    Cursor.bst_focus invariant.ordered
  have newLocalBST : BST
      (.node .black parentKey
        (.node .red grandKey uncle parentLeft) focus) := by
    simpa only [BST, Tree.keys] using left_preservesBST oldLocalBST
  have sameLocal : Tree.SameKeys
      (.node .black grandKey uncle
        (.node .red parentKey parentLeft focus))
      (.node .black parentKey
        (.node .red grandKey uncle parentLeft) focus) := by
    simpa only [Tree.SameKeys, Tree.keys] using
      (left_sameKeys .black .red grandKey parentKey
        uncle parentLeft focus)
  rcases invariant.balanced with ⟨height, blackHeight⟩
  exact ⟨rfl, focusRed, invariant.focusOK, newPathOK,
    Cursor.replaceBST (cursor := outer)
      (before := .node .black grandKey uncle
        (.node .red parentKey parentLeft focus))
      (after := .node .black parentKey
        (.node .red grandKey uncle parentLeft) focus)
      invariant.ordered newLocalBST sameLocal,
    ⟨height, Cursor.plug_preservesBlackHeight
      lineRight_preservesBlackHeight height blackHeight⟩⟩

theorem InsertInvariant.step {before after : InsertState}
    (invariant : InsertInvariant before)
    (step : InsertStep before after) :
    InsertInvariant after := by
  cases step with
  | descendLeft less =>
      cases invariant with
      | descend invariant =>
          exact .descend (invariant.descendLeft less)
      | fixup impossible => cases impossible.phase
      | finalize impossible => cases impossible.phase
      | done impossible => cases impossible.phase
  | descendRight less =>
      cases invariant with
      | descend invariant =>
          exact .descend (invariant.descendRight less)
      | fixup impossible => cases impossible.phase
      | finalize impossible => cases impossible.phase
      | done impossible => cases impossible.phase
  | place =>
      cases invariant with
      | descend invariant =>
          exact .fixup invariant.place
      | fixup impossible => cases impossible.phase
      | finalize impossible => cases impossible.phase
      | done impossible => cases impossible.phase
  | fixupAtRoot =>
      cases invariant with
      | descend impossible => cases impossible.phase
      | fixup invariant =>
          exact .finalize invariant.atRoot
      | finalize impossible => cases impossible.phase
      | done impossible => cases impossible.phase
  | parentBlack =>
      cases invariant with
      | descend impossible => cases impossible.phase
      | fixup invariant =>
          exact .finalize invariant.parentBlack
      | finalize impossible => cases impossible.phase
      | done impossible => cases impossible.phase
  | uncleRedLeft focusRed uncleRed =>
      cases invariant with
      | descend impossible => cases impossible.phase
      | fixup invariant =>
          exact .fixup (invariant.uncleRedLeft focusRed uncleRed)
      | finalize impossible => cases impossible.phase
      | done impossible => cases impossible.phase
  | uncleRedRight focusRed uncleRed =>
      cases invariant with
      | descend impossible => cases impossible.phase
      | fixup invariant =>
          exact .fixup (invariant.uncleRedRight focusRed uncleRed)
      | finalize impossible => cases impossible.phase
      | done impossible => cases impossible.phase
  | triangleLeft uncleBlack =>
      cases invariant with
      | descend impossible => cases impossible.phase
      | fixup invariant =>
          exact .fixup invariant.triangleLeft
      | finalize impossible => cases impossible.phase
      | done impossible => cases impossible.phase
  | triangleRight uncleBlack =>
      cases invariant with
      | descend impossible => cases impossible.phase
      | fixup invariant =>
          exact .fixup invariant.triangleRight
      | finalize impossible => cases impossible.phase
      | done impossible => cases impossible.phase
  | lineLeft focusRed uncleBlack =>
      cases invariant with
      | descend impossible => cases impossible.phase
      | fixup invariant =>
          exact .fixup (invariant.lineLeft focusRed uncleBlack)
      | finalize impossible => cases impossible.phase
      | done impossible => cases impossible.phase
  | lineRight focusRed uncleBlack =>
      cases invariant with
      | descend impossible => cases impossible.phase
      | fixup invariant =>
          exact .fixup (invariant.lineRight focusRed uncleBlack)
      | finalize impossible => cases impossible.phase
      | done impossible => cases impossible.phase
  | finalizeRoot =>
      cases invariant with
      | descend impossible => cases impossible.phase
      | fixup impossible => cases impossible.phase
      | finalize invariant =>
          exact .done invariant.finalizeRoot
      | done impossible => cases impossible.phase

theorem InsertChain.lastInvariant {states : List InsertState}
    (chain : InsertChain states) {first last : InsertState}
    (begins : states.head? = some first)
    (ends : states.getLast? = some last)
    (invariant : InsertInvariant first) :
    InsertInvariant last := by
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

theorem InsertTrace.endInvariant {before : Tree} {key : Rat} {after : Tree}
    (trace : InsertTrace before key after)
    (legal : RBTree before) :
    InsertInvariant (InsertState.finished after key) := by
  exact trace.chain.lastInvariant trace.begins trace.ends
    (.descend (DescentInvariant.start legal))

theorem InsertTrace.preservesRBTree
    {before : Tree} {key : Rat} {after : Tree}
    (trace : InsertTrace before key after)
    (legal : RBTree before) :
    RBTree after := by
  have invariant := trace.endInvariant legal
  cases invariant with
  | descend impossible => cases impossible.phase
  | fixup impossible => cases impossible.phase
  | finalize impossible => cases impossible.phase
  | done invariant => exact invariant.legal

theorem Insert.preservesRBTree {before : Tree} {key : Rat} {after : Tree}
    (insert : Insert before key after)
    (legal : RBTree before) :
    RBTree after := by
  rcases insert with ⟨trace⟩
  exact trace.preservesRBTree legal

theorem Tree.recolor_keys (tree : Tree) (color : Color) :
    (tree.recolor color).keys = tree.keys := by
  cases tree <;> rfl

theorem right_permKeys (parentColor childColor : Color)
    (grandKey parentKey : Rat) (focus parentRight uncle : Tree) :
    (Tree.node parentColor grandKey
      (.node childColor parentKey focus parentRight) uncle).keys.Perm
    (Tree.node childColor parentKey focus
      (.node parentColor grandKey parentRight uncle)).keys := by
  simp only [Tree.keys, List.cons_append, List.append_assoc]
  exact
    (List.Perm.swap parentKey grandKey
      (focus.keys ++ (parentRight.keys ++ uncle.keys))).trans
    ((List.perm_middle (l₁ := focus.keys)
      (l₂ := parentRight.keys ++ uncle.keys)
      (a := grandKey)).symm.cons parentKey)

theorem left_permKeys (parentColor childColor : Color)
    (grandKey parentKey : Rat) (uncle parentLeft focus : Tree) :
    (Tree.node parentColor grandKey uncle
      (.node childColor parentKey parentLeft focus)).keys.Perm
    (Tree.node childColor parentKey
      (.node parentColor grandKey uncle parentLeft) focus).keys := by
  simp only [Tree.keys, List.cons_append, List.append_assoc]
  exact
    ((List.perm_middle (l₁ := uncle.keys)
      (l₂ := parentLeft.keys ++ focus.keys)
      (a := parentKey)).cons grandKey).trans
    (List.Perm.swap parentKey grandKey
      (uncle.keys ++ (parentLeft.keys ++ focus.keys)))

theorem Frame.plug_permKeys {frame : Frame} {before after : Tree}
    (permutation : before.keys.Perm after.keys) :
    (frame.plug before).keys.Perm (frame.plug after).keys := by
  cases frame with
  | mk side color parentKey sibling =>
      cases side with
      | left =>
          exact (permutation.append_right sibling.keys).cons parentKey
      | right =>
          exact (permutation.append_left sibling.keys).cons parentKey

theorem Frame.right_plug_append_perm
    {color : Color} {parentKey : Rat} {left before after : Tree}
    {added : List Rat}
    (permutation : after.keys.Perm (before.keys ++ added)) :
    ((Frame.right color parentKey left).plug after).keys.Perm
      (((Frame.right color parentKey left).plug before).keys ++ added) := by
  simpa only [Frame.right, Frame.plug, Tree.keys, List.cons_append,
    List.append_assoc] using
    (permutation.append_left left.keys).cons parentKey

theorem Cursor.plug_permKeys {cursor : Cursor} {before after : Tree}
    (permutation : before.keys.Perm after.keys) :
    (cursor.plug before).keys.Perm (cursor.plug after).keys := by
  induction cursor generalizing before after with
  | nil => exact permutation
  | cons frame outer induction =>
      exact induction (Frame.plug_permKeys permutation)

theorem Frame.plug_insertKey_perm {frame : Frame} {before after : Tree}
    {key : Rat} (permutation : after.keys.Perm (key :: before.keys)) :
    (frame.plug after).keys.Perm
      (key :: (frame.plug before).keys) := by
  cases frame with
  | mk side color parentKey sibling =>
      cases side with
      | left =>
          exact
            ((permutation.append_right sibling.keys).cons parentKey).trans
            (List.Perm.swap key parentKey
              (before.keys ++ sibling.keys))
      | right =>
          exact
            (((permutation.append_left sibling.keys).cons parentKey).trans
              ((List.perm_middle (l₁ := sibling.keys)
                (l₂ := before.keys) (a := key)).cons parentKey)).trans
            (List.Perm.swap key parentKey
              (sibling.keys ++ before.keys))

theorem Cursor.plug_insertKey_perm {cursor : Cursor} {before after : Tree}
    {key : Rat} (permutation : after.keys.Perm (key :: before.keys)) :
    (cursor.plug after).keys.Perm
      (key :: (cursor.plug before).keys) := by
  induction cursor generalizing before after with
  | nil => exact permutation
  | cons frame outer induction =>
      exact induction (Frame.plug_insertKey_perm permutation)

def InsertKeyTarget (before : Tree) (key : Rat) : InsertPhase → List Rat
  | .descend => before.keys
  | .fixup => key :: before.keys
  | .rootFinalize => key :: before.keys
  | .done => key :: before.keys

structure InsertKeysInvariant (before : Tree) (key : Rat)
    (state : InsertState) : Prop where
  insertedKey : state.insertedKey = key
  keys : state.whole.keys.Perm (InsertKeyTarget before key state.phase)

theorem InsertKeysInvariant.start (before : Tree) (key : Rat) :
    InsertKeysInvariant before key (InsertState.start before key) :=
  ⟨rfl, .rfl⟩

theorem InsertKeysInvariant.step {initial : Tree} {key : Rat}
    {before after : InsertState}
    (invariant : InsertKeysInvariant initial key before)
    (step : InsertStep before after) :
    InsertKeysInvariant initial key after := by
  rcases invariant with ⟨rfl, keys⟩
  cases step with
  | descendLeft less =>
      exact ⟨rfl, keys⟩
  | descendRight less =>
      exact ⟨rfl, keys⟩
  | place =>
      refine ⟨rfl, ?_⟩
      exact
        (Cursor.plug_insertKey_perm (cursor := _)
          (before := .nil)
          (after := .node .red _ .nil .nil)
          (key := _) (by rfl)).trans
        (keys.cons _)
  | fixupAtRoot =>
      exact ⟨rfl, keys⟩
  | parentBlack =>
      exact ⟨rfl, keys⟩
  | uncleRedLeft focusRed uncleRed =>
      refine ⟨rfl, ?_⟩
      exact (Cursor.plug_permKeys
        (List.Perm.of_eq (by
          simp only [Tree.keys, Tree.recolor_keys, Frame.left,
            Frame.plug]))).trans keys
  | uncleRedRight focusRed uncleRed =>
      refine ⟨rfl, ?_⟩
      exact (Cursor.plug_permKeys
        (List.Perm.of_eq (by
          simp only [Tree.keys, Tree.recolor_keys, Frame.right,
            Frame.plug]))).trans keys
  | @triangleLeft insertedKey zKey zLeft zRight parentKey parentLeft
      grandKey uncle outer uncleBlack =>
      refine ⟨rfl, ?_⟩
      have localPermutation :
          (Tree.node .black grandKey
            (.node .red parentKey parentLeft
              (.node .red zKey zLeft zRight)) uncle).keys.Perm
          (Tree.node .black grandKey
            (.node .red zKey
              (.node .red parentKey parentLeft zLeft) zRight) uncle).keys :=
        Frame.plug_permKeys
          (frame := Frame.left .black grandKey uncle)
          (left_permKeys .red .red parentKey zKey
            parentLeft zLeft zRight)
      exact (Cursor.plug_permKeys localPermutation.symm).trans keys
  | @triangleRight insertedKey zKey zLeft zRight parentKey parentRight
      grandKey uncle outer uncleBlack =>
      refine ⟨rfl, ?_⟩
      have localPermutation :
          (Tree.node .black grandKey uncle
            (.node .red parentKey
              (.node .red zKey zLeft zRight) parentRight)).keys.Perm
          (Tree.node .black grandKey uncle
            (.node .red zKey zLeft
              (.node .red parentKey zRight parentRight))).keys :=
        Frame.plug_permKeys
          (frame := Frame.right .black grandKey uncle)
          (right_permKeys .red .red parentKey zKey
            zLeft zRight parentRight)
      exact (Cursor.plug_permKeys localPermutation.symm).trans keys
  | @lineLeft insertedKey focus parentKey parentRight grandKey uncle
      outer focusRed uncleBlack =>
      refine ⟨rfl, ?_⟩
      have localPermutation :
          (Tree.node .black grandKey
            (.node .red parentKey focus parentRight) uncle).keys.Perm
          (Tree.node .black parentKey focus
            (.node .red grandKey parentRight uncle)).keys := by
        simpa only [Tree.keys] using
          (right_permKeys .black .red grandKey parentKey
            focus parentRight uncle)
      exact (Cursor.plug_permKeys localPermutation.symm).trans keys
  | @lineRight insertedKey focus parentKey parentLeft grandKey uncle
      outer focusRed uncleBlack =>
      refine ⟨rfl, ?_⟩
      have localPermutation :
          (Tree.node .black grandKey uncle
            (.node .red parentKey parentLeft focus)).keys.Perm
          (Tree.node .black parentKey
            (.node .red grandKey uncle parentLeft) focus).keys := by
        simpa only [Tree.keys] using
          (left_permKeys .black .red grandKey parentKey
            uncle parentLeft focus)
      exact (Cursor.plug_permKeys localPermutation.symm).trans keys
  | finalizeRoot =>
      refine ⟨rfl, ?_⟩
      exact (List.Perm.of_eq (Tree.recolor_keys _ .black)).trans keys

theorem InsertChain.lastKeysInvariant
    {initial : Tree} {key : Rat} {states : List InsertState}
    (chain : InsertChain states) {first last : InsertState}
    (begins : states.head? = some first)
    (ends : states.getLast? = some last)
    (invariant : InsertKeysInvariant initial key first) :
    InsertKeysInvariant initial key last := by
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

theorem InsertTrace.keysPerm {before : Tree} {key : Rat} {after : Tree}
    (trace : InsertTrace before key after) :
    after.keys.Perm (key :: before.keys) := by
  exact (trace.chain.lastKeysInvariant trace.begins trace.ends
    (InsertKeysInvariant.start before key)).keys

theorem Insert.keysPerm {before : Tree} {key : Rat} {after : Tree}
    (insert : Insert before key after) :
    after.keys.Perm (key :: before.keys) := by
  rcases insert with ⟨trace⟩
  exact trace.keysPerm

theorem RBInsertRun.mem_final_iff
    {program : List Rat} {before after : Tree}
    (run : RBInsertRun program before after) (candidate : Rat) :
    candidate ∈ after.keys ↔
      candidate ∈ program ∨ candidate ∈ before.keys := by
  induction run with
  | nil => simp
  | cons _ insert _ _ induction =>
      rw [induction, insert.keysPerm.mem_iff]
      simp only [List.mem_cons]
      grind

theorem RBInsertRun.append
    {firstProgram secondProgram : List Rat}
    {before middle after : Tree}
    (first : RBInsertRun firstProgram before middle)
    (second : RBInsertRun secondProgram middle after) :
    RBInsertRun (firstProgram ++ secondProgram) before after := by
  induction first with
  | nil => exact second
  | cons beforeRB insert middleRB tail induction =>
      exact RBInsertRun.cons beforeRB insert middleRB
        (induction second)

theorem Insert.preservesBST {before : Tree} {key : Rat} {after : Tree}
    (insert : Insert before key after)
    (legal : RBTree before) :
    BST after :=
  (insert.preservesRBTree legal).1.1

structure InsertCompletion (state : InsertState) where
  after : Tree
  tail : List InsertState
  chain : InsertChain (state :: tail)
  ends :
    (state :: tail).getLast? =
      some (InsertState.finished after state.insertedKey)

theorem InsertStep.insertedKey_eq {before after : InsertState}
    (step : InsertStep before after) :
    before.insertedKey = after.insertedKey := by
  cases step <;> rfl

def InsertCompletion.finished (tree : Tree) (key : Rat) :
    InsertCompletion (InsertState.finished tree key) :=
  ⟨tree, [], .singleton _, rfl⟩

def InsertCompletion.prepend {before after : InsertState}
    (completion : InsertCompletion after)
    (step : InsertStep before after) :
    InsertCompletion before := by
  refine ⟨completion.after, after :: completion.tail,
    .cons step completion.chain, ?_⟩
  rw [List.getLast?_cons_cons, step.insertedKey_eq]
  exact completion.ends

/-- A completion together with one genuine, tagged fixup boundary occurring
    among its states.  This proof carrier is used to retain that occurrence
    while descent steps are prepended. -/
structure BoundaryCompletion (state boundary : InsertState) where
  completion : InsertCompletion state
  rule : BoundaryRule
  next : InsertState
  beforeStates : List InsertState
  afterStates : List InsertState
  decomposition :
    state :: completion.tail =
      beforeStates ++ boundary :: next :: afterStates
  transition : BoundaryTransition rule boundary next

def BoundaryCompletion.prepend {before after boundary : InsertState}
    (completion : BoundaryCompletion after boundary)
    (step : InsertStep before after) :
    BoundaryCompletion before boundary := by
  refine
    { completion := completion.completion.prepend step
      rule := completion.rule
      next := completion.next
      beforeStates := before :: completion.beforeStates
      afterStates := completion.afterStates
      transition := completion.transition
      decomposition := ?_ }
  change before :: after :: completion.completion.tail =
    before :: (completion.beforeStates ++
      boundary :: completion.next :: completion.afterStates)
  rw [completion.decomposition]

theorem InsertStep.toBoundaryTransition_of_fixup
    {before after : InsertState} (step : InsertStep before after)
    (phase : before.phase = .fixup) :
    ∃ rule, BoundaryTransition rule before after := by
  cases step with
  | descendLeft => cases phase
  | descendRight => cases phase
  | place => cases phase
  | fixupAtRoot => exact ⟨.atRoot, .atRoot⟩
  | parentBlack => exact ⟨.blackParent, .blackParent⟩
  | uncleRedLeft focusRed uncleRed =>
      exact ⟨.uncleRedLeft, .uncleRedLeft focusRed uncleRed⟩
  | uncleRedRight focusRed uncleRed =>
      exact ⟨.uncleRedRight, .uncleRedRight focusRed uncleRed⟩
  | triangleLeft uncleBlack =>
      exact ⟨.triangleLeft, .triangleLeft uncleBlack⟩
  | triangleRight uncleBlack =>
      exact ⟨.triangleRight, .triangleRight uncleBlack⟩
  | lineLeft focusRed uncleBlack =>
      exact ⟨.rrLeft, .rrLeft focusRed uncleBlack⟩
  | lineRight focusRed uncleBlack =>
      exact ⟨.rrRight, .rrRight focusRed uncleBlack⟩
  | finalizeRoot => cases phase

theorem InsertCompletion.markBoundary {state : InsertState}
    (completion : InsertCompletion state)
    (phase : state.phase = .fixup) :
    Nonempty (BoundaryCompletion state state) := by
  cases tailEq : completion.tail with
  | nil =>
      have ends := completion.ends
      rw [tailEq] at ends
      simp only [List.getLast?_singleton, Option.some.injEq] at ends
      have phaseDone := congrArg InsertState.phase ends
      simp [InsertState.finished, phase] at phaseDone
  | cons next rest =>
      have chain := completion.chain
      rw [tailEq] at chain
      cases chain with
      | cons step _ =>
          rcases step.toBoundaryTransition_of_fixup phase with
            ⟨rule, transition⟩
          refine ⟨{
            completion := completion
            rule := rule
            next := next
            beforeStates := []
            afterStates := rest
            decomposition := ?_
            transition := transition
          }⟩
          simp [tailEq]

theorem Cursor.FitsAt.prependDescent
    {cursor : Cursor} {interval : KeyInterval} {focus : Tree} {key : Rat}
    (localized : Cursor.FitsAt cursor interval focus)
    (keyFits : interval.Contains key)
    {boundary : InsertState}
    (completion : BoundaryCompletion
      ⟨key, focus, cursor, .descend⟩ boundary) :
    Nonempty (BoundaryCompletion
      (InsertState.start (cursor.plug focus) key) boundary) := by
  induction localized generalizing key with
  | root =>
      exact ⟨by
        simpa [InsertState.start, Cursor.plug] using completion⟩
  | @left outer parentInterval color pivot sibling focus
      pivotFits focusFits siblingFits outerFits induction =>
      have less : key < pivot := by
        simpa [KeyInterval.Contains, KeyInterval.leftOf, Bound.Lt] using
          keyFits.2
      have parentFits : parentInterval.Contains key :=
        ⟨keyFits.1, keyFits.2.trans pivotFits.2⟩
      have parentCompletion := completion.prepend
        (InsertStep.descendLeft less)
      rcases induction parentFits parentCompletion with ⟨result⟩
      exact ⟨by
        simpa [InsertState.start, Cursor.plug, Frame.left, Frame.plug] using
          result⟩
  | @right outer parentInterval color pivot sibling focus
      pivotFits siblingFits focusFits outerFits induction =>
      have less : pivot < key := by
        simpa [KeyInterval.Contains, KeyInterval.rightOf, Bound.Lt] using
          keyFits.1
      have parentFits : parentInterval.Contains key :=
        ⟨pivotFits.1.trans keyFits.1, keyFits.2⟩
      have parentCompletion := completion.prepend
        (InsertStep.descendRight less)
      rcases induction parentFits parentCompletion with ⟨result⟩
      exact ⟨by
        simpa [InsertState.start, Cursor.plug, Frame.right, Frame.plug] using
          result⟩

theorem FinalizeInvariant.completes {key : Rat} {tree : Tree}
    (_invariant :
      FinalizeInvariant ⟨key, tree, [], .rootFinalize⟩) :
    Nonempty (InsertCompletion ⟨key, tree, [], .rootFinalize⟩) := by
  exact ⟨(InsertCompletion.finished (tree.recolor .black) key).prepend
    InsertStep.finalizeRoot⟩

def Cursor.RootBlack : Cursor → Prop
  | [] => True
  | [frame] => frame.color = .black
  | _ :: second :: outer => RootBlack (second :: outer)

theorem Cursor.rootBlack_of_plug {cursor : Cursor} {focus : Tree}
    (rootBlack : (cursor.plug focus).rootColor = .black) :
    Cursor.RootBlack cursor := by
  induction cursor generalizing focus with
  | nil => trivial
  | cons frame outer induction =>
      cases outer with
      | nil =>
          cases frame with
          | mk side color key sibling =>
              cases side <;> exact rootBlack
      | cons second rest =>
          exact induction rootBlack

theorem Cursor.RootBlack.dropTwo {first second : Frame} {outer : Cursor}
    (rootBlack : Cursor.RootBlack (first :: second :: outer)) :
    Cursor.RootBlack outer := by
  cases outer with
  | nil => trivial
  | cons third rest => exact rootBlack

theorem Cursor.RootBlack.replaceNearest {before after second : Frame}
    {outer : Cursor}
    (rootBlack : Cursor.RootBlack (before :: second :: outer)) :
    Cursor.RootBlack (after :: second :: outer) :=
  rootBlack

theorem Cursor.RootBlack.collapseToBlack {first second : Frame}
    {outer : Cursor} {side : Side} {key : Rat} {sibling : Tree}
    (rootBlack : Cursor.RootBlack (first :: second :: outer)) :
    Cursor.RootBlack
      (⟨side, .black, key, sibling⟩ :: outer) := by
  cases outer with
  | nil => rfl
  | cons third rest => exact rootBlack

theorem Cursor.RootBlack.plug {cursor : Cursor} {focus : Tree}
    (rootBlack : Cursor.RootBlack cursor)
    (emptyFocusBlack : cursor = [] → focus.rootColor = .black) :
    (cursor.plug focus).rootColor = .black := by
  induction cursor generalizing focus with
  | nil => exact emptyFocusBlack rfl
  | cons frame outer induction =>
      cases outer with
      | nil =>
          cases frame with
          | mk side color key sibling =>
              cases side <;> exact rootBlack
      | cons second rest =>
          exact induction rootBlack (by intro impossible; cases impossible)

structure FixupReady (state : InsertState) : Prop
    extends FixupInvariant state where
  rootBlack : Cursor.RootBlack state.cursor

theorem DescentInvariant.placeReady {key : Rat} {outer : Cursor}
    (invariant : DescentInvariant ⟨key, .nil, outer, .descend⟩) :
    FixupReady
      ⟨key, .node .red key .nil .nil, outer, .fixup⟩ := by
  exact ⟨invariant.place,
    Cursor.rootBlack_of_plug invariant.legal.2⟩

theorem FixupInvariant.grandparentBlack
    {key : Rat} {focus : Tree} {parent grand : Frame} {outer : Cursor}
    (invariant : FixupInvariant
      ⟨key, focus, parent :: grand :: outer, .fixup⟩)
    (parentRed : parent.color = .red) :
    grand.color = .black := by
  rcases invariant.pathOK with
    ⟨parentSiblingOK, parentEdge, grandSiblingOK, grandEdge, outerOK⟩
  cases grandColor : grand.color with
  | red =>
      have parentRootBlack :
          (parent.plug focus).rootColor = .black :=
        (grandEdge grandColor).2.resolve_left id
      have parentRootRed :
          (parent.plug focus).rootColor = .red := by
        cases parent with
        | mk side color parentKey sibling =>
            cases side <;> exact parentRed
      rw [parentRootRed] at parentRootBlack
      contradiction
  | black => rfl

theorem FixupReady.uncleRedLeft
    {key : Rat} {focus : Tree} {currentSide : Side} {parentKey : Rat}
    {parentSibling : Tree} {grandKey : Rat} {uncle : Tree}
    {outer : Cursor}
    (invariant : FixupReady
      ⟨key, focus,
        ⟨currentSide, .red, parentKey, parentSibling⟩ ::
        Frame.left .black grandKey uncle :: outer, .fixup⟩)
    (focusRed : focus.rootColor = .red)
    (uncleRed : uncle.rootColor = .red) :
    FixupReady
      ⟨key,
        .node .red grandKey
          (((⟨currentSide, .red, parentKey, parentSibling⟩ : Frame).plug focus).recolor .black)
          (uncle.recolor .black),
        outer, .fixup⟩ := by
  exact ⟨invariant.toFixupInvariant.uncleRedLeft focusRed uncleRed,
    invariant.rootBlack.dropTwo⟩

theorem FixupReady.uncleRedRight
    {key : Rat} {focus : Tree} {currentSide : Side} {parentKey : Rat}
    {parentSibling : Tree} {grandKey : Rat} {uncle : Tree}
    {outer : Cursor}
    (invariant : FixupReady
      ⟨key, focus,
        ⟨currentSide, .red, parentKey, parentSibling⟩ ::
        Frame.right .black grandKey uncle :: outer, .fixup⟩)
    (focusRed : focus.rootColor = .red)
    (uncleRed : uncle.rootColor = .red) :
    FixupReady
      ⟨key,
        .node .red grandKey
          (uncle.recolor .black)
          (((⟨currentSide, .red, parentKey, parentSibling⟩ : Frame).plug focus).recolor .black),
        outer, .fixup⟩ := by
  exact ⟨invariant.toFixupInvariant.uncleRedRight focusRed uncleRed,
    invariant.rootBlack.dropTwo⟩

theorem FixupReady.triangleLeft
    {key zKey : Rat} {zLeft zRight : Tree} {parentKey : Rat}
    {parentLeft : Tree} {grandKey : Rat} {uncle : Tree} {outer : Cursor}
    (invariant : FixupReady
      ⟨key, .node .red zKey zLeft zRight,
        Frame.right .red parentKey parentLeft ::
        Frame.left .black grandKey uncle :: outer, .fixup⟩) :
    FixupReady
      ⟨key, .node .red parentKey parentLeft zLeft,
        Frame.left .red zKey zRight ::
        Frame.left .black grandKey uncle :: outer, .fixup⟩ := by
  exact ⟨invariant.toFixupInvariant.triangleLeft,
    invariant.rootBlack.replaceNearest⟩

theorem FixupReady.triangleRight
    {key zKey : Rat} {zLeft zRight : Tree} {parentKey : Rat}
    {parentRight : Tree} {grandKey : Rat} {uncle : Tree} {outer : Cursor}
    (invariant : FixupReady
      ⟨key, .node .red zKey zLeft zRight,
        Frame.left .red parentKey parentRight ::
        Frame.right .black grandKey uncle :: outer, .fixup⟩) :
    FixupReady
      ⟨key, .node .red parentKey zRight parentRight,
        Frame.right .red zKey zLeft ::
        Frame.right .black grandKey uncle :: outer, .fixup⟩ := by
  exact ⟨invariant.toFixupInvariant.triangleRight,
    invariant.rootBlack.replaceNearest⟩

theorem FixupReady.lineLeft
    {key : Rat} {focus : Tree} {parentKey : Rat} {parentRight : Tree}
    {grandKey : Rat} {uncle : Tree} {outer : Cursor}
    (invariant : FixupReady
      ⟨key, focus,
        Frame.left .red parentKey parentRight ::
        Frame.left .black grandKey uncle :: outer, .fixup⟩)
    (focusRed : focus.rootColor = .red)
    (uncleBlack : uncle.rootColor = .black) :
    FixupReady
      ⟨key, focus,
        Frame.left .black parentKey
          (.node .red grandKey parentRight uncle) :: outer, .fixup⟩ := by
  exact ⟨invariant.toFixupInvariant.lineLeft focusRed uncleBlack,
    invariant.rootBlack.collapseToBlack⟩

theorem FixupReady.lineRight
    {key : Rat} {focus : Tree} {parentKey : Rat} {parentLeft : Tree}
    {grandKey : Rat} {uncle : Tree} {outer : Cursor}
    (invariant : FixupReady
      ⟨key, focus,
        Frame.right .red parentKey parentLeft ::
        Frame.right .black grandKey uncle :: outer, .fixup⟩)
    (focusRed : focus.rootColor = .red)
    (uncleBlack : uncle.rootColor = .black) :
    FixupReady
      ⟨key, focus,
        Frame.right .black parentKey
          (.node .red grandKey uncle parentLeft) :: outer, .fixup⟩ := by
  exact ⟨invariant.toFixupInvariant.lineRight focusRed uncleBlack,
    invariant.rootBlack.collapseToBlack⟩

theorem FixupReady.completes
    {key : Rat} {focus : Tree} {cursor : Cursor}
    (invariant : FixupReady ⟨key, focus, cursor, .fixup⟩) :
    Nonempty (InsertCompletion ⟨key, focus, cursor, .fixup⟩) := by
  cases cursor with
  | nil =>
      rcases invariant.toFixupInvariant.atRoot.completes with
        ⟨completion⟩
      exact ⟨completion.prepend InsertStep.fixupAtRoot⟩
  | cons parent outer =>
      cases parent with
      | mk currentSide parentColor parentKey parentSibling =>
          cases parentColor with
          | black =>
              rcases invariant.toFixupInvariant.parentBlack.completes with
                ⟨completion⟩
              exact ⟨completion.prepend InsertStep.parentBlack⟩
          | red =>
              cases outer with
              | nil =>
                  have impossible := invariant.rootBlack
                  simp [Cursor.RootBlack] at impossible
              | cons grand rest =>
                  cases grand with
                  | mk parentSide grandColor grandKey uncle =>
                      have grandBlack : grandColor = .black :=
                        invariant.toFixupInvariant.grandparentBlack rfl
                      subst grandColor
                      cases uncleColor : uncle.rootColor with
                      | red =>
                          cases parentSide with
                          | left =>
                              have nextInvariant :=
                                invariant.uncleRedLeft
                                  invariant.focusRed uncleColor
                              rcases FixupReady.completes nextInvariant with
                                ⟨completion⟩
                              exact ⟨completion.prepend
                                (InsertStep.uncleRedLeft
                                  invariant.focusRed uncleColor)⟩
                          | right =>
                              have nextInvariant :=
                                invariant.uncleRedRight
                                  invariant.focusRed uncleColor
                              rcases FixupReady.completes nextInvariant with
                                ⟨completion⟩
                              exact ⟨completion.prepend
                                (InsertStep.uncleRedRight
                                  invariant.focusRed uncleColor)⟩
                      | black =>
                          cases parentSide with
                          | left =>
                              cases currentSide with
                              | left =>
                                  have nextInvariant :=
                                    invariant.lineLeft
                                      invariant.focusRed uncleColor
                                  rcases FixupReady.completes nextInvariant with
                                    ⟨completion⟩
                                  exact ⟨completion.prepend
                                    (InsertStep.lineLeft
                                      invariant.focusRed uncleColor)⟩
                              | right =>
                                  cases focus with
                                  | nil =>
                                      have impossible :=
                                        invariant.focusRed
                                      simp [Tree.rootColor] at impossible
                                  | node focusColor zKey zLeft zRight =>
                                      cases focusColor with
                                      | red =>
                                          have triangleInvariant :=
                                            invariant.triangleLeft
                                          have lineInvariant :=
                                            triangleInvariant.lineLeft
                                              rfl uncleColor
                                          rcases FixupReady.completes
                                            lineInvariant with
                                            ⟨completion⟩
                                          exact ⟨(completion.prepend
                                            (InsertStep.lineLeft
                                              rfl uncleColor)).prepend
                                            (InsertStep.triangleLeft
                                              uncleColor)⟩
                                      | black =>
                                          have impossible :=
                                            invariant.focusRed
                                          simp [Tree.rootColor] at impossible
                          | right =>
                              cases currentSide with
                              | left =>
                                  cases focus with
                                  | nil =>
                                      have impossible :=
                                        invariant.focusRed
                                      simp [Tree.rootColor] at impossible
                                  | node focusColor zKey zLeft zRight =>
                                      cases focusColor with
                                      | red =>
                                          have triangleInvariant :=
                                            invariant.triangleRight
                                          have lineInvariant :=
                                            triangleInvariant.lineRight
                                              rfl uncleColor
                                          rcases FixupReady.completes
                                            lineInvariant with
                                            ⟨completion⟩
                                          exact ⟨(completion.prepend
                                            (InsertStep.lineRight
                                              rfl uncleColor)).prepend
                                            (InsertStep.triangleRight
                                              uncleColor)⟩
                                      | black =>
                                          have impossible :=
                                            invariant.focusRed
                                          simp [Tree.rootColor] at impossible
                              | right =>
                                  have nextInvariant :=
                                    invariant.lineRight
                                      invariant.focusRed uncleColor
                                  rcases FixupReady.completes nextInvariant with
                                    ⟨completion⟩
                                  exact ⟨completion.prepend
                                    (InsertStep.lineRight
                                      invariant.focusRed uncleColor)⟩
termination_by cursor.length
decreasing_by all_goals simp_all <;> omega

theorem DescentInvariant.completes
    {key : Rat} {focus : Tree} {cursor : Cursor}
    (invariant : DescentInvariant ⟨key, focus, cursor, .descend⟩)
    (fresh : key ∉ (cursor.plug focus).keys) :
    Nonempty (InsertCompletion ⟨key, focus, cursor, .descend⟩) := by
  cases focus with
  | nil =>
      have ready := invariant.placeReady
      rcases ready.completes with ⟨completion⟩
      exact ⟨completion.prepend InsertStep.place⟩
  | node color parentKey left right =>
      rcases Std.lt_trichotomy key parentKey with
        less | equal | greater
      · have nextInvariant := invariant.descendLeft less
        rcases DescentInvariant.completes nextInvariant fresh with
          ⟨completion⟩
        exact ⟨completion.prepend (InsertStep.descendLeft less)⟩
      · subst parentKey
        exact False.elim (fresh (Cursor.key_mem_plug (by
          simp [Tree.keys])))
      · have nextInvariant := invariant.descendRight greater
        rcases DescentInvariant.completes nextInvariant fresh with
          ⟨completion⟩
        exact ⟨completion.prepend (InsertStep.descendRight greater)⟩
termination_by focus.nodeCount
decreasing_by all_goals simp_all [Tree.nodeCount] <;> omega

theorem Insert.total_of_fresh {before : Tree} {key : Rat}
    (legal : RBTree before)
    (fresh : key ∉ before.keys) :
    ∃ after, Insert before key after := by
  rcases (DescentInvariant.start legal).completes fresh with
    ⟨completion⟩
  refine ⟨completion.after, ⟨?_⟩⟩
  exact
    { states := InsertState.start before key :: completion.tail
      chain := completion.chain
      begins := rfl
      ends := completion.ends
      fresh := fresh }

/-- Inserting a fresh key selected from the exact interval of a localized
    `nil` exposes the post-placement fixup state as a genuine adjacent
    boundary occurrence of one complete insertion trace. -/
theorem exists_insertTrace_with_located_nil_boundary
    {whole : Tree} {context : Context} {key : Rat}
    (legal : RBTree whole)
    (located : context.Locates whole .nil)
    (keyFits : context.interval.Contains key)
    (fresh : key ∉ whole.keys) :
    ∃ after,
      ∃ trace : InsertTrace whole key after,
        ∃ occurrence : BoundaryOccurrence trace,
          occurrence.boundary =
            ⟨key, .node .red key .nil .nil,
              context.cursor, .fixup⟩ := by
  rcases located with ⟨rfl, localized⟩
  have descent : DescentInvariant
      ⟨key, .nil, context.cursor, .descend⟩ := by
    refine ⟨rfl, ?_, ⟨context.interval, localized, keyFits⟩⟩
    simpa [InsertState.whole, Context.plug] using legal
  rcases descent.placeReady.completes with ⟨fixupCompletion⟩
  rcases fixupCompletion.markBoundary rfl with ⟨markedFixup⟩
  let markedDescent := markedFixup.prepend InsertStep.place
  rcases Cursor.FitsAt.prependDescent localized keyFits markedDescent with
    ⟨markedRoot⟩
  let trace : InsertTrace (context.plug .nil) key
      markedRoot.completion.after :=
    { states := InsertState.start (context.plug .nil) key ::
        markedRoot.completion.tail
      chain := by
        simpa [Context.plug] using markedRoot.completion.chain
      begins := rfl
      ends := by
        simpa [Context.plug, InsertState.start] using
          markedRoot.completion.ends
      fresh := fresh }
  let occurrence : BoundaryOccurrence trace :=
    { rule := markedRoot.rule
      boundary :=
        ⟨key, .node .red key .nil .nil,
          context.cursor, .fixup⟩
      next := markedRoot.next
      beforeStates := markedRoot.beforeStates
      afterStates := markedRoot.afterStates
      decomposition := by
        simpa [trace, Context.plug] using markedRoot.decomposition
      transition := markedRoot.transition }
  exact ⟨markedRoot.completion.after, trace, occurrence, rfl⟩

theorem InsertStep.deterministic
    {before after₁ after₂ : InsertState}
    (first : InsertStep before after₁)
    (second : InsertStep before after₂) :
    after₁ = after₂ := by
  cases first <;> cases second <;>
    simp_all [Tree.rootColor] <;> grind

theorem InsertStep.before_ne_done
    {before after : InsertState}
    (step : InsertStep before after) :
    before.phase ≠ .done := by
  intro done
  cases step <;> cases done

theorem InsertChain.finished_unique
    {states₁ states₂ : List InsertState}
    {start : InsertState}
    {after₁ after₂ : Tree}
    (chain₁ : InsertChain states₁)
    (chain₂ : InsertChain states₂)
    (begins₁ : states₁.head? = some start)
    (begins₂ : states₂.head? = some start)
    (ends₁ :
      states₁.getLast? =
        some (InsertState.finished after₁ start.insertedKey))
    (ends₂ :
      states₂.getLast? =
        some (InsertState.finished after₂ start.insertedKey)) :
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
          exact congrArg InsertState.focus (ends₁.symm.trans ends₂)
      | cons step chain =>
          simp only [List.head?_cons, Option.some.injEq] at begins₂
          cases begins₂
          simp only [List.getLast?_singleton,
            Option.some.injEq] at ends₁
          exact False.elim
            (step.before_ne_done (congrArg InsertState.phase ends₁))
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
            (step₁.before_ne_done (congrArg InsertState.phase ends₂))
      | @cons first₂ second₂ rest₂ step₂ chain₂ =>
          simp only [List.head?_cons, Option.some.injEq] at begins₂
          cases begins₂
          have nextEqual := step₁.deterministic step₂
          cases nextEqual
          have tailEnds₁ :
              (second :: rest).getLast? =
                some (InsertState.finished after₁ second.insertedKey) := by
            rw [← step₁.insertedKey_eq]
            simpa only [List.getLast?_cons_cons] using ends₁
          have tailEnds₂ :
              (second :: rest₂).getLast? =
                some (InsertState.finished after₂ second.insertedKey) := by
            rw [← step₂.insertedKey_eq]
            simpa only [List.getLast?_cons_cons] using ends₂
          exact induction chain₂ rfl rfl tailEnds₁ tailEnds₂

theorem InsertChain.tail
    {first second : InsertState} {rest : List InsertState}
    (chain : InsertChain (first :: second :: rest)) :
    InsertChain (second :: rest) := by
  cases chain with
  | cons _ tailChain => exact tailChain

theorem InsertChain.dropPrefix
    {leadingStates : List InsertState} {first : InsertState}
    {rest : List InsertState}
    (chain : InsertChain (leadingStates ++ first :: rest)) :
    InsertChain (first :: rest) := by
  induction leadingStates with
  | nil => exact chain
  | cons leadingHead leadingTail induction =>
      cases leadingTail with
      | nil => exact chain.tail
      | cons nextLeading remaining =>
          exact induction chain.tail

theorem InsertChain.insertedKey_eq_of_mem
    {states : List InsertState} (chain : InsertChain states)
    {first state : InsertState}
    (begins : states.head? = some first)
    (member : state ∈ states) :
    state.insertedKey = first.insertedKey := by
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
          step.insertedKey_eq.symm

/-- The states after a genuine boundary occurrence are themselves a complete
    suffix of the same insertion trace. -/
def BoundaryOccurrence.nextCompletion
    {before : Tree} {key : Rat} {after : Tree}
    {trace : InsertTrace before key after}
    (occurrence : BoundaryOccurrence trace) :
    InsertCompletion occurrence.next := by
  have boundaryChain : InsertChain
      (occurrence.boundary :: occurrence.next :: occurrence.afterStates) := by
    have traceChain := trace.chain
    rw [occurrence.decomposition] at traceChain
    exact traceChain.dropPrefix
  have nextChain :
      InsertChain (occurrence.next :: occurrence.afterStates) := by
    cases boundaryChain with
    | cons _ chain => exact chain
  have traceEnds := trace.ends
  rw [occurrence.decomposition] at traceEnds
  have nextMember : occurrence.next ∈ trace.states := by
    rw [occurrence.decomposition]
    simp
  have nextKey : occurrence.next.insertedKey = key := by
    simpa [InsertState.start] using
      trace.chain.insertedKey_eq_of_mem trace.begins nextMember
  refine
    { after := after
      tail := occurrence.afterStates
      chain := nextChain
      ends := ?_ }
  simpa [nextKey] using traceEnds

/-- Move a genuine occurrence forward by one adjacent fixup step in the same
    trace.  The promoted transition is recovered from the actual chain, so all
    CLRS boundary rules, including triangles, remain possible. -/
theorem BoundaryOccurrence.promoteNext
    {before : Tree} {key : Rat} {after : Tree}
    {trace : InsertTrace before key after}
    (occurrence : BoundaryOccurrence trace)
    (phase : occurrence.next.phase = .fixup) :
    ∃ promoted : BoundaryOccurrence trace,
      promoted.boundary = occurrence.next := by
  let completion := occurrence.nextCompletion
  cases tailEq : occurrence.afterStates with
  | nil =>
      have ends := completion.ends
      change (occurrence.next :: occurrence.afterStates).getLast? =
        some (InsertState.finished after occurrence.next.insertedKey) at ends
      rw [tailEq] at ends
      simp only [List.getLast?_singleton, Option.some.injEq] at ends
      have phaseDone := congrArg InsertState.phase ends
      simp [InsertState.finished, phase] at phaseDone
  | cons next rest =>
      have chain := completion.chain
      change InsertChain
        (occurrence.next :: occurrence.afterStates) at chain
      rw [tailEq] at chain
      cases chain with
      | cons step _ =>
          rcases step.toBoundaryTransition_of_fixup phase with
            ⟨rule, transition⟩
          let promoted : BoundaryOccurrence trace :=
            { rule := rule
              boundary := occurrence.next
              next := next
              beforeStates := occurrence.beforeStates ++
                [occurrence.boundary]
              afterStates := rest
              decomposition := by
                rw [occurrence.decomposition, tailEq]
                simp [List.append_assoc]
              transition := transition }
          exact ⟨promoted, rfl⟩

theorem InsertTrace.deterministic
    {before : Tree} {key : Rat} {after₁ after₂ : Tree}
    (first : InsertTrace before key after₁)
    (second : InsertTrace before key after₂) :
    after₁ = after₂ := by
  exact InsertChain.finished_unique
    first.chain second.chain
    first.begins second.begins
    first.ends second.ends

theorem Insert.deterministic
    {before : Tree} {key : Rat} {after₁ after₂ : Tree}
    (first : Insert before key after₁)
    (second : Insert before key after₂) :
    after₁ = after₂ := by
  rcases first with ⟨firstTrace⟩
  rcases second with ⟨secondTrace⟩
  exact firstTrace.deterministic secondTrace

end RedBlackRat.CLRS
