import RedBlackRat.CLRS.InsertState

namespace RedBlackRat.CLRS

/-- One genuine small step of bottom-up CLRS insertion. -/
inductive InsertStep : InsertState → InsertState → Prop where
  | descendLeft {key parentKey color left right outer}
      (less : key < parentKey) :
      InsertStep
        ⟨key, .node color parentKey left right, outer, .descend⟩
        ⟨key, left, Frame.left color parentKey right :: outer, .descend⟩
  | descendRight {key parentKey color left right outer}
      (less : parentKey < key) :
      InsertStep
        ⟨key, .node color parentKey left right, outer, .descend⟩
        ⟨key, right, Frame.right color parentKey left :: outer, .descend⟩
  | place {key outer} :
      InsertStep
        ⟨key, .nil, outer, .descend⟩
        ⟨key, .node .red key .nil .nil, outer, .fixup⟩

  /- The while-loop guard is false at the root or below a black parent. -/
  | fixupAtRoot {key focus} :
      InsertStep
        ⟨key, focus, [], .fixup⟩
        ⟨key, focus, [], .rootFinalize⟩
  | parentBlack {key focus side parentKey sibling outer} :
      InsertStep
        ⟨key, focus, ⟨side, .black, parentKey, sibling⟩ :: outer, .fixup⟩
        ⟨key,
          Cursor.plug outer ((⟨side, .black, parentKey, sibling⟩ : Frame).plug focus),
          [], .rootFinalize⟩

  /- Parent is a left child: red uncle case.  Current may be either child. -/
  | uncleRedLeft {key focus currentSide parentKey parentSibling
      grandKey uncle outer}
      (focusRed : focus.rootColor = .red)
      (uncleRed : uncle.rootColor = .red) :
      InsertStep
        ⟨key, focus,
          ⟨currentSide, .red, parentKey, parentSibling⟩ ::
          Frame.left .black grandKey uncle :: outer, .fixup⟩
        ⟨key,
          .node .red grandKey
            (((⟨currentSide, .red, parentKey, parentSibling⟩ : Frame).plug focus).recolor .black)
            (uncle.recolor .black),
          outer, .fixup⟩

  /- Parent is a right child: symmetric red uncle case. -/
  | uncleRedRight {key focus currentSide parentKey parentSibling
      grandKey uncle outer}
      (focusRed : focus.rootColor = .red)
      (uncleRed : uncle.rootColor = .red) :
      InsertStep
        ⟨key, focus,
          ⟨currentSide, .red, parentKey, parentSibling⟩ ::
          Frame.right .black grandKey uncle :: outer, .fixup⟩
        ⟨key,
          .node .red grandKey
            (uncle.recolor .black)
            (((⟨currentSide, .red, parentKey, parentSibling⟩ : Frame).plug focus).recolor .black),
          outer, .fixup⟩

  /- Parent left/current right: set z := parent, then left-rotate parent. -/
  | triangleLeft {key zKey zLeft zRight parentKey parentLeft
      grandKey uncle outer}
      (uncleBlack : uncle.rootColor = .black) :
      InsertStep
        ⟨key, .node .red zKey zLeft zRight,
          Frame.right .red parentKey parentLeft ::
          Frame.left .black grandKey uncle :: outer, .fixup⟩
        ⟨key, .node .red parentKey parentLeft zLeft,
          Frame.left .red zKey zRight ::
          Frame.left .black grandKey uncle :: outer, .fixup⟩

  /- Parent right/current left: symmetric triangle. -/
  | triangleRight {key zKey zLeft zRight parentKey parentRight
      grandKey uncle outer}
      (uncleBlack : uncle.rootColor = .black) :
      InsertStep
        ⟨key, .node .red zKey zLeft zRight,
          Frame.left .red parentKey parentRight ::
          Frame.right .black grandKey uncle :: outer, .fixup⟩
        ⟨key, .node .red parentKey zRight parentRight,
          Frame.right .red zKey zLeft ::
          Frame.right .black grandKey uncle :: outer, .fixup⟩

  /- Parent left/current left: recolor and right-rotate grandparent. -/
  | lineLeft {key focus parentKey parentRight grandKey uncle outer}
      (focusRed : focus.rootColor = .red)
      (uncleBlack : uncle.rootColor = .black) :
      InsertStep
        ⟨key, focus,
          Frame.left .red parentKey parentRight ::
          Frame.left .black grandKey uncle :: outer, .fixup⟩
        ⟨key, focus,
          Frame.left .black parentKey
            (.node .red grandKey parentRight uncle) :: outer, .fixup⟩

  /- Parent right/current right: symmetric line case. -/
  | lineRight {key focus parentKey parentLeft grandKey uncle outer}
      (focusRed : focus.rootColor = .red)
      (uncleBlack : uncle.rootColor = .black) :
      InsertStep
        ⟨key, focus,
          Frame.right .red parentKey parentLeft ::
          Frame.right .black grandKey uncle :: outer, .fixup⟩
        ⟨key, focus,
          Frame.right .black parentKey
            (.node .red grandKey uncle parentLeft) :: outer, .fixup⟩

  /-- The mandatory final `root.color := BLACK`. -/
  | finalizeRoot {key tree} :
      InsertStep
        ⟨key, tree, [], .rootFinalize⟩
        ⟨key, tree.recolor .black, [], .done⟩

/-- Tags for the CLRS steps that can consume an A/B local boundary. -/
inductive BoundaryRule where
  | atRoot
  | blackParent
  | triangleLeft
  | triangleRight
  | rrLeft
  | rrRight
  | uncleRedLeft
  | uncleRedRight
deriving DecidableEq, Repr

/-- A tagged boundary transition.  Its constructors repeat the exact endpoint
    shapes of `InsertStep`, preventing an arbitrary tree transformation from
    being labeled as a CLRS case. -/
inductive BoundaryTransition : BoundaryRule → InsertState → InsertState → Prop where
  | atRoot {key focus} :
      BoundaryTransition .atRoot
        ⟨key, focus, [], .fixup⟩
        ⟨key, focus, [], .rootFinalize⟩
  | blackParent {key focus side parentKey sibling outer} :
      BoundaryTransition .blackParent
        ⟨key, focus, ⟨side, .black, parentKey, sibling⟩ :: outer, .fixup⟩
        ⟨key,
          Cursor.plug outer ((⟨side, .black, parentKey, sibling⟩ : Frame).plug focus),
          [], .rootFinalize⟩
  | triangleLeft {key zKey zLeft zRight parentKey parentLeft
      grandKey uncle outer}
      (uncleBlack : uncle.rootColor = .black) :
      BoundaryTransition .triangleLeft
        ⟨key, .node .red zKey zLeft zRight,
          Frame.right .red parentKey parentLeft ::
          Frame.left .black grandKey uncle :: outer, .fixup⟩
        ⟨key, .node .red parentKey parentLeft zLeft,
          Frame.left .red zKey zRight ::
          Frame.left .black grandKey uncle :: outer, .fixup⟩
  | triangleRight {key zKey zLeft zRight parentKey parentRight
      grandKey uncle outer}
      (uncleBlack : uncle.rootColor = .black) :
      BoundaryTransition .triangleRight
        ⟨key, .node .red zKey zLeft zRight,
          Frame.left .red parentKey parentRight ::
          Frame.right .black grandKey uncle :: outer, .fixup⟩
        ⟨key, .node .red parentKey zRight parentRight,
          Frame.right .red zKey zLeft ::
          Frame.right .black grandKey uncle :: outer, .fixup⟩
  | rrLeft {key focus parentKey parentRight grandKey uncle outer}
      (focusRed : focus.rootColor = .red)
      (uncleBlack : uncle.rootColor = .black) :
      BoundaryTransition .rrLeft
        ⟨key, focus,
          Frame.left .red parentKey parentRight ::
          Frame.left .black grandKey uncle :: outer, .fixup⟩
        ⟨key, focus,
          Frame.left .black parentKey
            (.node .red grandKey parentRight uncle) :: outer, .fixup⟩
  | rrRight {key focus parentKey parentLeft grandKey uncle outer}
      (focusRed : focus.rootColor = .red)
      (uncleBlack : uncle.rootColor = .black) :
      BoundaryTransition .rrRight
        ⟨key, focus,
          Frame.right .red parentKey parentLeft ::
          Frame.right .black grandKey uncle :: outer, .fixup⟩
        ⟨key, focus,
          Frame.right .black parentKey
            (.node .red grandKey uncle parentLeft) :: outer, .fixup⟩
  | uncleRedLeft {key focus currentSide parentKey parentSibling
      grandKey uncle outer}
      (focusRed : focus.rootColor = .red)
      (uncleRed : uncle.rootColor = .red) :
      BoundaryTransition .uncleRedLeft
        ⟨key, focus,
          ⟨currentSide, .red, parentKey, parentSibling⟩ ::
          Frame.left .black grandKey uncle :: outer, .fixup⟩
        ⟨key,
          .node .red grandKey
            (((⟨currentSide, .red, parentKey, parentSibling⟩ : Frame).plug focus).recolor .black)
            (uncle.recolor .black),
          outer, .fixup⟩
  | uncleRedRight {key focus currentSide parentKey parentSibling
      grandKey uncle outer}
      (focusRed : focus.rootColor = .red)
      (uncleRed : uncle.rootColor = .red) :
      BoundaryTransition .uncleRedRight
        ⟨key, focus,
          ⟨currentSide, .red, parentKey, parentSibling⟩ ::
          Frame.right .black grandKey uncle :: outer, .fixup⟩
        ⟨key,
          .node .red grandKey
            (uncle.recolor .black)
            (((⟨currentSide, .red, parentKey, parentSibling⟩ : Frame).plug focus).recolor .black),
          outer, .fixup⟩

theorem BoundaryTransition.toInsertStep
    {rule before after} (transition : BoundaryTransition rule before after) :
    InsertStep before after := by
  cases transition with
  | atRoot => exact InsertStep.fixupAtRoot
  | blackParent => exact InsertStep.parentBlack
  | triangleLeft uncleBlack =>
      exact InsertStep.triangleLeft uncleBlack
  | triangleRight uncleBlack =>
      exact InsertStep.triangleRight uncleBlack
  | rrLeft focusRed uncleBlack =>
      exact InsertStep.lineLeft focusRed uncleBlack
  | rrRight focusRed uncleBlack =>
      exact InsertStep.lineRight focusRed uncleBlack
  | uncleRedLeft focusRed uncleRed =>
      exact InsertStep.uncleRedLeft focusRed uncleRed
  | uncleRedRight focusRed uncleRed =>
      exact InsertStep.uncleRedRight focusRed uncleRed

def InsertRR (before after : InsertState) : Prop :=
  BoundaryTransition .rrLeft before after ∨
  BoundaryTransition .rrRight before after

def InsertUncleRed (before after : InsertState) : Prop :=
  BoundaryTransition .uncleRedLeft before after ∨
  BoundaryTransition .uncleRedRight before after

theorem InsertRR.toInsertStep {before after}
    (step : InsertRR before after) : InsertStep before after := by
  cases step with
  | inl left => exact left.toInsertStep
  | inr right => exact right.toInsertStep

theorem InsertUncleRed.toInsertStep {before after}
    (step : InsertUncleRed before after) : InsertStep before after := by
  cases step with
  | inl left => exact left.toInsertStep
  | inr right => exact right.toInsertStep

end RedBlackRat.CLRS
