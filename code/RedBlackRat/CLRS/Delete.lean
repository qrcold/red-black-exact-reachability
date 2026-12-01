import RedBlackRat.CLRS.DeleteStep
import RedBlackRat.CLRS.Insert

namespace RedBlackRat.CLRS

/-- Adjacency proof for an explicit list of deletion states. -/
inductive DeleteChain : List DeleteState → Prop where
  | singleton (state : DeleteState) : DeleteChain [state]
  | cons {first second rest} :
      DeleteStep first second →
      DeleteChain (second :: rest) →
      DeleteChain (first :: second :: rest)

/-- A complete execution of one genuine CLRS deletion. -/
structure DeleteTrace (before : Tree) (key : Rat) (after : Tree) where
  states : List DeleteState
  chain : DeleteChain states
  begins : states.head? = some (DeleteState.start before key)
  ends : states.getLast? = some (DeleteState.finished after key)

def Delete (before : Tree) (key : Rat) (after : Tree) : Prop :=
  Nonempty (DeleteTrace before key after)

/-- Standard fixup cases that can consume a local deletion deficit. -/
inductive DeleteBoundaryRule where
  | atRoot
  | redFocus
  | redSiblingLeft
  | redSiblingRight
  | pushBlackLeft
  | pushBlackRight
  | nearRedLeft
  | nearRedRight
  | farRedLeft
  | farRedRight
deriving DecidableEq, Repr

/-- A tagged genuine deletion-fixup edge.  Constructors repeat the exact
    endpoints of `DeleteStep`, preventing an arbitrary repair from being
    labeled as a standard CLRS case. -/
inductive DeleteBoundaryTransition :
    DeleteBoundaryRule → DeleteState → DeleteState → Prop where
  | atRoot {key focus} :
      DeleteBoundaryTransition .atRoot
        ⟨key, focus, [], .fixup⟩
        ⟨key, focus, [], .rootFinalize⟩
  | redFocus {key focusKey left right frame outer} :
      DeleteBoundaryTransition .redFocus
        ⟨key, .node .red focusKey left right, frame :: outer, .fixup⟩
        ⟨key,
          Cursor.plug (frame :: outer) (.node .black focusKey left right),
          [], .rootFinalize⟩
  | redSiblingLeft {key focus parentKey siblingKey
      siblingLeft siblingRight outer}
      (focusBlack : focus.rootColor = .black) :
      DeleteBoundaryTransition .redSiblingLeft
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
      DeleteBoundaryTransition .redSiblingRight
        ⟨key, focus,
          Frame.right .black parentKey
            (.node .red siblingKey siblingLeft siblingRight) :: outer,
          .fixup⟩
        ⟨key, focus,
          Frame.right .red parentKey siblingRight ::
          Frame.right .black siblingKey siblingLeft :: outer,
          .fixup⟩
  | pushBlackLeft {key focus parentColor parentKey sibling outer}
      (focusBlack : focus.rootColor = .black)
      (siblingBlack : sibling.rootColor = .black)
      (nearBlack : sibling.left.rootColor = .black)
      (farBlack : sibling.right.rootColor = .black) :
      DeleteBoundaryTransition .pushBlackLeft
        ⟨key, focus,
          Frame.left parentColor parentKey sibling :: outer, .fixup⟩
        ⟨key, .node parentColor parentKey focus (sibling.recolor .red),
          outer, .fixup⟩
  | pushBlackRight {key focus parentColor parentKey sibling outer}
      (focusBlack : focus.rootColor = .black)
      (siblingBlack : sibling.rootColor = .black)
      (nearBlack : sibling.right.rootColor = .black)
      (farBlack : sibling.left.rootColor = .black) :
      DeleteBoundaryTransition .pushBlackRight
        ⟨key, focus,
          Frame.right parentColor parentKey sibling :: outer, .fixup⟩
        ⟨key, .node parentColor parentKey (sibling.recolor .red) focus,
          outer, .fixup⟩
  | nearRedLeft {key focus parentColor parentKey siblingKey
      nearKey nearLeft nearRight far outer}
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
          .fixup⟩
  | nearRedRight {key focus parentColor parentKey siblingKey
      far nearKey nearLeft nearRight outer}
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
          .fixup⟩
  | farRedLeft {key focus parentColor parentKey siblingKey near
      farKey farLeft farRight outer}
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
          [], .rootFinalize⟩
  | farRedRight {key focus parentColor parentKey siblingKey
      farKey farLeft farRight near outer}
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
          [], .rootFinalize⟩

theorem DeleteBoundaryTransition.toDeleteStep
    {rule before after}
    (transition : DeleteBoundaryTransition rule before after) :
    DeleteStep before after := by
  cases transition with
  | atRoot => exact DeleteStep.fixupAtRoot
  | redFocus => exact DeleteStep.fixupRed
  | redSiblingLeft focusBlack =>
      exact DeleteStep.redSiblingLeft focusBlack
  | redSiblingRight focusBlack =>
      exact DeleteStep.redSiblingRight focusBlack
  | pushBlackLeft focusBlack siblingBlack nearBlack farBlack =>
      exact DeleteStep.blackSiblingChildrenBlackLeft focusBlack
        siblingBlack nearBlack farBlack
  | pushBlackRight focusBlack siblingBlack nearBlack farBlack =>
      exact DeleteStep.blackSiblingChildrenBlackRight focusBlack
        siblingBlack nearBlack farBlack
  | nearRedLeft focusBlack farBlack =>
      exact DeleteStep.nearRedLeft focusBlack farBlack
  | nearRedRight focusBlack farBlack =>
      exact DeleteStep.nearRedRight focusBlack farBlack
  | farRedLeft focusBlack => exact DeleteStep.farRedLeft focusBlack
  | farRedRight focusBlack => exact DeleteStep.farRedRight focusBlack

theorem DeleteStep.toBoundaryTransition_of_fixup
    {before after : DeleteState} (step : DeleteStep before after)
    (phase : before.phase = .fixup) :
    ∃ rule, DeleteBoundaryTransition rule before after := by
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
  | fixupAtRoot => exact ⟨.atRoot, .atRoot⟩
  | fixupRed => exact ⟨.redFocus, .redFocus⟩
  | redSiblingLeft focusBlack =>
      exact ⟨.redSiblingLeft, .redSiblingLeft focusBlack⟩
  | redSiblingRight focusBlack =>
      exact ⟨.redSiblingRight, .redSiblingRight focusBlack⟩
  | blackSiblingChildrenBlackLeft focusBlack siblingBlack nearBlack farBlack =>
      exact ⟨.pushBlackLeft,
        .pushBlackLeft focusBlack siblingBlack nearBlack farBlack⟩
  | blackSiblingChildrenBlackRight focusBlack siblingBlack nearBlack farBlack =>
      exact ⟨.pushBlackRight,
        .pushBlackRight focusBlack siblingBlack nearBlack farBlack⟩
  | nearRedLeft focusBlack farBlack =>
      exact ⟨.nearRedLeft, .nearRedLeft focusBlack farBlack⟩
  | nearRedRight focusBlack farBlack =>
      exact ⟨.nearRedRight, .nearRedRight focusBlack farBlack⟩
  | farRedLeft focusBlack =>
      exact ⟨.farRedLeft, .farRedLeft focusBlack⟩
  | farRedRight focusBlack =>
      exact ⟨.farRedRight, .farRedRight focusBlack⟩
  | finalizeRoot => cases phase

/-- A real adjacent fixup transition inside one complete deletion trace. -/
structure DeleteBoundaryOccurrence
    {before : Tree} {key : Rat} {after : Tree}
    (trace : DeleteTrace before key after) where
  rule : DeleteBoundaryRule
  boundary : DeleteState
  next : DeleteState
  beforeStates : List DeleteState
  afterStates : List DeleteState
  decomposition :
    trace.states = beforeStates ++ boundary :: next :: afterStates
  transition : DeleteBoundaryTransition rule boundary next

/-- The precise local state used when a black-height deficit first reaches a
    caller-selected context. -/
def AtDeleteBoundary (context : Context) (subtree : Tree)
    (key : Rat) (state : DeleteState) : Prop :=
  state.deletedKey = key ∧
  state.focus = subtree ∧
  state.cursor = context.cursor ∧
  state.phase = .fixup

/-- Full operation semantics, extending the already frozen insertion relation
    without changing it. -/
inductive FullCLRSOperationStep : Operation → Tree → Tree → Prop where
  | insert {key before after} :
      Insert before key after →
      FullCLRSOperationStep (.insert key) before after
  | delete {key before after} :
      Delete before key after →
      FullCLRSOperationStep (.delete key) before after

abbrev FullCLRSRun := Run FullCLRSOperationStep

end RedBlackRat.CLRS
