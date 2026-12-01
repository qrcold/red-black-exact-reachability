import RedBlackRat.CLRS.Rotate

namespace RedBlackRat.CLRS

/-- Phases of one bottom-up CLRS deletion.  During successor search the
    target node is suspended explicitly; the ordinary cursor then describes
    the path inside its right subtree. -/
inductive DeletePhase where
  | search
  | successor (targetColor : Color) (targetLeft : Tree)
      (targetOuter : Cursor)
  | fixup
  | rootFinalize
  | done
deriving DecidableEq, Repr

/-- A state of one genuine CLRS deletion.  A `fixup` state represents the
    usual extra-black position by its focus and cursor; no extra color is
    added to `Tree`. -/
structure DeleteState where
  deletedKey : Rat
  focus : Tree
  cursor : Cursor
  phase : DeletePhase
deriving DecidableEq, Repr

namespace DeleteState

/-- Reconstruct the whole tree represented by a deletion state. -/
def whole (state : DeleteState) : Tree :=
  match state.phase with
  | .successor targetColor targetLeft targetOuter =>
      targetOuter.plug
        (.node targetColor state.deletedKey targetLeft
          (state.cursor.plug state.focus))
  | _ => state.cursor.plug state.focus

def start (tree : Tree) (key : Rat) : DeleteState :=
  ⟨key, tree, [], .search⟩

def finished (tree : Tree) (key : Rat) : DeleteState :=
  ⟨key, tree, [], .done⟩

end DeleteState

end RedBlackRat.CLRS
