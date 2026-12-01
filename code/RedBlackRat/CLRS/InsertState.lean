import RedBlackRat.CLRS.Rotate

namespace RedBlackRat.CLRS

inductive InsertPhase where
  | descend
  | fixup
  | rootFinalize
  | done
deriving DecidableEq, Repr

/-- A state of one CLRS insertion.  The entire current tree is obtained by
    plugging `focus` into `cursor`; hence the state cannot disagree with its
    own whole-tree view. -/
structure InsertState where
  insertedKey : Rat
  focus : Tree
  cursor : Cursor
  phase : InsertPhase
deriving DecidableEq, Repr

namespace InsertState

def whole (state : InsertState) : Tree :=
  state.cursor.plug state.focus

def start (tree : Tree) (key : Rat) : InsertState :=
  ⟨key, tree, [], .descend⟩

def finished (tree : Tree) (key : Rat) : InsertState :=
  ⟨key, tree, [], .done⟩

end InsertState

end RedBlackRat.CLRS
