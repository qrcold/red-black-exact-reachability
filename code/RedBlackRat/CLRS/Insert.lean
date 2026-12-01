import RedBlackRat.CLRS.InsertStep

namespace RedBlackRat.CLRS

/-- Adjacency proof for a nonempty, explicit list of insertion states. -/
inductive InsertChain : List InsertState → Prop where
  | singleton (state : InsertState) : InsertChain [state]
  | cons {first second rest} :
      InsertStep first second →
      InsertChain (second :: rest) →
      InsertChain (first :: second :: rest)

/-- A complete execution of one CLRS insertion. -/
structure InsertTrace (before : Tree) (key : Rat) (after : Tree) where
  states : List InsertState
  chain : InsertChain states
  begins : states.head? = some (InsertState.start before key)
  ends : states.getLast? = some (InsertState.finished after key)
  fresh : key ∉ before.keys

def Insert (before : Tree) (key : Rat) (after : Tree) : Prop :=
  Nonempty (InsertTrace before key after)

/-- A tagged boundary step occurring at a concrete adjacent position of one
    complete insertion trace.  The suffix belongs to that same insertion. -/
structure BoundaryOccurrence {before : Tree} {key : Rat} {after : Tree}
    (trace : InsertTrace before key after) where
  rule : BoundaryRule
  boundary : InsertState
  next : InsertState
  beforeStates : List InsertState
  afterStates : List InsertState
  decomposition :
    trace.states = beforeStates ++ boundary :: next :: afterStates
  transition : BoundaryTransition rule boundary next

/-- A sequence in which every element is one complete standard insertion. -/
inductive InsertRun : List Rat → Tree → Tree → Prop where
  | nil (tree : Tree) : InsertRun [] tree tree
  | cons {key keys before middle after} :
      Insert before key middle →
      InsertRun keys middle after →
      InsertRun (key :: keys) before after

/-- The version used by A/B: every recursive call boundary is a complete
    legal red-black tree, never an unfinished fixup state. -/
inductive RBInsertRun : List Rat → Tree → Tree → Prop where
  | nil {tree} : RBTree tree → RBInsertRun [] tree tree
  | cons {key keys before middle after} :
      RBTree before →
      Insert before key middle →
      RBTree middle →
      RBInsertRun keys middle after →
      RBInsertRun (key :: keys) before after

inductive Operation where
  | insert (key : Rat)
  | delete (key : Rat)
deriving DecidableEq, Repr

/-- Current CLRS operation semantics.  The delete constructor is intentionally
    absent until the later delete-small-step phase; no abstract delete relation
    is admitted in its place. -/
inductive CLRSOperationStep : Operation → Tree → Tree → Prop where
  | insert {key before after} :
      Insert before key after →
      CLRSOperationStep (.insert key) before after

/-- Relational execution closure.  Each edge must come from the supplied
    operation semantics. -/
inductive Run (Step : Operation → Tree → Tree → Prop) :
    List Operation → Tree → Tree → Prop where
  | nil (tree : Tree) : Run Step [] tree tree
  | cons {operation operations before middle after} :
      Step operation before middle →
      Run Step operations middle after →
      Run Step (operation :: operations) before after

end RedBlackRat.CLRS
