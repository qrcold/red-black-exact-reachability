import Std

namespace RedBlackRat

/-- Node colors.  `nil` is represented separately and is observed as black. -/
inductive Color where
  | red
  | black
deriving DecidableEq, Repr

/-- Finite binary trees with rational keys. -/
inductive Tree where
  | nil
  | node (color : Color) (key : Rat) (left right : Tree)
deriving DecidableEq, Repr

namespace Tree

def rootColor : Tree → Color
  | nil => .black
  | node color _ _ _ => color

def rootKey : Tree → Option Rat
  | nil => none
  | node _ key _ _ => some key

def left : Tree → Tree
  | nil => nil
  | node _ _ left _ => left

def right : Tree → Tree
  | nil => nil
  | node _ _ _ right => right

def recolor (color : Color) : Tree → Tree
  | nil => nil
  | node _ key left right => node color key left right

def keys : Tree → List Rat
  | nil => []
  | node _ key left right => key :: (keys left ++ keys right)

def nodeCount : Tree → Nat
  | nil => 0
  | node _ _ left right => 1 + nodeCount left + nodeCount right

def Contains (tree : Tree) (key : Rat) : Prop := key ∈ tree.keys

def RootIs (color : Color) (tree : Tree) : Prop := tree.rootColor = color

def SameKeys (left right : Tree) : Prop :=
  ∀ key, key ∈ left.keys ↔ key ∈ right.keys

theorem SameKeys.refl (tree : Tree) : tree.SameKeys tree := by
  intro key
  rfl

theorem SameKeys.symm {left right : Tree} (same : left.SameKeys right) :
    right.SameKeys left := by
  intro key
  exact (same key).symm

theorem SameKeys.trans {first second third : Tree}
    (firstSecond : first.SameKeys second)
    (secondThird : second.SameKeys third) : first.SameKeys third := by
  intro key
  exact (firstSecond key).trans (secondThird key)

theorem recolor_sameKeys (tree : Tree) (color : Color) :
    tree.SameKeys (tree.recolor color) := by
  cases tree <;> intro key <;> simp [recolor, keys]

end Tree

inductive Side where
  | left
  | right
deriving DecidableEq, Repr

/-- A directed parent-child edge, identified by immutable rational keys. -/
structure Edge where
  parent : Rat
  child : Rat
  side : Side
deriving DecidableEq, Repr

namespace Tree

def HasEdge : Tree → Edge → Prop
  | nil, _ => False
  | node _ parent left right, edge =>
      (edge.parent = parent ∧
        match edge.side with
        | .left => left.rootKey = some edge.child
        | .right => right.rootKey = some edge.child) ∨
      left.HasEdge edge ∨ right.HasEdge edge

end Tree

/-- The portion of a local tree protected by one particular construction call.
    Protection is deliberately relative to a call, not a global node class.
    `edges` is available for later endpoint/local structural specifications;
    A/B does not treat it as a transient invariant. -/
structure ProtectedCore where
  keys : List Rat
  edges : List Edge
deriving Repr

namespace ProtectedCore

def KeysHold (core : ProtectedCore) (tree : Tree) : Prop :=
  ∀ key ∈ core.keys, tree.Contains key

def EdgesHold (core : ProtectedCore) (tree : Tree) : Prop :=
  ∀ edge ∈ core.edges, tree.HasEdge edge

/-- A key-and-edge assertion about one state only. -/
def Holds (core : ProtectedCore) (tree : Tree) : Prop :=
  core.KeysHold tree ∧ core.EdgesHold tree

/-- Endpoint key identity used by A/B.  It deliberately says nothing about
    direct parent-child edges during intermediate rotations or edge splits. -/
def KeysPreserved (core : ProtectedCore) (before after : Tree) : Prop :=
  core.KeysHold before ∧ core.KeysHold after

/-- Optional endpoint assertion for later lemmas.  This does not assert that
    edges hold in intermediate algorithm states and is not used by A/B. -/
def HoldsAtEndpoints (core : ProtectedCore) (before after : Tree) : Prop :=
  core.Holds before ∧ core.Holds after

end ProtectedCore

end RedBlackRat
