import RedBlackRat.Construction.RecolorSpec

namespace RedBlackRat.Construction

open RedBlackRat
open RedBlackRat.CLRS

/-- Complete insert and delete operations, with no new small-step semantics. -/
def GenuineOperationStep (operation : Operation)
    (before after : Tree) : Prop :=
  match operation with
  | .insert key => Insert before key after
  | .delete key => Delete before key after

abbrev GenuineRun := Run GenuineOperationStep

theorem GenuineRun.append
    {first second : List Operation} {before middle after : Tree}
    (firstRun : GenuineRun first before middle)
    (suffix : GenuineRun second middle after) :
    GenuineRun (first ++ second) before after := by
  induction firstRun with
  | nil => simpa using suffix
  | cons step tail ih => exact .cons step (ih suffix)

theorem RBInsertRun.toGenuineRun
    {keys : List Rat} {before after : Tree}
    (run : RBInsertRun keys before after) :
    GenuineRun (keys.map Operation.insert) before after := by
  induction run with
  | nil => exact .nil _
  | cons beforeLegal insertion middleLegal tail ih =>
      exact .cons insertion ih

theorem LocalDeleteRun.toGenuineRun
    {context : Context} {keys : List Rat} {before after : Tree}
    (run : LocalDeleteRun context keys before after) :
    GenuineRun (keys.map Operation.delete) before after := by
  induction run with
  | nil => exact .nil _
  | cons beforeLegal trace within tail ih =>
      exact .cons ⟨trace⟩ ih

theorem RecolorWitness.toGenuineRun
    {height : Nat} {whole : Tree} {context : Context}
    {q a b : Rat} {al ar bl br : Tree}
    (witness : RecolorWitness height whole context q a b al ar bl br) :
    GenuineRun
      (witness.insertProgram.map Operation.insert ++
        witness.deleteProgram.map Operation.delete)
      whole (recolorResult context q a b al ar bl br) :=
  GenuineRun.append
    (RBInsertRun.toGenuineRun witness.insertRun)
    (LocalDeleteRun.toGenuineRun witness.deleteRun)

end RedBlackRat.Construction
