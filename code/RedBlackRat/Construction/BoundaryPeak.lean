import RedBlackRat.Construction.GenuineRunSpec
import RedBlackRat.CLRS.DeleteCorrect

namespace RedBlackRat.Construction

open RedBlackRat
open RedBlackRat.CLRS

private def cursorNodeContribution (cursor : Cursor) : Nat :=
  (cursor.map fun frame => 1 + frame.sibling.nodeCount).sum

private theorem frame_plug_nodeCount (frame : Frame) (focus : Tree) :
    (frame.plug focus).nodeCount =
      focus.nodeCount + 1 + frame.sibling.nodeCount := by
  cases frame with
  | mk side color key sibling =>
      cases side <;> simp [Frame.plug, Tree.nodeCount] <;> omega

private theorem cursor_plug_nodeCount (cursor : Cursor) (focus : Tree) :
    (cursor.plug focus).nodeCount =
      focus.nodeCount + cursorNodeContribution cursor := by
  induction cursor generalizing focus with
  | nil => simp [Cursor.plug, cursorNodeContribution]
  | cons frame outer ih =>
      rw [Cursor.plug, ih, frame_plug_nodeCount]
      simp [cursorNodeContribution]
      omega

private theorem cursorNodeContribution_append (inner outer : Cursor) :
    cursorNodeContribution (inner ++ outer) =
      cursorNodeContribution inner + cursorNodeContribution outer := by
  simp [cursorNodeContribution, List.map_append, List.sum_append]

private theorem tree_recolor_nodeCount (tree : Tree) (color : Color) :
    (tree.recolor color).nodeCount = tree.nodeCount := by
  cases tree <;> rfl

theorem Context.plug_recolor_nodeCount (context : Context)
    (tree : Tree) (color : Color) :
    (context.plug (tree.recolor color)).nodeCount =
      (context.plug tree).nodeCount := by
  simp [Context.plug, cursor_plug_nodeCount, tree_recolor_nodeCount]

theorem Context.plug_nodeCount_add_one (context : Context)
    {before after : Tree}
    (count : after.nodeCount = before.nodeCount + 1) :
    (context.plug after).nodeCount =
      (context.plug before).nodeCount + 1 := by
  simp [Context.plug, cursor_plug_nodeCount]
  omega

theorem DeleteStep.whole_nodeCount_le {before after : DeleteState}
    (step : DeleteStep before after) :
    after.whole.nodeCount ≤ before.whole.nodeCount := by
  cases step <;>
    simp [DeleteState.whole, Cursor.plug_append,
      cursor_plug_nodeCount, frame_plug_nodeCount,
      cursorNodeContribution, Cursor.plug,
      Frame.left, Frame.right, Tree.nodeCount,
      tree_recolor_nodeCount] <;>
    omega

theorem DeleteChain.last_nodeCount_le_first
    {first : DeleteState} {rest : List DeleteState}
    (chain : DeleteChain (first :: rest))
    {last : DeleteState}
    (endEq : (first :: rest).getLast? = some last) :
    last.whole.nodeCount ≤ first.whole.nodeCount := by
  cases chain with
  | singleton state =>
      simp at endEq
      subst last
      exact Nat.le_refl _
  | cons step tail =>
      exact Nat.le_trans
        (DeleteChain.last_nodeCount_le_first tail (by simpa using endEq))
        (DeleteStep.whole_nodeCount_le step)

theorem DeleteTrace.nodeCount_le_before
    {before after : Tree} {key : Rat}
    (trace : DeleteTrace before key after) :
    after.nodeCount ≤ before.nodeCount := by
  cases states : trace.states with
  | nil =>
      have chain : DeleteChain [] := by simpa [states] using trace.chain
      cases chain
  | cons first rest =>
      have firstEq : first = DeleteState.start before key := by
        simpa [states] using trace.begins
      subst first
      have chain : DeleteChain (DeleteState.start before key :: rest) := by
        simpa [states] using trace.chain
      have endEq :
          (DeleteState.start before key :: rest).getLast? =
            some (DeleteState.finished after key) := by
        simpa [states] using trace.ends
      simpa [DeleteState.whole, DeleteState.start,
        DeleteState.finished, Cursor.plug] using
        DeleteChain.last_nodeCount_le_first chain endEq

theorem Delete.nodeCount_le_before
    {before after : Tree} {key : Rat}
    (deletion : Delete before key after) :
    after.nodeCount ≤ before.nodeCount := by
  rcases deletion with ⟨trace⟩
  exact DeleteTrace.nodeCount_le_before trace

theorem Insert.nodeCount_succ
    {before after : Tree} {key : Rat}
    (insertion : Insert before key after) :
    after.nodeCount = before.nodeCount + 1 := by
  have lengths := insertion.keysPerm.length_eq
  simpa [Tree.keys_length_eq_nodeCount] using lengths

theorem GenuineOperationStep.deterministic
    {operation : Operation} {before after₁ after₂ : Tree}
    (first : GenuineOperationStep operation before after₁)
    (second : GenuineOperationStep operation before after₂) :
    after₁ = after₂ := by
  cases operation with
  | insert key => exact Insert.deterministic first second
  | delete key => exact Delete.deterministic first second

/-- The maximum node count at complete-operation boundaries of this exact
    `GenuineRun`. The run remains the sole execution semantics. -/
inductive BoundaryPeak :
    {program : List Operation} → {before after : Tree} →
      GenuineRun program before after → Nat → Prop where
  | nil (tree : Tree) :
      BoundaryPeak (Run.nil tree) tree.nodeCount
  | cons {operation : Operation} {before middle after : Tree}
      {program : List Operation} {tail : GenuineRun program middle after}
      {tailPeak : Nat}
      (step : GenuineOperationStep operation before middle)
      (cert : BoundaryPeak tail tailPeak) :
      BoundaryPeak (Run.cons step tail)
        (max before.nodeCount tailPeak)

namespace BoundaryPeak

theorem exists_peak {program before after}
    (run : GenuineRun program before after) :
    ∃ peak, BoundaryPeak run peak := by
  induction run with
  | nil tree => exact ⟨tree.nodeCount, .nil tree⟩
  | cons step tail ih =>
      rcases ih with ⟨peak, cert⟩
      exact ⟨max _ peak, .cons step cert⟩

theorem unique {program before after}
    {run : GenuineRun program before after} {first second : Nat}
    (firstCert : BoundaryPeak run first)
    (secondCert : BoundaryPeak run second) :
    first = second := by
  induction firstCert generalizing second with
  | nil tree =>
      cases secondCert
      rfl
  | cons step cert ih =>
      cases secondCert with
      | cons otherStep other =>
          have middleEq :=
            GenuineOperationStep.deterministic step otherStep
          subst middleEq
          congr 1
          exact ih other

theorem start_le {program before after}
    {run : GenuineRun program before after} {peak : Nat}
    (cert : BoundaryPeak run peak) : before.nodeCount ≤ peak := by
  cases cert with
  | nil => exact Nat.le_refl _
  | cons _ _ => exact Nat.le_max_left _ _

theorem finish_le {program before after}
    {run : GenuineRun program before after} {peak : Nat}
    (cert : BoundaryPeak run peak) : after.nodeCount ≤ peak := by
  induction cert with
  | nil => exact Nat.le_refl _
  | cons step cert ih => exact Nat.le_trans ih (Nat.le_max_right _ _)

theorem append {first second : List Operation}
    {before middle after : Tree}
    {firstRun : GenuineRun first before middle}
    {secondRun : GenuineRun second middle after}
    {firstPeak secondPeak : Nat}
    (firstCert : BoundaryPeak firstRun firstPeak)
    (secondCert : BoundaryPeak secondRun secondPeak) :
    BoundaryPeak (GenuineRun.append firstRun secondRun)
      (max firstPeak secondPeak) := by
  induction firstCert with
  | nil tree =>
      simpa [Nat.max_eq_right secondCert.start_le] using secondCert
  | cons step cert ih =>
      simpa [Nat.max_assoc] using
        (BoundaryPeak.cons step (ih secondCert))

end BoundaryPeak

theorem BoundaryPeak.single_insert
    {before after : Tree} {key : Rat}
    (insertion : Insert before key after) :
    BoundaryPeak
      (Run.cons (operation := .insert key) insertion (Run.nil after))
      after.nodeCount := by
  have count := Insert.nodeCount_succ insertion
  have le : before.nodeCount ≤ after.nodeCount := by omega
  simpa [Nat.max_eq_right le] using
    (BoundaryPeak.cons (operation := .insert key) insertion
      (BoundaryPeak.nil after))

theorem RBInsertRun.nodeCount_le
    {keys : List Rat} {before after : Tree}
    (run : RBInsertRun keys before after) :
    before.nodeCount ≤ after.nodeCount := by
  induction run with
  | nil => exact Nat.le_refl _
  | cons beforeLegal insertion middleLegal tail ih =>
      have stepCount := Insert.nodeCount_succ insertion
      omega

theorem RBInsertRun.boundaryPeak_final
    {keys : List Rat} {before after : Tree}
    (run : RBInsertRun keys before after) :
    BoundaryPeak (RBInsertRun.toGenuineRun run) after.nodeCount := by
  induction keys generalizing before after with
  | nil =>
      cases run with
      | nil => exact .nil _
  | cons key keys ih =>
      cases run with
      | cons beforeLegal insertion middleLegal tail =>
      have tailCert := ih tail
      have leFinal : before.nodeCount ≤ after.nodeCount := by
        have stepCount := Insert.nodeCount_succ insertion
        have tailCount := RBInsertRun.nodeCount_le tail
        omega
      simpa [RBInsertRun.toGenuineRun,
        Nat.max_eq_right leFinal] using
        (BoundaryPeak.cons (operation := .insert _) insertion tailCert)

theorem LocalDeleteRun.nodeCount_le
    {context : Context} {keys : List Rat} {before after : Tree}
    (run : LocalDeleteRun context keys before after) :
    after.nodeCount ≤ before.nodeCount := by
  induction run with
  | nil => exact Nat.le_refl _
  | cons beforeLegal trace within tail ih =>
      exact Nat.le_trans ih (DeleteTrace.nodeCount_le_before trace)

theorem LocalDeleteRun.boundaryPeak_initial
    {context : Context} {keys : List Rat} {before after : Tree}
    (run : LocalDeleteRun context keys before after) :
    BoundaryPeak (LocalDeleteRun.toGenuineRun run) before.nodeCount := by
  induction keys generalizing before after with
  | nil =>
      cases run with
      | nil => exact .nil _
  | cons key keys ih =>
      cases run with
      | cons beforeLegal trace within tail =>
          have tailCert := ih tail
          have leInitial := DeleteTrace.nodeCount_le_before trace
          simpa [LocalDeleteRun.toGenuineRun,
            Nat.max_eq_left leInitial] using
            (BoundaryPeak.cons (operation := .delete _)
              (show Delete _ _ _ from ⟨trace⟩) tailCert)

theorem RBInsertRun.nodeCount_eq_add_length
    {keys : List Rat} {before after : Tree}
    (run : RBInsertRun keys before after) :
    after.nodeCount = before.nodeCount + keys.length := by
  induction keys generalizing before after with
  | nil =>
      cases run with
      | nil => simp
  | cons key keys ih =>
      cases run with
      | cons beforeLegal insertion middleLegal tail =>
          have stepCount := Insert.nodeCount_succ insertion
          have tailCount := ih tail
          simp only [List.length_cons]
          omega

theorem RecolorWitness.boundaryPeak_afterInsert
    {height : Nat} {whole : Tree} {context : Context}
    {q a b : Rat} {al ar bl br : Tree}
    (w : RecolorWitness height whole context q a b al ar bl br) :
    BoundaryPeak (RecolorWitness.toGenuineRun w)
      w.afterInsert.nodeCount := by
  have insertCert := RBInsertRun.boundaryPeak_final w.insertRun
  have deleteCert := LocalDeleteRun.boundaryPeak_initial w.deleteRun
  have combined := BoundaryPeak.append insertCert deleteCert
  simpa only [Nat.max_self] using combined

theorem RecolorWitness.afterInsert_nodeCount
    {height : Nat} {whole : Tree} {context : Context}
    {q a b : Rat} {al ar bl br : Tree}
    (w : RecolorWitness height whole context q a b al ar bl br) :
    w.afterInsert.nodeCount =
      whole.nodeCount + (2 ^ (height + 1) - 1) := by
  rw [RBInsertRun.nodeCount_eq_add_length w.insertRun, w.insertCount]

theorem RecolorWitness.boundaryPeak_exact
    {height : Nat} {whole : Tree} {context : Context}
    {q a b : Rat} {al ar bl br : Tree}
    (w : RecolorWitness height whole context q a b al ar bl br) :
    BoundaryPeak (RecolorWitness.toGenuineRun w)
      (whole.nodeCount + (2 ^ (height + 1) - 1)) := by
  rw [← w.afterInsert_nodeCount]
  exact w.boundaryPeak_afterInsert

theorem BoundaryPeak.transport_finish
    {program : List Operation} {before firstFinish secondFinish : Tree}
    (finishEq : firstFinish = secondFinish)
    {firstRun : GenuineRun program before firstFinish}
    {secondRun : GenuineRun program before secondFinish}
    {peak : Nat}
    (cert : BoundaryPeak firstRun peak) :
    BoundaryPeak secondRun peak := by
  subst secondFinish
  exact cert

end RedBlackRat.Construction
