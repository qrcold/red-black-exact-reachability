import RedBlackRat.Construction.BoundaryPeak

namespace RedBlackRat.Construction

open RedBlackRat
open RedBlackRat.CLRS

/-- Number of keys from one Recolor batch present at a complete-operation
    boundary.  The batch is proved `Nodup` before this is used as a node count. -/
def batchLiveCount (batch : List Rat) (tree : Tree) : Nat :=
  (batch.filter fun key => key ∈ tree.keys).length

theorem batchLiveCount_le (batch : List Rat) (tree : Tree) :
    batchLiveCount batch tree ≤ batch.length := by
  simpa [batchLiveCount] using
    List.length_filter_le (fun key => key ∈ tree.keys) batch

theorem batchLiveCount_eq_length {batch : List Rat} {tree : Tree}
    (allPresent : ∀ key ∈ batch, key ∈ tree.keys) :
    batchLiveCount batch tree = batch.length := by
  induction batch with
  | nil => rfl
  | cons key rest ih =>
      have here : key ∈ tree.keys := allPresent key (by simp)
      have restPresent : ∀ candidate ∈ rest, candidate ∈ tree.keys := by
        intro candidate member
        exact allPresent candidate (by simp [member])
      have tailEq := ih restPresent
      simpa [batchLiveCount, here] using tailEq

theorem batchLiveCount_eq_zero {batch : List Rat} {tree : Tree}
    (nonePresent : ∀ key ∈ batch, key ∉ tree.keys) :
    batchLiveCount batch tree = 0 := by
  induction batch with
  | nil => rfl
  | cons key rest ih =>
      have here : key ∉ tree.keys := nonePresent key (by simp)
      have restAbsent : ∀ candidate ∈ rest, candidate ∉ tree.keys := by
        intro candidate member
        exact nonePresent candidate (by simp [member])
      have tailEq := ih restAbsent
      simpa [batchLiveCount, here] using tailEq

/-- The maximum live count for a fixed batch over the boundaries of an
    existing genuine run; this does not define another execution relation. -/
inductive BatchLivePeak (batch : List Rat) :
    {program : List Operation} → {before after : Tree} →
      GenuineRun program before after → Nat → Prop where
  | nil (tree : Tree) :
      BatchLivePeak batch (Run.nil tree) (batchLiveCount batch tree)
  | cons {operation : Operation} {before middle after : Tree}
      {program : List Operation} {tail : GenuineRun program middle after}
      {tailPeak : Nat}
      (step : GenuineOperationStep operation before middle)
      (cert : BatchLivePeak batch tail tailPeak) :
      BatchLivePeak batch (Run.cons step tail)
        (max (batchLiveCount batch before) tailPeak)

namespace BatchLivePeak

theorem exists_peak {batch program before after}
    (run : GenuineRun program before after) :
    ∃ peak, BatchLivePeak batch run peak := by
  induction run with
  | nil tree => exact ⟨_, .nil tree⟩
  | cons step tail ih =>
      rcases ih with ⟨peak, cert⟩
      exact ⟨_, .cons step cert⟩

theorem start_le {batch program before after}
    {run : GenuineRun program before after} {peak : Nat}
    (cert : BatchLivePeak batch run peak) :
    batchLiveCount batch before ≤ peak := by
  cases cert with
  | nil => exact Nat.le_refl _
  | cons _ _ => exact Nat.le_max_left _ _

theorem finish_le {batch program before after}
    {run : GenuineRun program before after} {peak : Nat}
    (cert : BatchLivePeak batch run peak) :
    batchLiveCount batch after ≤ peak := by
  induction cert with
  | nil => exact Nat.le_refl _
  | cons step cert ih => exact Nat.le_trans ih (Nat.le_max_right _ _)

theorem le_batch_length {batch program before after}
    {run : GenuineRun program before after} {peak : Nat}
    (cert : BatchLivePeak batch run peak) :
    peak ≤ batch.length := by
  induction cert with
  | nil tree => exact batchLiveCount_le batch tree
  | cons step cert ih =>
      exact Nat.max_le.mpr ⟨batchLiveCount_le batch _, ih⟩

theorem append {batch first second before middle after}
    {firstRun : GenuineRun first before middle}
    {secondRun : GenuineRun second middle after}
    {firstPeak secondPeak : Nat}
    (firstCert : BatchLivePeak batch firstRun firstPeak)
    (secondCert : BatchLivePeak batch secondRun secondPeak) :
    BatchLivePeak batch (GenuineRun.append firstRun secondRun)
      (max firstPeak secondPeak) := by
  induction firstCert with
  | nil tree =>
      simpa [Nat.max_eq_right secondCert.start_le] using secondCert
  | cons step cert ih =>
      simpa [Nat.max_assoc] using
        (BatchLivePeak.cons step (ih secondCert))

end BatchLivePeak

/-- All keys inserted by a successful insertion run are distinct. -/
theorem RBInsertRun.program_nodup
    {program : List Rat} {before after : Tree}
    (run : RBInsertRun program before after) :
    program.Nodup := by
  have main : ∀ {keys first last},
      RBInsertRun keys first last →
      keys.Nodup ∧ (∀ key ∈ keys, key ∉ first.keys) := by
    intro keys first last run
    induction run with
    | nil => simp
    | @cons key rest first middle last beforeLegal insertion
        middleLegal tail ih =>
        rcases ih with ⟨tailNodup, tailFresh⟩
        rcases insertion with ⟨trace⟩
        have inserted : key ∈ middle.keys :=
          trace.keysPerm.mem_iff.mpr (by simp)
        have keyNotTail : key ∉ rest := by
          intro member
          exact tailFresh key member inserted
        constructor
        · exact List.nodup_cons.mpr ⟨keyNotTail, tailNodup⟩
        · intro candidate member
          rcases List.mem_cons.mp member with equal | restMember
          · subst candidate
            exact trace.fresh
          · intro oldMember
            exact tailFresh candidate restMember
              (trace.keysPerm.mem_iff.mpr (by simp [oldMember]))
  exact (main run).1

theorem RecolorWitness.batchLivePeak_exact
    {height : Nat} {whole : Tree} {context : Context}
    {q a b : Rat} {al ar bl br : Tree}
    (w : RecolorWitness height whole context q a b al ar bl br) :
    BatchLivePeak w.insertProgram w.toGenuineRun
      w.insertProgram.length := by
  have allPresent : ∀ key ∈ w.insertProgram,
      key ∈ w.afterInsert.keys := by
    intro key member
    exact (w.insertRun.mem_final_iff key).2 (Or.inl member)
  have atMiddle := batchLiveCount_eq_length allPresent
  rcases BatchLivePeak.exists_peak (batch := w.insertProgram)
      (RBInsertRun.toGenuineRun w.insertRun) with
    ⟨insertPeak, insertCert⟩
  have insertExact : insertPeak = w.insertProgram.length := by
    have lower := insertCert.finish_le
    have upper := insertCert.le_batch_length
    omega
  rcases BatchLivePeak.exists_peak (batch := w.insertProgram)
      (LocalDeleteRun.toGenuineRun w.deleteRun) with
    ⟨deletePeak, deleteCert⟩
  have deleteUpper := deleteCert.le_batch_length
  have combined := BatchLivePeak.append insertCert deleteCert
  simpa [RecolorWitness.toGenuineRun, insertExact,
    Nat.max_eq_left deleteUpper] using combined

theorem RecolorWitness.batchLive_start_zero
    {height : Nat} {whole : Tree} {context : Context}
    {q a b : Rat} {al ar bl br : Tree}
    (w : RecolorWitness height whole context q a b al ar bl br) :
    batchLiveCount w.insertProgram whole = 0 :=
  batchLiveCount_eq_zero w.insertFresh

theorem RecolorWitness.batchLive_afterInsert_exact
    {height : Nat} {whole : Tree} {context : Context}
    {q a b : Rat} {al ar bl br : Tree}
    (w : RecolorWitness height whole context q a b al ar bl br) :
    batchLiveCount w.insertProgram w.afterInsert =
      w.insertProgram.length := by
  apply batchLiveCount_eq_length
  intro key member
  exact (w.insertRun.mem_final_iff key).2 (Or.inl member)

theorem RecolorWitness.batchLive_finish_zero
    {height : Nat} {whole : Tree} {context : Context}
    {q a b : Rat} {al ar bl br : Tree}
    (w : RecolorWitness height whole context q a b al ar bl br) :
    batchLiveCount w.insertProgram
      (recolorResult context q a b al ar bl br) = 0 :=
  batchLiveCount_eq_zero w.noTemporaryKeys

/-- A numerical certificate for a program assembled from genuine-node
    insertions and complete Recolor blocks.  Each Recolor constructor is a
    finished batch, so `append` composes peaks by `max`. -/
inductive AuxiliaryLivePeak :
    {program : List Operation} → {before after : Tree} →
      GenuineRun program before after → Nat → Prop where
  | empty (tree : Tree) : AuxiliaryLivePeak (Run.nil tree) 0
  | genuineInsert {before after : Tree} {key : Rat}
      (insertion : Insert before key after) :
      AuxiliaryLivePeak
        (Run.cons (show GenuineOperationStep (.insert key) before after
          from insertion) (Run.nil after)) 0
  | recolor {height : Nat} {whole : Tree} {context : Context}
      {q a b : Rat} {al ar bl br : Tree}
      (w : RecolorWitness height whole context q a b al ar bl br)
      (cert : BatchLivePeak w.insertProgram w.toGenuineRun
        w.insertProgram.length)
      (startZero : batchLiveCount w.insertProgram whole = 0)
      (finishZero : batchLiveCount w.insertProgram
        (recolorResult context q a b al ar bl br) = 0) :
      AuxiliaryLivePeak w.toGenuineRun w.insertProgram.length
  | append {first second : List Operation} {before middle after : Tree}
      {firstRun : GenuineRun first before middle}
      {secondRun : GenuineRun second middle after}
      {firstPeak secondPeak : Nat}
      (firstCert : AuxiliaryLivePeak firstRun firstPeak)
      (secondCert : AuxiliaryLivePeak secondRun secondPeak) :
      AuxiliaryLivePeak (GenuineRun.append firstRun secondRun)
        (max firstPeak secondPeak)

theorem AuxiliaryLivePeak.transport_finish
    {program : List Operation} {before firstFinish secondFinish : Tree}
    (finishEq : firstFinish = secondFinish)
    {firstRun : GenuineRun program before firstFinish}
    {secondRun : GenuineRun program before secondFinish}
    {peak : Nat}
    (cert : AuxiliaryLivePeak firstRun peak) :
    AuxiliaryLivePeak secondRun peak := by
  subst secondFinish
  exact cert

end RedBlackRat.Construction
