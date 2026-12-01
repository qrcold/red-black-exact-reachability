import RedBlackRat.Construction.PruneChain

namespace RedBlackRat.Construction

open RedBlackRat
open RedBlackRat.CLRS

/-- Only a thin wrapper around the existing genuine CLRS operation run. -/
def Reachable (target : Tree) : Prop :=
  ∃ program : List Operation, GenuineRun program .nil target

/-- The one-node base case is the literal place/root/finalize CLRS trace. -/
theorem insert_singleton (key : Rat) :
    Insert .nil key (.node .black key .nil .nil) := by
  let red := Tree.node .red key .nil .nil
  let black := Tree.node .black key .nil .nil
  refine ⟨{
    states := [⟨key, .nil, [], .descend⟩,
      ⟨key, red, [], .fixup⟩,
      ⟨key, red, [], .rootFinalize⟩,
      ⟨key, black, [], .done⟩]
    chain := ?_
    begins := rfl
    ends := rfl
    fresh := by simp [Tree.keys]
  }⟩
  apply InsertChain.cons InsertStep.place
  apply InsertChain.cons InsertStep.fixupAtRoot
  apply InsertChain.cons
  · simpa [red, black, Tree.recolor] using
      (InsertStep.finalizeRoot (key := key) (tree := red))
  · exact .singleton _

/-- A certificate for the exact length of the program selected by the
    reachability induction.  Each step retains its actual prune/restore
    witness and the cost of the preceding smaller tree. -/
inductive ReachabilityUpdateCount : Tree → Nat → Prop where
  | empty : ReachabilityUpdateCount .nil 0
  | singleton (key : Rat) :
      ReachabilityUpdateCount (.node .black key .nil .nil) 1
  | redLeaf {target : Tree} {key : Rat} {priorCount : Nat}
      (restore : PruneRestoreQuantitativeWitness target key 1)
      (prior : ReachabilityUpdateCount restore.smaller priorCount) :
      ReachabilityUpdateCount target (priorCount + 1)
  | redTop {target : Tree} {leaf : Rat} {height priorCount : Nat}
      (restore : PruneRestoreQuantitativeWitness target leaf
        (restoreUpdateCount (height + 1) +
          2 * (2 ^ (height + 1) - 1)))
      (prior : ReachabilityUpdateCount restore.smaller priorCount) :
      ReachabilityUpdateCount target
        (priorCount + restoreUpdateCount (height + 1) +
          2 * (2 ^ (height + 1) - 1))
  | allBlackRoot {target : Tree} {leaf : Rat} {height priorCount : Nat}
      (restore : PruneRestoreQuantitativeWitness target leaf
        (restoreUpdateCount (height + 1) +
          2 * (2 ^ (height + 1) - 1)))
      (prior : ReachabilityUpdateCount restore.smaller priorCount) :
      ReachabilityUpdateCount target
        (priorCount + restoreUpdateCount (height + 1) +
          2 * (2 ^ (height + 1) - 1))

/-- A Type-valued alignment certificate: its indices include the actual
    program and exact count, so the selected restore witness cannot be
    replaced by an unrelated proof of the Prop-valued cost recurrence. -/
inductive ReachabilityPruneAligned :
    (target : Tree) → (program : List Operation) → (count : Nat) →
      {terminal : Tree} → PruneChain target terminal → Type where
  | empty : ReachabilityPruneAligned .nil [] 0 (.refl .nil)
  | singleton (key : Rat) :
      ReachabilityPruneAligned (.node .black key .nil .nil)
        [.insert key] 1 (.refl _)
  | redLeaf {target terminal : Tree} {key : Rat} {priorCount : Nat}
      {context : Context}
      (located : context.Locates target (.node .red key .nil .nil))
      (restore : PruneRestoreQuantitativeWitness target key 1)
      (priorProgram : List Operation)
      (step : PruneStep target restore.smaller)
      (sameSmaller : restore.smaller = context.plug .nil)
      (sameDeleted : step.deleted = key)
      (tail : PruneChain restore.smaller terminal)
      (aligned : ReachabilityPruneAligned restore.smaller priorProgram
        priorCount tail) :
      ReachabilityPruneAligned target
        (priorProgram ++ restore.program) (priorCount + 1)
        (.cons step tail)
  | redTop {target terminal left right pruned : Tree}
      {context : Context} {root leaf : Rat} {height priorCount : Nat}
      (path : BlackLeftPrune (height + 1) left leaf pruned)
      (rightShape : IsE (height + 1) right)
      (located : context.Locates target (.node .red root left right))
      (restore : PruneRestoreQuantitativeWitness target leaf
        (restoreUpdateCount (height + 1) +
          2 * (2 ^ (height + 1) - 1)))
      (priorProgram : List Operation)
      (step : PruneStep target restore.smaller)
      (sameSmaller : restore.smaller = context.plug
        (.node .black root pruned (right.recolor .red)))
      (sameDeleted : step.deleted = leaf)
      (marked : RootedAt root
        (.node .black root pruned (right.recolor .red)) restore.smaller)
      (tail : PruneChain restore.smaller terminal)
      (aligned : ReachabilityPruneAligned restore.smaller priorProgram
        priorCount tail) :
      ReachabilityPruneAligned target
        (priorProgram ++ restore.program)
        (priorCount +
          (restoreUpdateCount (height + 1) +
            2 * (2 ^ (height + 1) - 1))) (.cons step tail)
  | allBlackRoot {terminal left right pruned : Tree}
      {root leaf : Rat} {height priorCount : Nat}
      (path : BlackLeftPrune (height + 1) left leaf pruned)
      (rightShape : IsE (height + 1) right)
      (restore : PruneRestoreQuantitativeWitness
        (.node .black root left right) leaf
        (restoreUpdateCount (height + 1) +
          2 * (2 ^ (height + 1) - 1)))
      (priorProgram : List Operation)
      (step : PruneStep (.node .black root left right) restore.smaller)
      (sameSmaller : restore.smaller =
        .node .black root pruned (right.recolor .red))
      (sameDeleted : step.deleted = leaf)
      (marked : RootedAt root
        (.node .black root pruned (right.recolor .red)) restore.smaller)
      (tail : PruneChain restore.smaller terminal)
      (aligned : ReachabilityPruneAligned restore.smaller priorProgram
        priorCount tail) :
      ReachabilityPruneAligned (.node .black root left right)
        (priorProgram ++ restore.program)
        (priorCount +
          (restoreUpdateCount (height + 1) +
            2 * (2 ^ (height + 1) - 1))) (.cons step tail)

/-- Recover the old exact cost recurrence from the very restore witnesses
    retained in the aligned, program-indexed history. -/
theorem ReachabilityPruneAligned.updateRecurrence
    {target terminal : Tree} {program : List Operation} {count : Nat}
    {chain : PruneChain target terminal}
    (aligned : ReachabilityPruneAligned target program count chain) :
    ReachabilityUpdateCount target count := by
  induction aligned with
  | empty => exact .empty
  | singleton key => exact .singleton key
  | redLeaf located restore priorProgram step sameSmaller sameDeleted
      tail aligned ih =>
      exact .redLeaf restore ih
  | redTop path rightShape located restore priorProgram step sameSmaller
      sameDeleted marked tail aligned ih =>
      simpa only [Nat.add_assoc] using
        (ReachabilityUpdateCount.redTop restore ih)
  | allBlackRoot path rightShape restore priorProgram step sameSmaller
      sameDeleted marked tail aligned ih =>
      simpa only [Nat.add_assoc] using
        (ReachabilityUpdateCount.allBlackRoot restore ih)

/-- Counts only temporary insertions inside Recolor blocks.  Each
    constructor retains the actual restore witness used by the induction. -/
inductive ReachabilityAuxCreationCount : Tree → Nat → Prop where
  | empty : ReachabilityAuxCreationCount .nil 0
  | singleton (key : Rat) :
      ReachabilityAuxCreationCount (.node .black key .nil .nil) 0
  | redLeaf {target : Tree} {key : Rat} {priorCount : Nat}
      (restore : PruneRestoreQuantitativeWitness target key 1)
      (zero : restore.auxCreationCount = 0)
      (prior : ReachabilityAuxCreationCount restore.smaller priorCount) :
      ReachabilityAuxCreationCount target priorCount
  | redTop {target : Tree} {key : Rat} {height priorCount : Nat}
      (restore : PruneRestoreQuantitativeWitness target key
        (restoreUpdateCount (height + 1) +
          2 * (2 ^ (height + 1) - 1)))
      (exact : restore.auxCreationCount =
        restoreAuxCreationCount (height + 2))
      (prior : ReachabilityAuxCreationCount restore.smaller priorCount) :
      ReachabilityAuxCreationCount target
        (priorCount + restoreAuxCreationCount (height + 2))
  | allBlackRoot {target : Tree} {key : Rat} {height priorCount : Nat}
      (restore : PruneRestoreQuantitativeWitness target key
        (restoreUpdateCount (height + 1) +
          2 * (2 ^ (height + 1) - 1)))
      (exact : restore.auxCreationCount =
        restoreAuxCreationCount (height + 2))
      (prior : ReachabilityAuxCreationCount restore.smaller priorCount) :
      ReachabilityAuxCreationCount target
        (priorCount + restoreAuxCreationCount (height + 2))

/-- Exact `max` recurrence for the live temporary batch count of the
    selected reachability construction. -/
inductive ReachabilityAuxLiveRecurrence : Tree → Nat → Prop where
  | empty : ReachabilityAuxLiveRecurrence .nil 0
  | singleton (key : Rat) :
      ReachabilityAuxLiveRecurrence (.node .black key .nil .nil) 0
  | redLeaf {target : Tree} {key : Rat} {priorPeak : Nat}
      (restore : PruneRestoreQuantitativeWitness target key 1)
      (zero : restore.auxLivePeak = 0)
      (prior : ReachabilityAuxLiveRecurrence restore.smaller priorPeak) :
      ReachabilityAuxLiveRecurrence target priorPeak
  | redTop {target : Tree} {key : Rat} {height priorPeak : Nat}
      (restore : PruneRestoreQuantitativeWitness target key
        (restoreUpdateCount (height + 1) +
          2 * (2 ^ (height + 1) - 1)))
      (prior : ReachabilityAuxLiveRecurrence restore.smaller priorPeak) :
      ReachabilityAuxLiveRecurrence target
        (max priorPeak restore.auxLivePeak)
  | allBlackRoot {target : Tree} {key : Rat} {height priorPeak : Nat}
      (restore : PruneRestoreQuantitativeWitness target key
        (restoreUpdateCount (height + 1) +
          2 * (2 ^ (height + 1) - 1)))
      (prior : ReachabilityAuxLiveRecurrence restore.smaller priorPeak) :
      ReachabilityAuxLiveRecurrence target
        (max priorPeak restore.auxLivePeak)

/-- A complete genuine run together with the exact recurrence certificate
    for this selected construction witness. -/
structure ReachabilityQuantitativeWitness (target : Tree) where
  program : List Operation
  run : GenuineRun program .nil target
  updateCount : Nat
  programLength : program.length = updateCount
  recurrence : ReachabilityUpdateCount target updateCount

private theorem square_succ (size : Nat) :
    (size + 1) * (size + 1) =
      size * size + 2 * size + 1 := by
  simp only [Nat.add_mul, Nat.mul_add]
  omega

private theorem redLeaf_bound_step (size prior : Nat)
    (positive : 0 < size)
    (previous : prior + 2 * size ≤ size * size + 2) :
    prior + 1 + 2 * (size + 1) ≤
      (size + 1) * (size + 1) + 2 := by
  rw [square_succ]
  omega

private theorem restore_bound_step (size prior restore : Nat)
    (previous : prior + 2 * size ≤ size * size + 2)
    (linear : restore + 3 ≤ 2 * (size + 1)) :
    prior + restore + 2 * (size + 1) ≤
      (size + 1) * (size + 1) + 2 := by
  rw [square_succ]
  omega

private theorem peak_max_bound (first second size : Nat)
    (firstBound : 2 * first + 1 ≤ 3 * size)
    (secondBound : 2 * second + 1 ≤ 3 * size) :
    2 * max first second + 1 ≤ 3 * size := by
  rcases Nat.le_total first second with le | le
  · rw [Nat.max_eq_right le]
    exact secondBound
  · rw [Nat.max_eq_left le]
    exact firstBound

private theorem auxLive_max_bound (first second size : Nat)
    (firstBound : 2 * first + 1 ≤ size)
    (secondBound : 2 * second + 1 ≤ size) :
    2 * max first second + 1 ≤ size := by
  rcases Nat.le_total first second with le | le
  · rw [Nat.max_eq_right le]
    exact secondBound
  · rw [Nat.max_eq_left le]
    exact firstBound

/-- An all-black-root restore batch strictly dominates the preceding
    smaller-tree live peak, on the actual concatenated run. -/
theorem allBlackRoot_auxLive_append_tight
    {first second : List Operation} {smaller target : Tree}
    {firstRun : GenuineRun first .nil smaller}
    {secondRun : GenuineRun second smaller target}
    {firstPeak secondPeak : Nat}
    (firstCert : AuxiliaryLivePeak firstRun firstPeak)
    (secondCert : AuxiliaryLivePeak secondRun secondPeak)
    (count : smaller.nodeCount + 1 = target.nodeCount)
    (firstBound : 2 * firstPeak + 1 ≤ smaller.nodeCount)
    (secondExact : 2 * secondPeak + 1 = target.nodeCount) :
    AuxiliaryLivePeak (GenuineRun.append firstRun secondRun)
      (max firstPeak secondPeak) ∧
    firstPeak < secondPeak ∧
    max firstPeak secondPeak = secondPeak ∧
    2 * max firstPeak secondPeak + 1 = target.nodeCount := by
  have strict : firstPeak < secondPeak := by omega
  have dominates : firstPeak ≤ secondPeak := Nat.le_of_lt strict
  constructor
  · exact .append firstCert secondCert
  constructor
  · exact strict
  constructor
  · exact Nat.max_eq_right dominates
  · rw [Nat.max_eq_right dominates]
    exact secondExact

/-- In the all-black-root branch, the selected restore block attains the
    target-size peak bound and dominates the preceding smaller-tree run. -/
theorem allBlackRoot_boundaryPeak_append_tight
    {first second : List Operation} {smaller target : Tree}
    {firstRun : GenuineRun first .nil smaller}
    {secondRun : GenuineRun second smaller target}
    {firstPeak secondPeak : Nat}
    (firstCert : BoundaryPeak firstRun firstPeak)
    (secondCert : BoundaryPeak secondRun secondPeak)
    (count : smaller.nodeCount + 1 = target.nodeCount)
    (firstBound : 2 * firstPeak + 1 ≤ 3 * smaller.nodeCount)
    (secondExact : 2 * secondPeak + 1 = 3 * target.nodeCount) :
    BoundaryPeak (GenuineRun.append firstRun secondRun)
      (max firstPeak secondPeak) ∧
    max firstPeak secondPeak = secondPeak ∧
    firstPeak < secondPeak ∧
    2 * max firstPeak secondPeak + 1 = 3 * target.nodeCount := by
  have strict : firstPeak < secondPeak := by omega
  have dominates : firstPeak ≤ secondPeak := Nat.le_of_lt strict
  constructor
  · simpa only [Nat.max_eq_right dominates] using
      BoundaryPeak.append firstCert secondCert
  constructor
  · exact Nat.max_eq_right dominates
  constructor
  · exact strict
  · rw [Nat.max_eq_right dominates]
    exact secondExact

/-- A selected exact witness with the node-count-only upper bound. -/
structure ReachabilityBoundedWitness (target : Tree) where
  witness : ReachabilityQuantitativeWitness target
  upperBound : witness.updateCount + 2 * target.nodeCount ≤
    target.nodeCount * target.nodeCount + 2
  peak : Nat
  peakCert : BoundaryPeak witness.run peak
  peakBound : 0 < target.nodeCount →
    2 * peak + 1 ≤ 3 * target.nodeCount
  auxLivePeak : Nat
  auxLiveCert : AuxiliaryLivePeak witness.run auxLivePeak
  auxLiveRecurrence : ReachabilityAuxLiveRecurrence target auxLivePeak
  auxLiveBound : 0 < target.nodeCount →
    2 * auxLivePeak + 1 ≤ target.nodeCount
  auxCreationCount : Nat
  auxRecurrence : ReachabilityAuxCreationCount target auxCreationCount
  updateAuxRelation : witness.updateCount =
    target.nodeCount + 2 * auxCreationCount
  insertCountExact : programInsertCount witness.program =
    target.nodeCount + auxCreationCount
  deleteCountExact : programDeleteCount witness.program = auxCreationCount

/-- A single selected construction witness with its synchronized reverse
    prune history. No restore program is duplicated in the history. -/
structure ReachabilityHistoryWitness (target : Tree) where
  bounded : ReachabilityBoundedWitness target
  terminal : Tree
  terminalBase : PruneTerminal terminal
  chain : PruneChain target terminal
  aligned : ReachabilityPruneAligned target bounded.witness.program
    bounded.witness.updateCount chain

/-- The existing node-count strong induction, carrying the selected
    program, its exact recurrence, and its uniform upper bound. -/
theorem reachableAll_quantitative_history :
    ∀ target : Tree, RBTree target →
      Nonempty (ReachabilityHistoryWitness target) := by
  intro target legal
  have inductionProof : ∀ n (tree : Tree),
      tree.nodeCount = n → RBTree tree →
        Nonempty (ReachabilityHistoryWitness tree) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
        intro tree count treeLegal
        cases pruneCoverage tree treeLegal with
        | @redLeaf context key located blackParent =>
            rcases redLeaf_prune_restore_peak_linear_live_located
                treeLegal located with
              ⟨restorePeak⟩
            let restore := restorePeak.1
            have restorePeakBound := restorePeak.2.1.1
            have restoreLiveZero := restorePeak.2.1.2
            have smallerEq := restorePeak.2.2
            have decreases := restore.count
            rcases ih restore.smaller.nodeCount (by omega)
              restore.smaller rfl restore.smallerRB with ⟨priorHistory⟩
            let priorBounded := priorHistory.bounded
            let prior := priorBounded.witness
            have pruneShape : OneLeafPruneShape key tree restore.smaller := by
              rw [smallerEq, located.1]
              exact redLeaf_oneLeafShape context key
            let step : PruneStep tree restore.smaller :=
              PruneStep.ofShape treeLegal restore.smallerRB pruneShape
            let pruneChain := PruneChain.cons step priorHistory.chain
            let alignment : ReachabilityPruneAligned tree
                (prior.program ++ restore.program)
                (prior.updateCount + 1) pruneChain :=
              .redLeaf located restore prior.program step smallerEq rfl
                priorHistory.chain priorHistory.aligned
            have smallerPositive : 0 < restore.smaller.nodeCount := by
              rcases blackParent with ⟨frame, outer, cursorEq, _⟩
              have strict := Cursor.nodeCount_lt_plug_cons frame outer
                (.node .red key .nil .nil)
              have targetAtLeastTwo : 1 < tree.nodeCount := by
                rw [located.1, Context.plug, cursorEq]
                simpa [Tree.nodeCount] using strict
              omega
            let witness : ReachabilityQuantitativeWitness tree := {
              program := prior.program ++ restore.program
              run := GenuineRun.append prior.run restore.run
              updateCount := prior.updateCount + 1
              programLength := by
                simp only [List.length_append, prior.programLength,
                  restore.programLength]
              recurrence := alignment.updateRecurrence
            }
            exact ⟨{
              bounded := {
              witness := witness
              upperBound := by
                change prior.updateCount + 1 + 2 * tree.nodeCount ≤
                  tree.nodeCount * tree.nodeCount + 2
                rw [← decreases]
                exact redLeaf_bound_step _ _ smallerPositive
                  priorBounded.upperBound
              peak := max priorBounded.peak restore.peak
              peakCert := by
                exact BoundaryPeak.append priorBounded.peakCert
                  restore.peakCert
              peakBound := by
                intro _
                have priorBound := priorBounded.peakBound smallerPositive
                have priorAtTarget :
                    2 * priorBounded.peak + 1 ≤
                      3 * tree.nodeCount := by omega
                exact peak_max_bound _ _ _ priorAtTarget restorePeakBound
              auxLivePeak := priorBounded.auxLivePeak
              auxLiveCert := by
                have cert := AuxiliaryLivePeak.append
                  priorBounded.auxLiveCert restore.auxLiveCert
                have zero : restore.auxLivePeak = 0 := restoreLiveZero
                simpa only [zero, Nat.max_zero] using cert
              auxLiveRecurrence := .redLeaf restore restoreLiveZero
                priorBounded.auxLiveRecurrence
              auxLiveBound := by
                intro _
                have priorBound := priorBounded.auxLiveBound smallerPositive
                omega
              auxCreationCount := priorBounded.auxCreationCount
              auxRecurrence := .redLeaf restore
                restore.redLeaf_auxCreation_exact
                priorBounded.auxRecurrence
              updateAuxRelation := by
                have priorRelation := priorBounded.updateAuxRelation
                change prior.updateCount = restore.smaller.nodeCount +
                  2 * priorBounded.auxCreationCount at priorRelation
                change prior.updateCount + 1 =
                  tree.nodeCount + 2 * priorBounded.auxCreationCount
                omega
              insertCountExact := by
                change programInsertCount (prior.program ++ restore.program) =
                  tree.nodeCount + priorBounded.auxCreationCount
                rw [programInsertCount_append,
                  priorBounded.insertCountExact, restore.insertCountExact]
                have zero := restore.redLeaf_auxCreation_exact
                omega
              deleteCountExact := by
                change programDeleteCount (prior.program ++ restore.program) =
                  priorBounded.auxCreationCount
                rw [programDeleteCount_append,
                  priorBounded.deleteCountExact, restore.deleteCountExact]
                have zero := restore.redLeaf_auxCreation_exact
                omega
              }
              terminal := priorHistory.terminal
              terminalBase := priorHistory.terminalBase
              chain := pruneChain
              aligned := alignment
            }⟩
        | @deepestRed height context root leaf left right pruned
            path rightShape located blackParent =>
            rcases BlackLeftPrune.redTop_prune_restore_peak_linear_live_located
              path rightShape treeLegal located with
              ⟨restorePeak⟩
            let restore := restorePeak.1
            have restorePeakBound := restorePeak.2.1.1
            have restoreLiveExact := restorePeak.2.1.2.1
            have restoreLiveBound := restorePeak.2.1.2.2
            have smallerEq := restorePeak.2.2
            have decreases := restore.count
            rcases ih restore.smaller.nodeCount (by omega)
              restore.smaller rfl restore.smallerRB with ⟨priorHistory⟩
            let priorBounded := priorHistory.bounded
            let prior := priorBounded.witness
            have pruneShape : OneLeafPruneShape leaf tree restore.smaller := by
              rw [smallerEq, located.1]
              exact path.redTop_oneLeafShape context
            let step : PruneStep tree restore.smaller :=
              PruneStep.ofShape treeLegal restore.smallerRB pruneShape
            have markedLocal : RootedAt root
                (.node .black root pruned (right.recolor .red))
                restore.smaller := by
              rw [smallerEq]
              exact ⟨rfl,
                (TreeOccurs.here : TreeOccurs
                  (.node .black root pruned (right.recolor .red)) 0
                  (.node .black root pruned (right.recolor .red))).contextPlug
                    context⟩
            let pruneChain := PruneChain.cons step priorHistory.chain
            let alignment : ReachabilityPruneAligned tree
                (prior.program ++ restore.program)
                (prior.updateCount +
                  (restoreUpdateCount (height + 1) +
                    2 * (2 ^ (height + 1) - 1))) pruneChain :=
              .redTop path rightShape located restore prior.program step
                smallerEq rfl markedLocal priorHistory.chain
                priorHistory.aligned
            have smallerPositive : 0 < restore.smaller.nodeCount := by
              rcases blackParent with ⟨frame, outer, cursorEq, _⟩
              have strict := Cursor.nodeCount_lt_plug_cons frame outer
                (.node .red root left right)
              have targetAtLeastTwo : 1 < tree.nodeCount := by
                rw [located.1, Context.plug, cursorEq]
                have localPositive :
                    0 < (Tree.node .red root left right).nodeCount := by
                  simp [Tree.nodeCount]
                  omega
                omega
              omega
            have restoreLinear :=
              path.redTop_restore_length_linear rightShape located restore
            rw [restore.programLength] at restoreLinear
            let witness : ReachabilityQuantitativeWitness tree := {
              program := prior.program ++ restore.program
              run := GenuineRun.append prior.run restore.run
              updateCount := prior.updateCount +
                (restoreUpdateCount (height + 1) +
                  2 * (2 ^ (height + 1) - 1))
              programLength := by
                simp only [List.length_append, prior.programLength,
                  restore.programLength]
              recurrence := alignment.updateRecurrence
            }
            exact ⟨{
              bounded := {
              witness := witness
              upperBound := by
                change prior.updateCount +
                    (restoreUpdateCount (height + 1) +
                      2 * (2 ^ (height + 1) - 1)) +
                    2 * tree.nodeCount ≤
                  tree.nodeCount * tree.nodeCount + 2
                rw [← decreases] at restoreLinear ⊢
                exact restore_bound_step _ _ _ priorBounded.upperBound
                  restoreLinear
              peak := max priorBounded.peak restore.peak
              peakCert := by
                exact BoundaryPeak.append priorBounded.peakCert
                  restore.peakCert
              peakBound := by
                intro _
                have priorBound := priorBounded.peakBound smallerPositive
                have priorAtTarget :
                    2 * priorBounded.peak + 1 ≤
                      3 * tree.nodeCount := by omega
                exact peak_max_bound _ _ _ priorAtTarget restorePeakBound
              auxLivePeak := max priorBounded.auxLivePeak
                restore.auxLivePeak
              auxLiveCert := .append priorBounded.auxLiveCert
                restore.auxLiveCert
              auxLiveRecurrence := .redTop restore
                priorBounded.auxLiveRecurrence
              auxLiveBound := by
                intro _
                have priorBound := priorBounded.auxLiveBound smallerPositive
                have priorAtTarget :
                    2 * priorBounded.auxLivePeak + 1 ≤
                      tree.nodeCount := by omega
                exact auxLive_max_bound _ _ _ priorAtTarget restoreLiveBound
              auxCreationCount := priorBounded.auxCreationCount +
                restoreAuxCreationCount (height + 2)
              auxRecurrence := .redTop restore
                restore.complex_auxCreation_exact
                priorBounded.auxRecurrence
              updateAuxRelation := by
                have priorRelation := priorBounded.updateAuxRelation
                change prior.updateCount = restore.smaller.nodeCount +
                  2 * priorBounded.auxCreationCount at priorRelation
                have restoreRelation := restore.updateAuxRelation
                rw [restore.programLength] at restoreRelation
                have restoreExact := restore.complex_auxCreation_exact
                change prior.updateCount +
                    (restoreUpdateCount (height + 1) +
                      2 * (2 ^ (height + 1) - 1)) =
                  tree.nodeCount + 2 *
                    (priorBounded.auxCreationCount +
                      restoreAuxCreationCount (height + 2))
                omega
              insertCountExact := by
                change programInsertCount (prior.program ++ restore.program) =
                  tree.nodeCount +
                    (priorBounded.auxCreationCount +
                      restoreAuxCreationCount (height + 2))
                rw [programInsertCount_append,
                  priorBounded.insertCountExact, restore.insertCountExact]
                have exact := restore.complex_auxCreation_exact
                omega
              deleteCountExact := by
                change programDeleteCount (prior.program ++ restore.program) =
                  priorBounded.auxCreationCount +
                    restoreAuxCreationCount (height + 2)
                rw [programDeleteCount_append,
                  priorBounded.deleteCountExact, restore.deleteCountExact]
                exact congrArg (priorBounded.auxCreationCount + ·)
                  restore.complex_auxCreation_exact
              }
              terminal := priorHistory.terminal
              terminalBase := priorHistory.terminalBase
              chain := pruneChain
              aligned := alignment
            }⟩
        | allBlack shape =>
            cases shape with
            | zero =>
                exact ⟨{
                  bounded := {
                  witness := {
                    program := []
                    run := .nil .nil
                    updateCount := 0
                    programLength := rfl
                    recurrence := ReachabilityPruneAligned.empty.updateRecurrence
                  }
                  upperBound := by simp [Tree.nodeCount]
                  peak := 0
                  peakCert := BoundaryPeak.nil .nil
                  peakBound := by simp [Tree.nodeCount]
                  auxLivePeak := 0
                  auxLiveCert := .empty .nil
                  auxLiveRecurrence := .empty
                  auxLiveBound := by simp [Tree.nodeCount]
                  auxCreationCount := 0
                  auxRecurrence := .empty
                  updateAuxRelation := by simp [Tree.nodeCount]
                  insertCountExact := by simp [programInsertCount, Tree.nodeCount]
                  deleteCountExact := by simp [programDeleteCount]
                  }
                  terminal := .nil
                  terminalBase := .empty
                  chain := .refl .nil
                  aligned := .empty
                }⟩
            | @succ height key left right leftShape rightShape =>
                cases height with
                | zero =>
                    cases leftShape
                    cases rightShape
                    exact ⟨{
                      bounded := {
                      witness := {
                        program := [.insert key]
                        run := .cons (insert_singleton key) (.nil _)
                        updateCount := 1
                        programLength := rfl
                        recurrence :=
                          (ReachabilityPruneAligned.singleton key).updateRecurrence
                      }
                      upperBound := by simp [Tree.nodeCount]
                      peak := 1
                      peakCert := BoundaryPeak.single_insert
                        (insert_singleton key)
                      peakBound := by simp [Tree.nodeCount]
                      auxLivePeak := 0
                      auxLiveCert := .genuineInsert (insert_singleton key)
                      auxLiveRecurrence := .singleton key
                      auxLiveBound := by simp [Tree.nodeCount]
                      auxCreationCount := 0
                      auxRecurrence := .singleton key
                      updateAuxRelation := by simp [Tree.nodeCount]
                      insertCountExact := by simp [programInsertCount, Tree.nodeCount]
                      deleteCountExact := by simp [programDeleteCount]
                      }
                      terminal := .node .black key .nil .nil
                      terminalBase := .singleton key
                      chain := .refl _
                      aligned := .singleton key
                    }⟩
                | succ smallerHeight =>
                    have large : 1 <
                        (Tree.node .black key left right).nodeCount := by
                      cases leftShape with
                      | succ => simp [Tree.nodeCount]; omega
                    have wholeShape : IsE (smallerHeight + 2)
                        (.node .black key left right) :=
                      .succ leftShape rightShape
                    rcases IsE.large_root_inputs wholeShape large with
                      ⟨h, root, exactLeft, exactRight, leaf, pruned,
                        rootEq, path, exactRightShape⟩
                    rw [rootEq] at large
                    rw [rootEq] at count treeLegal ⊢
                    rcases BlackLeftPrune.allBlackRoot_prune_restore_peak_linear_live_eq_located
                      path exactRightShape treeLegal with
                      ⟨restorePeak⟩
                    let restore := restorePeak.1
                    have restorePeakExact := restorePeak.2.1.1
                    have restoreLiveExact := restorePeak.2.1.2.2
                    have smallerEq := restorePeak.2.2
                    have decreases := restore.count
                    rcases ih restore.smaller.nodeCount (by omega)
                      restore.smaller rfl restore.smallerRB with ⟨priorHistory⟩
                    let priorBounded := priorHistory.bounded
                    let prior := priorBounded.witness
                    have pruneShape : OneLeafPruneShape leaf
                        (.node .black root exactLeft exactRight)
                        restore.smaller := by
                      rw [smallerEq]
                      exact path.allBlackRoot_oneLeafShape
                    let step : PruneStep
                        (.node .black root exactLeft exactRight)
                        restore.smaller :=
                      PruneStep.ofShape treeLegal restore.smallerRB pruneShape
                    have markedLocal : RootedAt root
                        (.node .black root pruned
                          (exactRight.recolor .red)) restore.smaller := by
                      rw [smallerEq]
                      exact ⟨rfl, ⟨0, .here⟩⟩
                    let pruneChain := PruneChain.cons step priorHistory.chain
                    let alignment : ReachabilityPruneAligned
                        (.node .black root exactLeft exactRight)
                        (prior.program ++ restore.program)
                        (prior.updateCount +
                          (restoreUpdateCount (h + 1) +
                            2 * (2 ^ (h + 1) - 1))) pruneChain :=
                      .allBlackRoot path exactRightShape restore
                        prior.program step smallerEq rfl markedLocal
                        priorHistory.chain priorHistory.aligned
                    have smallerPositive :
                        0 < restore.smaller.nodeCount := by
                      omega
                    have tight := allBlackRoot_boundaryPeak_append_tight
                      priorBounded.peakCert restore.peakCert
                      restore.count
                      (priorBounded.peakBound smallerPositive)
                      restorePeakExact
                    have liveTight := allBlackRoot_auxLive_append_tight
                      priorBounded.auxLiveCert restore.auxLiveCert
                      restore.count
                      (priorBounded.auxLiveBound smallerPositive)
                      restoreLiveExact
                    have restoreLinear :=
                      path.allBlackRoot_restore_length_linear
                        exactRightShape restore
                    rw [restore.programLength] at restoreLinear
                    let witness : ReachabilityQuantitativeWitness
                        (.node .black root exactLeft exactRight) := {
                      program := prior.program ++ restore.program
                      run := GenuineRun.append prior.run restore.run
                      updateCount := prior.updateCount +
                        (restoreUpdateCount (h + 1) +
                          2 * (2 ^ (h + 1) - 1))
                      programLength := by
                        simp only [List.length_append, prior.programLength,
                          restore.programLength]
                      recurrence := alignment.updateRecurrence
                    }
                    exact ⟨{
                      bounded := {
                      witness := witness
                      upperBound := by
                        change prior.updateCount +
                            (restoreUpdateCount (h + 1) +
                              2 * (2 ^ (h + 1) - 1)) +
                            2 * (Tree.node .black root exactLeft exactRight).nodeCount ≤
                          (Tree.node .black root exactLeft exactRight).nodeCount *
                            (Tree.node .black root exactLeft exactRight).nodeCount + 2
                        rw [← decreases] at restoreLinear ⊢
                        exact restore_bound_step _ _ _ priorBounded.upperBound
                          restoreLinear
                      peak := max priorBounded.peak restore.peak
                      peakCert := tight.1
                      peakBound := by
                        intro _
                        have exactPeak := tight.2.2.2
                        omega
                      auxLivePeak := max priorBounded.auxLivePeak
                        restore.auxLivePeak
                      auxLiveCert := liveTight.1
                      auxLiveRecurrence := .allBlackRoot restore
                        priorBounded.auxLiveRecurrence
                      auxLiveBound := by
                        intro _
                        have exactLive := liveTight.2.2.2
                        omega
                      auxCreationCount := priorBounded.auxCreationCount +
                        restoreAuxCreationCount (h + 2)
                      auxRecurrence := .allBlackRoot restore
                        restore.complex_auxCreation_exact
                        priorBounded.auxRecurrence
                      updateAuxRelation := by
                        have priorRelation := priorBounded.updateAuxRelation
                        change prior.updateCount = restore.smaller.nodeCount +
                          2 * priorBounded.auxCreationCount at priorRelation
                        have restoreRelation := restore.updateAuxRelation
                        rw [restore.programLength] at restoreRelation
                        have restoreExact := restore.complex_auxCreation_exact
                        change prior.updateCount +
                            (restoreUpdateCount (h + 1) +
                              2 * (2 ^ (h + 1) - 1)) =
                          (Tree.node .black root exactLeft exactRight).nodeCount +
                            2 * (priorBounded.auxCreationCount +
                              restoreAuxCreationCount (h + 2))
                        omega
                      insertCountExact := by
                        change programInsertCount
                            (prior.program ++ restore.program) =
                          (Tree.node .black root exactLeft exactRight).nodeCount +
                            (priorBounded.auxCreationCount +
                              restoreAuxCreationCount (h + 2))
                        rw [programInsertCount_append,
                          priorBounded.insertCountExact,
                          restore.insertCountExact]
                        have exact := restore.complex_auxCreation_exact
                        omega
                      deleteCountExact := by
                        change programDeleteCount
                            (prior.program ++ restore.program) =
                          priorBounded.auxCreationCount +
                            restoreAuxCreationCount (h + 2)
                        rw [programDeleteCount_append,
                          priorBounded.deleteCountExact,
                          restore.deleteCountExact]
                        exact congrArg (priorBounded.auxCreationCount + ·)
                          restore.complex_auxCreation_exact
                      }
                      terminal := priorHistory.terminal
                      terminalBase := priorHistory.terminalBase
                      chain := pruneChain
                      aligned := alignment
                    }⟩
  exact inductionProof target.nodeCount target rfl legal

/-- The previous quantitative API is the projection of the same induction
    that now also returns the aligned reverse prune history. -/
theorem reachableAll_quantitative_bounded :
    ∀ target : Tree, RBTree target →
      Nonempty (ReachabilityBoundedWitness target) := by
  intro target legal
  rcases reachableAll_quantitative_history target legal with ⟨history⟩
  exact ⟨history.bounded⟩

/-- Counts complete insert operations in the selected reachability program. -/
def ReachabilityBoundedWitness.insertCount {target : Tree}
    (w : ReachabilityBoundedWitness target) : Nat :=
  programInsertCount w.witness.program

/-- Counts complete delete operations in the same program. -/
def ReachabilityBoundedWitness.deleteCount {target : Tree}
    (w : ReachabilityBoundedWitness target) : Nat :=
  programDeleteCount w.witness.program

theorem ReachabilityBoundedWitness.deleteCount_eq_auxCreationCount
    {target : Tree} (w : ReachabilityBoundedWitness target) :
    w.deleteCount = w.auxCreationCount :=
  w.deleteCountExact

theorem ReachabilityBoundedWitness.insertCount_eq_nodeCount_add_aux
    {target : Tree} (w : ReachabilityBoundedWitness target) :
    w.insertCount = target.nodeCount + w.auxCreationCount :=
  w.insertCountExact

theorem ReachabilityBoundedWitness.insertCount_eq_delete_add_nodeCount
    {target : Tree} (w : ReachabilityBoundedWitness target) :
    w.insertCount = w.deleteCount + target.nodeCount := by
  rw [w.insertCount_eq_nodeCount_add_aux,
    w.deleteCount_eq_auxCreationCount]
  omega

theorem ReachabilityBoundedWitness.updateCount_eq_insert_add_delete
    {target : Tree} (w : ReachabilityBoundedWitness target) :
    w.witness.updateCount = w.insertCount + w.deleteCount := by
  rw [← w.witness.programLength]
  exact program_length_eq_insert_add_delete w.witness.program

theorem ReachabilityBoundedWitness.updateCount_eq_nodeCount_add_twice_aux
    {target : Tree} (w : ReachabilityBoundedWitness target) :
    w.witness.updateCount = target.nodeCount + 2 * w.auxCreationCount :=
  w.updateAuxRelation

/-- An independent check of the existing update/auxiliary relation using
    the operation tags in the very same selected program. -/
theorem ReachabilityBoundedWitness.updateCount_eq_nodeCount_add_twice_aux_from_counts
    {target : Tree} (w : ReachabilityBoundedWitness target) :
    w.witness.updateCount = target.nodeCount + 2 * w.auxCreationCount := by
  rw [w.updateCount_eq_insert_add_delete,
    w.insertCount_eq_nodeCount_add_aux,
    w.deleteCount_eq_auxCreationCount]
  omega

/-- The same selected construction satisfies an explicit quadratic bound
    on auxiliary creation events.  The exact update relation removes the
    genuine insertions and pairs each temporary insert with its deletion. -/
theorem ReachabilityBoundedWitness.auxCreation_bound
    {target : Tree} (w : ReachabilityBoundedWitness target) :
    2 * w.auxCreationCount + 3 * target.nodeCount ≤
      target.nodeCount * target.nodeCount + 2 := by
  have updates := w.upperBound
  have relation := w.updateAuxRelation
  omega

theorem ReachabilityBoundedWitness.deleteCount_bound
    {target : Tree} (w : ReachabilityBoundedWitness target) :
    2 * w.deleteCount + 3 * target.nodeCount ≤
      target.nodeCount * target.nodeCount + 2 := by
  rw [w.deleteCount_eq_auxCreationCount]
  exact w.auxCreation_bound

theorem ReachabilityBoundedWitness.insertCount_bound
    {target : Tree} (w : ReachabilityBoundedWitness target) :
    2 * w.insertCount + target.nodeCount ≤
      target.nodeCount * target.nodeCount + 2 := by
  rw [w.insertCount_eq_nodeCount_add_aux]
  have bound := w.auxCreation_bound
  omega

theorem reachableAll_auxCreation_bound
    (target : Tree) (legal : RBTree target) :
    ∃ witness : ReachabilityBoundedWitness target,
      ReachabilityAuxCreationCount target witness.auxCreationCount ∧
      witness.witness.updateCount =
        target.nodeCount + 2 * witness.auxCreationCount ∧
      2 * witness.auxCreationCount + 3 * target.nodeCount ≤
        target.nodeCount * target.nodeCount + 2 := by
  rcases reachableAll_quantitative_bounded target legal with ⟨witness⟩
  exact ⟨witness, witness.auxRecurrence,
    witness.updateAuxRelation, witness.auxCreation_bound⟩

/-- The original exact quantitative API is a projection of the bounded
    strong-induction witness. -/
theorem reachableAll_quantitative :
    ∀ target : Tree, RBTree target →
      Nonempty (ReachabilityQuantitativeWitness target) := by
  intro target legal
  rcases reachableAll_quantitative_bounded target legal with ⟨bounded⟩
  exact ⟨bounded.witness⟩

/-- Uniform update-count bound for the selected exact reachability witness
    of a nonempty legal target. -/
theorem reachableAll_updateCount_bound
    (target : Tree) (legal : RBTree target)
    (_positive : 0 < target.nodeCount) :
    ∃ witness : ReachabilityQuantitativeWitness target,
      witness.updateCount + 2 * target.nodeCount ≤
        target.nodeCount * target.nodeCount + 2 := by
  rcases reachableAll_quantitative_bounded target legal with ⟨bounded⟩
  exact ⟨bounded.witness, bounded.upperBound⟩

/-- The selected reachability program carries both its exact update count
    and a boundary peak bounded by the target's node count. -/
theorem reachableAll_boundaryPeak_bound
    (target : Tree) (legal : RBTree target)
    (positive : 0 < target.nodeCount) :
    ∃ witness : ReachabilityBoundedWitness target,
      BoundaryPeak witness.witness.run witness.peak ∧
      2 * witness.peak + 1 ≤ 3 * target.nodeCount := by
  rcases reachableAll_quantitative_bounded target legal with ⟨witness⟩
  exact ⟨witness, witness.peakCert, witness.peakBound positive⟩

/-- Simultaneously live temporary nodes at complete update boundaries for
    the same selected reachability program. -/
theorem reachableAll_auxLivePeak_bound
    (target : Tree) (legal : RBTree target)
    (positive : 0 < target.nodeCount) :
    ∃ witness : ReachabilityBoundedWitness target,
      AuxiliaryLivePeak witness.witness.run witness.auxLivePeak ∧
      2 * witness.auxLivePeak + 1 ≤ target.nodeCount := by
  rcases reachableAll_quantitative_bounded target legal with ⟨witness⟩
  exact ⟨witness, witness.auxLiveCert,
    witness.auxLiveBound positive⟩

/-- The original reachability API is a projection of its quantitative
    companion. -/
theorem reachableAll : ∀ target : Tree, RBTree target → Reachable target := by
  intro target legal
  rcases reachableAll_quantitative target legal with ⟨witness⟩
  exact ⟨witness.program, witness.run⟩

end RedBlackRat.Construction
