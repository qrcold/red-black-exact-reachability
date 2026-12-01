import RedBlackRat.Construction.ActiveComponents

namespace RedBlackRat.Construction

open RedBlackRat
open RedBlackRat.CLRS

/-- The post-prune marked region born at a scale-`height` charge has exactly
    one fewer node than the charged perfect-block footprint. -/
theorem ScaleCharge.birth_nodeCount
    {height : Nat} {before after : Tree} {root : Rat}
    {localTree : Tree}
    (charge : ScaleCharge height before after root localTree) :
    localTree.nodeCount = 2 ^ (height + 2) - 2 := by
  cases charge with
  | redTop path rightShape _ _ _ _ _ _ _ _ _ =>
      exact path.smallerLocal_nodeCount_exact rightShape
  | allBlackRoot path rightShape _ _ _ _ _ _ _ _ =>
      exact path.smallerLocal_nodeCount_exact rightShape

/-- One E-child of a future scale-`height` all-black-root block cannot
    contain a still-large old scale-`height` marked region. -/
theorem ScaleCharge.allBlackRoot_overlap_size_gap
    {height : Nat} {origin birth : Tree} {root : Rat}
    {initial : Tree}
    (charge : ScaleCharge height origin birth root initial)
    {left right region : Tree} {newRoot : Rat}
    (descends : RegionDescends initial region)
    (ordered : BST (.node .black newRoot left right))
    (marked : RootedAt root region (.node .black newRoot left right))
    (leftShape : IsE (height + 1) left)
    (rightShape : IsE (height + 1) right)
    (shared : ∃ key, key ∈ region.keys ∧
      key ∈ (Tree.node .black newRoot left right).keys) :
    ∃ lost, region.nodeCount + lost = initial.nodeCount ∧
      2 ^ (height + 1) - 1 ≤ lost := by
  have initialSize := charge.birth_nodeCount
  have regionLe := descends.2
  have fullSize : (Tree.node .black newRoot left right).nodeCount =
      2 ^ (height + 2) - 1 := by
    have leftSize := leftShape.nodeCount
    have rightSize := rightShape.nodeCount
    simp only [Tree.nodeCount]
    have positive : 0 < 2 ^ (height + 1) := Nat.pow_pos (by decide)
    have powStep : 2 ^ (height + 2) =
        2 * 2 ^ (height + 1) := by rw [Nat.pow_succ]; omega
    omega
  have regionSmall : region.nodeCount < 2 ^ (height + 2) - 1 := by
    have positive : 0 < 2 ^ (height + 1) := Nat.pow_pos (by decide)
    have powStep : 2 ^ (height + 2) =
        2 * 2 ^ (height + 1) := by rw [Nat.pow_succ]; omega
    omega
  rcases marked with ⟨rootEq, regionDepth, regionOccurs⟩
  have wholeOccurs : TreeOccurs (.node .black newRoot left right) 0
      (.node .black newRoot left right) := .here
  rcases shared with ⟨key, inRegion, inWhole⟩
  rcases regionOccurs.comparable_of_shared_key wholeOccurs ordered
      inRegion inWhole with ⟨depth, inside⟩ | ⟨depth, ancestor⟩
  · have bound := inside.nodeCount_le
    omega
  · cases ancestor with
    | here => omega
    | left inside =>
        have childBound := inside.nodeCount_le
        have childSize := leftShape.nodeCount
        refine ⟨initial.nodeCount - region.nodeCount, by omega, ?_⟩
        apply sameScale_child_size_gap height region.nodeCount
          (initial.nodeCount - region.nodeCount)
        · omega
        · omega
    | right inside =>
        have childBound := inside.nodeCount_le
        have childSize := rightShape.nodeCount
        refine ⟨initial.nodeCount - region.nodeCount, by omega, ?_⟩
        apply sameScale_child_size_gap height region.nodeCount
          (initial.nodeCount - region.nodeCount)
        · omega
        · omega

/-- The existing local scale-gap theorem does not depend on the color of the
    original charged root. Both complex birth branches have the same left
    prune path and right E-child. -/
theorem ScaleCharge.redTop_overlap_size_gap
    {height : Nat} {origin birth : Tree} {root : Rat}
    {initial : Tree}
    (charge : ScaleCharge height origin birth root initial)
    {futureWhole region redLeft redRight : Tree}
    {redRoot : Rat} {blockDepth : Nat}
    (descends : RegionDescends initial region)
    (ordered : BST futureWhole)
    (marked : RootedAt root region futureWhole)
    (block : TreeOccurs futureWhole blockDepth
      (.node .red redRoot redLeft redRight))
    (leftShape : IsE (height + 1) redLeft)
    (rightShape : IsE (height + 1) redRight)
    (shared : ∃ key, key ∈ region.keys ∧
      key ∈ (Tree.node .red redRoot redLeft redRight).keys) :
    ∃ lost, region.nodeCount + lost = initial.nodeCount ∧
      2 ^ (height + 1) - 1 ≤ lost := by
  cases charge with
  | redTop path oldRightShape _ _ _ _ _ _ _ _ _ =>
      exact path.future_sameScale_overlap_size_gap oldRightShape
        descends ordered marked block leftShape rightShape shared
  | allBlackRoot path oldRightShape _ _ _ _ _ _ _ _ =>
      exact path.future_sameScale_overlap_size_gap oldRightShape
        descends ordered marked block leftShape rightShape shared

/-- A merge can happen only after a whole E-child's worth of nodes has
    disappeared from the old marked region, for either kind of new charge. -/
theorem ScaleChargeEvent.overlap_size_gap
    {height : Nat} {before after : Tree}
    (event : ScaleChargeEvent height before after)
    (component : ActiveComponent height before)
    (overlap : ComponentOverlapsBlock component event) :
    ∃ lost, component.region.nodeCount + lost =
        component.initialRegion.nodeCount ∧
      2 ^ (height + 1) - 1 ≤ lost := by
  rcases event with
    ⟨newRoot, newLocal, block, origin, step, stepEq, blockEq,
      newMarked, blockOccurs, deletedInBlock, localSubset⟩
  rcases overlap with ⟨key, inRegion, inBlock⟩
  change key ∈ block.keys at inBlock
  rw [blockEq] at inBlock blockOccurs
  cases origin with
  | redTop path rightShape located restore priorProgram step'
      sameSmaller sameDeleted marked tail aligned =>
      rcases blockOccurs with ⟨depth, occurs⟩
      exact component.charge.redTop_overlap_size_gap
        component.descends step.beforeRB.1.1
        component.rooted occurs path.originalShape rightShape
        ⟨key, inRegion, inBlock⟩
  | allBlackRoot path rightShape restore priorProgram step'
      sameSmaller sameDeleted marked tail aligned =>
      exact component.charge.allBlackRoot_overlap_size_gap
        component.descends step.beforeRB.1.1
        component.rooted path.originalShape rightShape
        ⟨key, inRegion, inBlock⟩

theorem ScaleCharge.birth_rooted
    {height : Nat} {before after : Tree} {root : Rat}
    {localTree : Tree}
    (charge : ScaleCharge height before after root localTree) :
    RootedAt root localTree after := by
  cases charge with
  | redTop _ _ _ _ _ _ _ _ marked _ _ => exact marked
  | allBlackRoot _ _ _ _ _ _ _ marked _ _ => exact marked

theorem ScaleCharge.birthRB
    {height : Nat} {before after : Tree} {root : Rat}
    {localTree : Tree}
    (charge : ScaleCharge height before after root localTree) :
    RBTree after := charge.step.afterRB

theorem PruneChain.endRB
    {before after : Tree} (chain : PruneChain before after)
    (initial : RBTree before) : RBTree after := by
  induction chain with
  | refl _ => exact initial
  | cons step tail ih => exact ih step.afterRB

/-- An active component's chronological segment already determines its
    exact number of internal real deletions. -/
theorem ActiveComponent.insideCount_exists
    {height : Nat} {current : Tree}
    (component : ActiveComponent height current) :
    ∃ insideCount,
      RegionInsideCount component.root component.sinceBirth
        component.initialRegion component.region insideCount ∧
      component.region.nodeCount + insideCount =
        component.initialRegion.nodeCount := by
  have birthMarked := component.charge.birth_rooted
  have survives := component.root_mem
  rcases component.sinceBirth.trackRootedAt birthMarked survives with
    ⟨finalRegion, insideCount, finalMarked, _, trace, exactSize⟩
  have currentRB := component.sinceBirth.endRB component.charge.birthRB
  have same := RootedAt.unique currentRB.1.1
    finalMarked component.rooted
  subst finalRegion
  exact ⟨insideCount, trace, exactSize⟩

/-- Exact count of real keys deleted from this component's marked region
    along its literal birth-to-current prune segment. -/
noncomputable def ActiveComponent.insideDeleteCount
    {height : Nat} {current : Tree}
    (component : ActiveComponent height current) : Nat :=
  Classical.choose component.insideCount_exists

theorem ActiveComponent.insideDeleteCount_spec
    {height : Nat} {current : Tree}
    (component : ActiveComponent height current) :
    RegionInsideCount component.root component.sinceBirth
      component.initialRegion component.region
      component.insideDeleteCount ∧
    component.region.nodeCount + component.insideDeleteCount =
      component.initialRegion.nodeCount :=
  Classical.choose_spec component.insideCount_exists

theorem ActiveComponent.advance_insideDeleteCount
    {height : Nat} {before after : Tree}
    (component : ActiveComponent height before)
    (step : PruneStep before after)
    (survives : component.root ≠ step.deleted) :
    (component.advance step survives).insideDeleteCount =
      component.insideDeleteCount +
        if step.deleted ∈ component.region.keys then 1 else 0 := by
  rcases step.shape.trackRootedAt_exact step.beforeRB.1.1
      component.rooted survives with
    ⟨nextRegion, nextRooted, _, _, sameOutside, removedInside⟩
  have sameRegion := RootedAt.unique step.afterRB.1.1
    (component.advance step survives).rooted nextRooted
  have oldExact := component.insideDeleteCount_spec.2
  have newExact := (component.advance step survives).insideDeleteCount_spec.2
  have sameInitial :
      (component.advance step survives).initialRegion =
        component.initialRegion := rfl
  rw [sameInitial] at newExact
  have oldKeys := Tree.keys_length_eq_nodeCount component.region
  have nextKeys := Tree.keys_length_eq_nodeCount nextRegion
  by_cases inside : step.deleted ∈ component.region.keys
  · have removed := (removedInside inside).length_eq
    simp only [List.length_cons] at removed
    rw [oldKeys, nextKeys] at removed
    rw [sameRegion] at newExact
    simp only [ite_eq_left inside]
    omega
  · have equal := congrArg List.length (sameOutside inside)
    rw [oldKeys, nextKeys] at equal
    rw [sameRegion] at newExact
    simp only [ite_eq_right inside]
    omega

/-- Numeric sums here are literal counts of already occurred inside-delete
    events stored in active component histories. -/
noncomputable def componentInsideSum {height : Nat} {tree : Tree} :
    List (ActiveComponent height tree) → Nat
  | [] => 0
  | component :: rest =>
      component.insideDeleteCount + componentInsideSum rest

noncomputable def ordinaryRetiredInsideSum
    {height : Nat} {before after : Tree}
    (step : PruneStep before after) :
    List (ActiveComponent height before) → Nat
  | [] => 0
  | component :: rest =>
      (if component.root = step.deleted then
        component.insideDeleteCount else 0) +
        ordinaryRetiredInsideSum step rest

noncomputable def chargeRetiredInsideSum
    {height : Nat} {before after : Tree}
    (event : ScaleChargeEvent height before after) :
    List (ActiveComponent height before) → Nat
  | [] => 0
  | component :: rest => by
      classical
      exact (if ComponentOverlapsBlock component event then
        component.insideDeleteCount else 0) +
        chargeRetiredInsideSum event rest

noncomputable def ordinaryRetiredCount
    {height : Nat} {before after : Tree}
    (step : PruneStep before after) :
    List (ActiveComponent height before) → Nat
  | [] => 0
  | component :: rest =>
      (if component.root = step.deleted then 1 else 0) +
        ordinaryRetiredCount step rest

noncomputable def chargeRetiredCount
    {height : Nat} {before after : Tree}
    (event : ScaleChargeEvent height before after) :
    List (ActiveComponent height before) → Nat
  | [] => 0
  | component :: rest => by
      classical
      exact (if ComponentOverlapsBlock component event then 1 else 0) +
        chargeRetiredCount event rest

theorem advanceEntries_insideSum_of_outside
    {height : Nat} {before after : Tree}
    (step : PruneStep before after)
    (components : List (ActiveComponent height before))
    (outside : ∀ component ∈ components,
      step.deleted ∉ component.region.keys) :
    componentInsideSum (advanceEntries step components) =
      componentInsideSum components := by
  induction components with
  | nil => rfl
  | cons head tail ih =>
      have headOutside := outside head (by simp)
      have survives : head.root ≠ step.deleted := by
        intro equal
        have rootMem := Tree.rootKey_mem head.rooted.1
        rw [equal] at rootMem
        exact headOutside rootMem
      have tailOutside : ∀ component ∈ tail,
          step.deleted ∉ component.region.keys := by
        intro component member
        exact outside component (by simp [member])
      have unchanged := head.advance_insideDeleteCount step survives
      have tailEq := ih tailOutside
      simp only [advanceEntries, dite_eq_left survives,
        componentInsideSum]
      simp only [ite_eq_right headOutside] at unchanged
      omega

theorem ordinaryRetiredInsideSum_of_outside
    {height : Nat} {before after : Tree}
    (step : PruneStep before after)
    (components : List (ActiveComponent height before))
    (outside : ∀ component ∈ components,
      step.deleted ∉ component.region.keys) :
    ordinaryRetiredInsideSum step components = 0 := by
  induction components with
  | nil => rfl
  | cons head tail ih =>
      have headOutside := outside head (by simp)
      have survives : head.root ≠ step.deleted := by
        intro equal
        have rootMem := Tree.rootKey_mem head.rooted.1
        rw [equal] at rootMem
        exact headOutside rootMem
      have tailOutside : ∀ component ∈ tail,
          step.deleted ∉ component.region.keys := by
        intro component member
        exact outside component (by simp [member])
      simp only [ordinaryRetiredInsideSum, ite_eq_right survives,
        Nat.zero_add]
      exact ih tailOutside

theorem retainedEntries_insideSum_of_outside
    {height : Nat} {before after : Tree}
    (event : ScaleChargeEvent height before after)
    (components : List (ActiveComponent height before))
    (outside : ∀ component ∈ components,
      event.step.deleted ∉ component.region.keys) :
    componentInsideSum (retainedEntries event components) +
      chargeRetiredInsideSum event components =
        componentInsideSum components := by
  induction components with
  | nil => rfl
  | cons head tail ih =>
      have headOutside := outside head (by simp)
      have tailOutside : ∀ component ∈ tail,
          event.step.deleted ∉ component.region.keys := by
        intro component member
        exact outside component (by simp [member])
      have tailEq := ih tailOutside
      by_cases disjoint : KeysDisjoint head.region.keys
          event.block.keys
      · have noOverlap :=
          (component_disjoint_block_iff_not_overlaps head event).mp
            disjoint
        have survives :=
          event.nonoverlap_root_survives head disjoint
        have unchanged := head.advance_insideDeleteCount
          event.step survives
        simp only [ite_eq_right headOutside] at unchanged
        simp only [retainedEntries, dite_eq_left disjoint,
          componentInsideSum, chargeRetiredInsideSum,
          ite_eq_right noOverlap, Nat.zero_add]
        omega
      · have overlap : ComponentOverlapsBlock head event := by
          by_cases yesOverlap : ComponentOverlapsBlock head event
          · exact yesOverlap
          · exact False.elim (disjoint
              ((component_disjoint_block_iff_not_overlaps head event).mpr
                yesOverlap))
        simp only [retainedEntries, dite_eq_right disjoint,
          chargeRetiredInsideSum, ite_eq_left overlap,
          componentInsideSum]
        omega

/-- At an ordinary prune, retired and still-active histories together gain
    at most the one real deletion performed by this step. -/
theorem advanceEntries_insideSum_bound
    {height : Nat} {before after : Tree}
    (step : PruneStep before after)
    (components : List (ActiveComponent height before))
    (pairwise : components.Pairwise ComponentDisjoint) :
    componentInsideSum (advanceEntries step components) +
      ordinaryRetiredInsideSum step components ≤
        componentInsideSum components + 1 := by
  induction components with
  | nil => simp [advanceEntries, componentInsideSum,
      ordinaryRetiredInsideSum]
  | cons head tail ih =>
      have parts := List.pairwise_cons.mp pairwise
      by_cases rootDeath : head.root = step.deleted
      · have headInside : step.deleted ∈ head.region.keys := by
          rw [← rootDeath]
          exact Tree.rootKey_mem head.rooted.1
        have notSurvives : ¬ head.root ≠ step.deleted := by
          intro survives
          exact survives rootDeath
        have tailOutside : ∀ component ∈ tail,
            step.deleted ∉ component.region.keys := by
          intro component member belongs
          exact (parts.1 component member) step.deleted
            headInside belongs
        have tailEq := advanceEntries_insideSum_of_outside
          step tail tailOutside
        have tailRetired := ordinaryRetiredInsideSum_of_outside
          step tail tailOutside
        simp only [advanceEntries, dite_eq_right notSurvives,
          ordinaryRetiredInsideSum, ite_eq_left rootDeath,
          componentInsideSum]
        omega
      · have headAdvance := head.advance_insideDeleteCount step
          rootDeath
        by_cases headInside : step.deleted ∈ head.region.keys
        · have tailOutside : ∀ component ∈ tail,
              step.deleted ∉ component.region.keys := by
            intro component member belongs
            exact (parts.1 component member) step.deleted
              headInside belongs
          have tailEq := advanceEntries_insideSum_of_outside
            step tail tailOutside
          have tailRetired := ordinaryRetiredInsideSum_of_outside
            step tail tailOutside
          simp only [advanceEntries, dite_eq_left rootDeath,
            ordinaryRetiredInsideSum, ite_eq_right rootDeath,
            componentInsideSum]
          simp only [ite_eq_left headInside] at headAdvance
          omega
        · have tailBound := ih parts.2
          simp only [advanceEntries, dite_eq_left rootDeath,
            ordinaryRetiredInsideSum, ite_eq_right rootDeath,
            componentInsideSum]
          simp only [ite_eq_right headInside] at headAdvance
          omega

/-- Multi-merge does not multiply the payment assigned to the current
    deletion: all overlapping old histories merely move to the retired side
    of the ledger, while at most one retained history increments. -/
theorem retainedEntries_insideSum_bound
    {height : Nat} {before after : Tree}
    (event : ScaleChargeEvent height before after)
    (components : List (ActiveComponent height before))
    (pairwise : components.Pairwise ComponentDisjoint) :
    componentInsideSum (retainedEntries event components) +
      chargeRetiredInsideSum event components ≤
        componentInsideSum components + 1 := by
  induction components with
  | nil => simp [retainedEntries, componentInsideSum,
      chargeRetiredInsideSum]
  | cons head tail ih =>
      have parts := List.pairwise_cons.mp pairwise
      by_cases disjoint : KeysDisjoint head.region.keys event.block.keys
      · have noOverlap :=
          (component_disjoint_block_iff_not_overlaps head event).mp
            disjoint
        have survives := event.nonoverlap_root_survives head disjoint
        have headAdvance := head.advance_insideDeleteCount
          event.step survives
        by_cases headInside : event.step.deleted ∈ head.region.keys
        · have tailOutside : ∀ component ∈ tail,
              event.step.deleted ∉ component.region.keys := by
            intro component member belongs
            exact (parts.1 component member) event.step.deleted
              headInside belongs
          have tailEq := retainedEntries_insideSum_of_outside
            event tail tailOutside
          simp only [retainedEntries, dite_eq_left disjoint,
            componentInsideSum, chargeRetiredInsideSum,
            ite_eq_right noOverlap]
          simp only [ite_eq_left headInside] at headAdvance
          omega
        · have tailBound := ih parts.2
          simp only [retainedEntries, dite_eq_left disjoint,
            componentInsideSum, chargeRetiredInsideSum,
            ite_eq_right noOverlap]
          simp only [ite_eq_right headInside] at headAdvance
          omega
      · have overlap : ComponentOverlapsBlock head event := by
          by_cases yesOverlap : ComponentOverlapsBlock head event
          · exact yesOverlap
          · exact False.elim (disjoint
              ((component_disjoint_block_iff_not_overlaps head event).mpr
                yesOverlap))
        have tailBound := ih parts.2
        simp only [retainedEntries, dite_eq_right disjoint,
          chargeRetiredInsideSum, ite_eq_left overlap,
          componentInsideSum]
        omega

/-- A marked root can die only after its region has become a singleton.
    The already established birth-size and one-leaf facts then give the
    exact pre-death inside count. -/
theorem ActiveComponent.rootDeath_inside_payment
    {height : Nat} {before after : Tree}
    (component : ActiveComponent height before)
    (step : PruneStep before after)
    (rootDeath : component.root = step.deleted) :
    ∃ insideCount,
      RegionInsideCount component.root component.sinceBirth
        component.initialRegion component.region insideCount ∧
      insideCount = 2 ^ (height + 2) - 3 ∧
      2 ^ (height + 1) - 1 ≤ insideCount := by
  rcases component.insideCount_exists with ⟨insideCount, trace, exact⟩
  have markedDeleted : RootedAt step.deleted component.region before := by
    simpa only [rootDeath] using component.rooted
  rcases step.shape.deleted_root_is_leaf step.beforeRB.1.1
      markedDeleted with ⟨color, leafEq⟩
  have one : component.region.nodeCount = 1 := by
    rw [leafEq]
    rfl
  have birthSize := component.charge.birth_nodeCount
  have positive : 0 < 2 ^ (height + 1) := Nat.pow_pos (by decide)
  have doubled : 2 ^ (height + 2) =
      2 * 2 ^ (height + 1) := by rw [Nat.pow_succ]; omega
  have payment := sameScale_child_size_gap height 1 insideCount
    (by omega) (by omega)
  refine ⟨insideCount, trace, ?_, payment⟩
  omega

/-- An overlapping future complex charge retires the old component only
    after at least one same-scale E-child's worth of its internal keys has
    been deleted in its birth-to-retirement interval. -/
theorem ActiveComponent.merge_inside_payment
    {height : Nat} {before after : Tree}
    (component : ActiveComponent height before)
    (event : ScaleChargeEvent height before after)
    (overlap : ComponentOverlapsBlock component event) :
    ∃ insideCount,
      RegionInsideCount component.root component.sinceBirth
        component.initialRegion component.region insideCount ∧
      2 ^ (height + 1) - 1 ≤ insideCount := by
  rcases component.insideCount_exists with ⟨insideCount, trace, exact⟩
  rcases event.overlap_size_gap component overlap with
    ⟨lost, gap, bound⟩
  have same : insideCount = lost := by omega
  exact ⟨insideCount, trace, by simpa only [same] using bound⟩

/-- The chosen reverse-prune histories end at nil or a singleton, so a
    component still alive there has already lost all but at most one node. -/
theorem ActiveComponent.terminal_inside_payment
    {height : Nat} {terminal : Tree}
    (component : ActiveComponent height terminal)
    (small : terminal.nodeCount ≤ 1) :
    ∃ insideCount,
      RegionInsideCount component.root component.sinceBirth
        component.initialRegion component.region insideCount ∧
      2 ^ (height + 1) - 1 ≤ insideCount := by
  rcases component.insideCount_exists with ⟨insideCount, trace, exact⟩
  rcases component.rooted with ⟨_, depth, occurs⟩
  have regionSmall : component.region.nodeCount ≤ 1 := by
    have withinWhole := occurs.nodeCount_le
    omega
  have birthSize := component.charge.birth_nodeCount
  have positive : 0 < 2 ^ (height + 1) := Nat.pow_pos (by decide)
  have doubled : 2 ^ (height + 2) =
      2 * 2 ^ (height + 1) := by rw [Nat.pow_succ]; omega
  have payment := sameScale_child_size_gap height
    component.region.nodeCount insideCount (by omega) (by omega)
  exact ⟨insideCount, trace, payment⟩

theorem ActiveComponent.rootDeath_payment_count
    {height : Nat} {before after : Tree}
    (component : ActiveComponent height before)
    (step : PruneStep before after)
    (rootDeath : component.root = step.deleted) :
    2 ^ (height + 1) - 1 ≤ component.insideDeleteCount := by
  rcases component.rootDeath_inside_payment step rootDeath with
    ⟨count, trace, _, bound⟩
  have exact := component.insideDeleteCount_spec.2
  have same := trace.nodeCount_exact
  omega

theorem ActiveComponent.merge_payment_count
    {height : Nat} {before after : Tree}
    (component : ActiveComponent height before)
    (event : ScaleChargeEvent height before after)
    (overlap : ComponentOverlapsBlock component event) :
    2 ^ (height + 1) - 1 ≤ component.insideDeleteCount := by
  rcases component.merge_inside_payment event overlap with
    ⟨count, trace, bound⟩
  have exact := component.insideDeleteCount_spec.2
  have same := trace.nodeCount_exact
  omega

theorem ActiveComponent.terminal_payment_count
    {height : Nat} {terminal : Tree}
    (component : ActiveComponent height terminal)
    (small : terminal.nodeCount ≤ 1) :
    2 ^ (height + 1) - 1 ≤ component.insideDeleteCount := by
  rcases component.terminal_inside_payment small with
    ⟨count, trace, bound⟩
  have exact := component.insideDeleteCount_spec.2
  have same := trace.nodeCount_exact
  omega

theorem ordinaryRetiredInsideSum_payment
    {height : Nat} {before after : Tree}
    (step : PruneStep before after)
    (components : List (ActiveComponent height before)) :
    ordinaryRetiredCount step components *
        (2 ^ (height + 1) - 1) ≤
      ordinaryRetiredInsideSum step components := by
  induction components with
  | nil => simp [ordinaryRetiredCount, ordinaryRetiredInsideSum]
  | cons head tail ih =>
      by_cases rootDeath : head.root = step.deleted
      · have headBound := head.rootDeath_payment_count step rootDeath
        simp only [ordinaryRetiredCount, ordinaryRetiredInsideSum,
          ite_eq_left rootDeath]
        simp only [Nat.add_mul, Nat.one_mul]
        omega
      · simp only [ordinaryRetiredCount, ordinaryRetiredInsideSum,
          ite_eq_right rootDeath, Nat.zero_add]
        exact ih

theorem chargeRetiredInsideSum_payment
    {height : Nat} {before after : Tree}
    (event : ScaleChargeEvent height before after)
    (components : List (ActiveComponent height before)) :
    chargeRetiredCount event components *
        (2 ^ (height + 1) - 1) ≤
      chargeRetiredInsideSum event components := by
  induction components with
  | nil => simp [chargeRetiredCount, chargeRetiredInsideSum]
  | cons head tail ih =>
      by_cases overlap : ComponentOverlapsBlock head event
      · have headBound := head.merge_payment_count event overlap
        simp only [chargeRetiredCount, chargeRetiredInsideSum,
          ite_eq_left overlap]
        simp only [Nat.add_mul, Nat.one_mul]
        omega
      · simp only [chargeRetiredCount, chargeRetiredInsideSum,
          ite_eq_right overlap, Nat.zero_add]
        exact ih

theorem componentInsideSum_terminal_payment
    {height : Nat} {terminal : Tree}
    (components : List (ActiveComponent height terminal))
    (small : terminal.nodeCount ≤ 1) :
    components.length * (2 ^ (height + 1) - 1) ≤
      componentInsideSum components := by
  induction components with
  | nil => simp [componentInsideSum]
  | cons head tail ih =>
      have headBound := head.terminal_payment_count small
      simp only [List.length_cons, componentInsideSum]
      simp only [Nat.add_mul, Nat.one_mul]
      omega

theorem advanceEntries_length_account
    {height : Nat} {before after : Tree}
    (step : PruneStep before after)
    (components : List (ActiveComponent height before)) :
    (advanceEntries step components).length +
      ordinaryRetiredCount step components = components.length := by
  induction components with
  | nil => rfl
  | cons head tail ih =>
      by_cases survives : head.root ≠ step.deleted
      · simp only [advanceEntries, dite_eq_left survives,
          List.length_cons, ordinaryRetiredCount,
          ite_eq_right survives, Nat.zero_add]
        omega
      · have equal : head.root = step.deleted := by
          by_cases equal : head.root = step.deleted
          · exact equal
          · exact False.elim (survives equal)
        simp only [advanceEntries, dite_eq_right survives,
          List.length_cons, ordinaryRetiredCount,
          ite_eq_left equal]
        omega

theorem retainedEntries_length_account
    {height : Nat} {before after : Tree}
    (event : ScaleChargeEvent height before after)
    (components : List (ActiveComponent height before)) :
    (retainedEntries event components).length +
      chargeRetiredCount event components = components.length := by
  induction components with
  | nil => rfl
  | cons head tail ih =>
      by_cases disjoint : KeysDisjoint head.region.keys
          event.block.keys
      · have noOverlap :=
          (component_disjoint_block_iff_not_overlaps head event).mp
            disjoint
        simp only [retainedEntries, dite_eq_left disjoint,
          List.length_cons, chargeRetiredCount,
          ite_eq_right noOverlap, Nat.zero_add]
        omega
      · have overlap : ComponentOverlapsBlock head event := by
          by_cases yesOverlap : ComponentOverlapsBlock head event
          · exact yesOverlap
          · exact False.elim (disjoint
              ((component_disjoint_block_iff_not_overlaps head event).mpr
                yesOverlap))
        simp only [retainedEntries, dite_eq_right disjoint,
          List.length_cons, chargeRetiredCount,
          ite_eq_left overlap]
        omega

/-- A step-by-step certificate over the selected chronological prune chain.
    The pre/post active families and each step's charge classification are
    retained by the constructors. -/
inductive FixedScaleTrace (height : Nat) :
    {before after : Tree} → PruneChain before after →
    ActiveComponents height before → ActiveComponents height after → Type where
  | done (active : ActiveComponents height tree) :
      FixedScaleTrace height (.refl tree) active active
  | ordinary {before middle after : Tree}
      {tail : PruneChain middle after}
      {final : ActiveComponents height after}
      (step : PruneStep before middle)
      (active : ActiveComponents height before)
      (later : FixedScaleTrace height tail (active.advance step) final) :
      FixedScaleTrace height (.cons step tail) active final
  | charge {before middle after : Tree}
      {tail : PruneChain middle after}
      {final : ActiveComponents height after}
      (event : ScaleChargeEvent height before middle)
      (active : ActiveComponents height before)
      (later : FixedScaleTrace height tail (active.replace event) final) :
      FixedScaleTrace height (.cons event.step tail) active final

theorem ScaleChargeEvent.newComponent_insideDeleteCount_zero
    {height : Nat} {before after : Tree}
    (event : ScaleChargeEvent height before after) :
    event.newComponent.insideDeleteCount = 0 := by
  have exact := event.newComponent.insideDeleteCount_spec.2
  change event.localTree.nodeCount +
      event.newComponent.insideDeleteCount =
        event.localTree.nodeCount at exact
  omega

/-- Number of literal scale-`height` complex heads in this aligned trace. -/
noncomputable def FixedScaleTrace.chargeCount
    {height : Nat} {before after : Tree}
    {chain : PruneChain before after}
    {active : ActiveComponents height before}
    {final : ActiveComponents height after}
    (trace : FixedScaleTrace height chain active final) : Nat :=
  match trace with
  | .done _ => 0
  | .ordinary _ _ later => later.chargeCount
  | .charge _ _ later => later.chargeCount + 1

/-- Number of component retirement events, including all sides of a
    multi-merge. -/
noncomputable def FixedScaleTrace.retiredCount
    {height : Nat} {before after : Tree}
    {chain : PruneChain before after}
    {active : ActiveComponents height before}
    {final : ActiveComponents height after}
    (trace : FixedScaleTrace height chain active final) : Nat :=
  match trace with
  | .done _ => 0
  | .ordinary step active later =>
      ordinaryRetiredCount step active.entries + later.retiredCount
  | .charge event active later =>
      chargeRetiredCount event active.entries + later.retiredCount

/-- Count of internal deletion events belonging to components that have
    already retired by the end of this trace. -/
noncomputable def FixedScaleTrace.retiredInsideCount
    {height : Nat} {before after : Tree}
    {chain : PruneChain before after}
    {active : ActiveComponents height before}
    {final : ActiveComponents height after}
    (trace : FixedScaleTrace height chain active final) : Nat :=
  match trace with
  | .done _ => 0
  | .ordinary step active later =>
      ordinaryRetiredInsideSum step active.entries +
        later.retiredInsideCount
  | .charge event active later =>
      chargeRetiredInsideSum event active.entries +
        later.retiredInsideCount

/-- The active population changes only by one birth at a charge, or by the
    explicitly recorded retirements. -/
theorem FixedScaleTrace.component_count_account
    {height : Nat} {before after : Tree}
    {chain : PruneChain before after}
    {active : ActiveComponents height before}
    {final : ActiveComponents height after}
    (trace : FixedScaleTrace height chain active final) :
    final.entries.length + trace.retiredCount =
      active.entries.length + trace.chargeCount := by
  induction trace with
  | done active =>
      simp [FixedScaleTrace.retiredCount,
        FixedScaleTrace.chargeCount]
  | @ordinary beforeStep middleStep afterStep tailChain resultActive
      step active later ih =>
      have partition := advanceEntries_length_account step active.entries
      simp only [ActiveComponents.advance] at ih
      change resultActive.entries.length +
        (ordinaryRetiredCount step active.entries + later.retiredCount) =
          active.entries.length + later.chargeCount
      calc
        _ = (resultActive.entries.length + later.retiredCount) +
            ordinaryRetiredCount step active.entries := by omega
        _ = ((advanceEntries step active.entries).length +
            later.chargeCount) +
            ordinaryRetiredCount step active.entries :=
          congrArg (fun x => x +
            ordinaryRetiredCount step active.entries) ih
        _ = active.entries.length + later.chargeCount := by
          omega
  | @charge beforeStep middleStep afterStep tailChain resultActive
      event active later ih =>
      have partition := retainedEntries_length_account event active.entries
      have newLength : (active.replace event).entries.length =
          1 + (retainedEntries event active.entries).length := by
        simp [ActiveComponents.replace, Nat.add_comm]
      rw [newLength] at ih
      change resultActive.entries.length +
        (chargeRetiredCount event active.entries + later.retiredCount) =
          active.entries.length + (later.chargeCount + 1)
      omega

/-- Every retired component has independently accumulated its threshold in
    actual inside-deletion events before it retires. -/
theorem FixedScaleTrace.retired_payment
    {height : Nat} {before after : Tree}
    {chain : PruneChain before after}
    {active : ActiveComponents height before}
    {final : ActiveComponents height after}
    (trace : FixedScaleTrace height chain active final) :
    trace.retiredCount * (2 ^ (height + 1) - 1) ≤
      trace.retiredInsideCount := by
  induction trace with
  | done active => simp [FixedScaleTrace.retiredCount,
      FixedScaleTrace.retiredInsideCount]
  | @ordinary beforeStep middleStep afterStep tailChain resultActive
      step active later ih =>
      have stepBound := ordinaryRetiredInsideSum_payment
        step active.entries
      simp only [FixedScaleTrace.retiredCount,
        FixedScaleTrace.retiredInsideCount, Nat.add_mul]
      omega
  | charge event active later ih =>
      have stepBound := chargeRetiredInsideSum_payment
        event active.entries
      simp only [FixedScaleTrace.retiredCount,
        FixedScaleTrace.retiredInsideCount, Nat.add_mul]
      omega

/-- Direct event accounting, not an abstract potential: a real prune step
    can add at most one to the sum of literal inside-delete histories across
    all still-active and newly retired components. -/
theorem FixedScaleTrace.inside_events_bound
    {height : Nat} {before after : Tree}
    {chain : PruneChain before after}
    {active : ActiveComponents height before}
    {final : ActiveComponents height after}
    (trace : FixedScaleTrace height chain active final) :
    trace.retiredInsideCount + componentInsideSum final.entries ≤
      componentInsideSum active.entries + chain.deletedKeys.length := by
  induction trace with
  | done active =>
      simp [FixedScaleTrace.retiredInsideCount,
        PruneChain.deletedKeys]
  | @ordinary beforeStep middleStep afterStep tailChain resultActive
      step active later ih =>
      have stepBound := advanceEntries_insideSum_bound
        step active.entries active.pairwise
      simp only [ActiveComponents.advance] at ih
      change ordinaryRetiredInsideSum step active.entries +
        later.retiredInsideCount + componentInsideSum resultActive.entries ≤
          componentInsideSum active.entries +
            (tailChain.deletedKeys.length + 1)
      calc
        _ = ordinaryRetiredInsideSum step active.entries +
            (later.retiredInsideCount +
              componentInsideSum resultActive.entries) := by omega
        _ ≤ ordinaryRetiredInsideSum step active.entries +
            (componentInsideSum (advanceEntries step active.entries) +
              tailChain.deletedKeys.length) :=
          Nat.add_le_add_left ih _
        _ ≤ (componentInsideSum active.entries + 1) +
            tailChain.deletedKeys.length := by
          have lifted := Nat.add_le_add_right stepBound
            tailChain.deletedKeys.length
          omega
        _ = componentInsideSum active.entries +
            (tailChain.deletedKeys.length + 1) := by omega
  | @charge beforeStep middleStep afterStep tailChain resultActive
      event active later ih =>
      have stepBound := retainedEntries_insideSum_bound
        event active.entries active.pairwise
      have birthZero := event.newComponent_insideDeleteCount_zero
      have nextSum : componentInsideSum
          (active.replace event).entries =
          componentInsideSum (retainedEntries event active.entries) := by
        simp only [ActiveComponents.replace, componentInsideSum,
          birthZero, Nat.zero_add]
      change chargeRetiredInsideSum event active.entries +
        later.retiredInsideCount + componentInsideSum resultActive.entries ≤
          componentInsideSum active.entries +
            (tailChain.deletedKeys.length + 1)
      omega

theorem PruneTerminal.nodeCount_le_one
    {tree : Tree} (terminal : PruneTerminal tree) :
    tree.nodeCount ≤ 1 := by
  cases terminal with
  | empty => decide
  | singleton key =>
      change 1 ≤ 1
      omega

/-- From an initially empty active family, every scale-specific birth pays
    in distinct real prune-deletion events. -/
theorem FixedScaleTrace.chargeCount_mul_le_deletions
    {height : Nat} {before after : Tree}
    {chain : PruneChain before after}
    {final : ActiveComponents height after}
    (trace : FixedScaleTrace height chain
      (ActiveComponents.empty height before) final)
    (terminalSmall : after.nodeCount ≤ 1) :
    trace.chargeCount * (2 ^ (height + 1) - 1) ≤
      chain.deletedKeys.length := by
  have population := trace.component_count_account
  have retired := trace.retired_payment
  have surviving := componentInsideSum_terminal_payment
    final.entries terminalSmall
  have eventBound := trace.inside_events_bound
  have initialEmpty :
      (ActiveComponents.empty height before).entries = [] := rfl
  simp only [initialEmpty, List.length_nil, Nat.zero_add] at population
  simp only [initialEmpty, componentInsideSum, Nat.zero_add] at eventBound
  calc
    trace.chargeCount * (2 ^ (height + 1) - 1) =
        (final.entries.length + trace.retiredCount) *
          (2 ^ (height + 1) - 1) := by rw [population]
    _ = final.entries.length * (2 ^ (height + 1) - 1) +
          trace.retiredCount * (2 ^ (height + 1) - 1) :=
      Nat.add_mul _ _ _
    _ ≤ componentInsideSum final.entries +
          trace.retiredInsideCount :=
      Nat.add_le_add surviving retired
    _ ≤ chain.deletedKeys.length := by omega

/-- The geometric restore cost at one scale is below four times its
    deletion-payment threshold. This uses only the established exact
    Restore count, without reopening the construction. -/
theorem restoreUpdateCount_le_four_scalePayment (height : Nat) :
    restoreUpdateCount (height + 2) ≤
      4 * (2 ^ (height + 1) - 1) := by
  have closed := restoreUpdateCount_add_closed (height + 2)
    (by omega)
  have positive : 0 < 2 ^ (height + 1) := Nat.pow_pos (by decide)
  have deducted : (2 ^ (height + 1) - 1) + 1 =
      2 ^ (height + 1) := by omega
  have powerDouble : 2 ^ (height + 2) =
      2 * 2 ^ (height + 1) := by rw [Nat.pow_succ]; omega
  have powerQuadruple : 2 ^ (height + 3) =
      4 * 2 ^ (height + 1) := by
    have next : 2 ^ (height + 3) =
        2 * 2 ^ (height + 2) := by rw [Nat.pow_succ]; omega
    omega
  omega

/-- A real deletion key lies in at most one currently active region. This
    applies before ordinary prunes and before same-scale merge charges. -/
theorem ActiveComponents.inside_at_most_one
    {height : Nat} {tree : Tree}
    (active : ActiveComponents height tree) (deleted : Rat) :
    (active.entries.filter (fun component =>
      deleted ∈ component.region.keys)).length ≤ 1 := by
  classical
  have general : ∀ components : List (ActiveComponent height tree),
      components.Pairwise ComponentDisjoint →
      (components.filter (fun component =>
        deleted ∈ component.region.keys)).length ≤ 1 := by
    intro components
    induction components with
    | nil => simp
    | cons head tail ih =>
        intro pairwise
        have parts := List.pairwise_cons.mp pairwise
        by_cases inside : deleted ∈ head.region.keys
        · have outsideTail : ∀ current ∈ tail,
              deleted ∉ current.region.keys := by
            intro current member belongs
            exact (parts.1 current member) deleted inside belongs
          have filteredEmpty :
              tail.filter (fun current =>
                deleted ∈ current.region.keys) = [] := by
            have noneFilter : ∀ rest : List (ActiveComponent height tree),
                (∀ current ∈ rest,
                  deleted ∉ current.region.keys) →
                rest.filter (fun current =>
                  deleted ∈ current.region.keys) = [] := by
              intro rest
              induction rest with
              | nil => simp
              | cons first more ih =>
                  intro allOutside
                  have firstOutside := allOutside first (by simp)
                  have restOutside : ∀ current ∈ more,
                      deleted ∉ current.region.keys := by
                    intro current member
                    exact allOutside current (by simp [member])
                  simp [List.filter, firstOutside,
                    ih restOutside]
            exact noneFilter tail outsideTail
          simp [List.filter, inside, filteredEmpty]
        · simpa [List.filter, inside] using ih parts.2
  exact general active.entries active.pairwise

theorem advance_mem_advanceEntries
    {height : Nat} {before after : Tree}
    (step : PruneStep before after)
    (components : List (ActiveComponent height before))
    (component : ActiveComponent height before)
    (member : component ∈ components)
    (survives : component.root ≠ step.deleted) :
    component.advance step survives ∈
      advanceEntries step components := by
  induction components with
  | nil => simp at member
  | cons head tail ih =>
      rcases List.mem_cons.mp member with equal | inTail
      · subst component
        simp only [advanceEntries, dite_eq_left survives,
          List.mem_cons]
        exact Or.inl True.intro
      · by_cases headSurvives : head.root ≠ step.deleted
        · simp only [advanceEntries, dite_eq_left headSurvives,
            List.mem_cons]
          exact Or.inr (ih inTail)
        · simp only [advanceEntries, dite_eq_right headSurvives]
          exact ih inTail

/-- The literal birth-to-terminal fate of one component in the active trace.
    Its recursive constructors keep the same charge origin and track the
    root through every intervening real prune. -/
inductive ComponentLifecycle (height : Nat) :
    {before after : Tree} →
    {chain : PruneChain before after} →
    {active : ActiveComponents height before} →
    {final : ActiveComponents height after} →
    FixedScaleTrace height chain active final →
    ActiveComponent height before → Type where
  | terminal {tree : Tree} (active : ActiveComponents height tree)
      (component : ActiveComponent height tree)
      (member : component ∈ active.entries) :
      ComponentLifecycle height (.done active) component
  | ordinaryDeath {before middle after : Tree}
      {tail : PruneChain middle after}
      {final : ActiveComponents height after}
      (step : PruneStep before middle)
      (active : ActiveComponents height before)
      (later : FixedScaleTrace height tail (active.advance step) final)
      (component : ActiveComponent height before)
      (member : component ∈ active.entries)
      (rootDeath : component.root = step.deleted) :
      ComponentLifecycle height (.ordinary step active later) component
  | ordinarySurvives {before middle after : Tree}
      {tail : PruneChain middle after}
      {final : ActiveComponents height after}
      (step : PruneStep before middle)
      (active : ActiveComponents height before)
      (later : FixedScaleTrace height tail (active.advance step) final)
      (component : ActiveComponent height before)
      (member : component ∈ active.entries)
      (survives : component.root ≠ step.deleted)
      (continued : ComponentLifecycle height later
        (component.advance step survives)) :
      ComponentLifecycle height (.ordinary step active later) component
  | chargeRetired {before middle after : Tree}
      {tail : PruneChain middle after}
      {final : ActiveComponents height after}
      (event : ScaleChargeEvent height before middle)
      (active : ActiveComponents height before)
      (later : FixedScaleTrace height tail (active.replace event) final)
      (component : ActiveComponent height before)
      (member : component ∈ active.entries)
      (overlap : ComponentOverlapsBlock component event) :
      ComponentLifecycle height (.charge event active later) component
  | chargeSurvives {before middle after : Tree}
      {tail : PruneChain middle after}
      {final : ActiveComponents height after}
      (event : ScaleChargeEvent height before middle)
      (active : ActiveComponents height before)
      (later : FixedScaleTrace height tail (active.replace event) final)
      (component : ActiveComponent height before)
      (member : component ∈ active.entries)
      (disjoint : KeysDisjoint component.region.keys event.block.keys)
      (continued : ComponentLifecycle height later
        (component.advance event.step
          (event.nonoverlap_root_survives component disjoint))) :
      ComponentLifecycle height (.charge event active later) component

/-- Every member of the pre-step active family has exactly a chronological
    fate: advancement, root death, same-scale retirement, or terminal life. -/
noncomputable def FixedScaleTrace.lifecycle
    {height : Nat} {before after : Tree}
    {chain : PruneChain before after}
    {active : ActiveComponents height before}
    {final : ActiveComponents height after}
    (trace : FixedScaleTrace height chain active final)
    (component : ActiveComponent height before)
    (member : component ∈ active.entries) :
    ComponentLifecycle height trace component := by
  induction trace with
  | done active => exact .terminal active component member
  | ordinary step active later ih =>
      by_cases rootDeath : component.root = step.deleted
      · exact .ordinaryDeath step active later component member rootDeath
      · have advancedMember :
            component.advance step rootDeath ∈
              (active.advance step).entries :=
          advance_mem_advanceEntries step active.entries component
            member rootDeath
        exact .ordinarySurvives step active later component member
          rootDeath (ih _ advancedMember)
  | charge event active later ih =>
      by_cases overlap : ComponentOverlapsBlock component event
      · exact .chargeRetired event active later component member overlap
      · have disjoint : KeysDisjoint component.region.keys
            event.block.keys :=
          (component_disjoint_block_iff_not_overlaps component event).mpr
            overlap
        have advancedMember :
            component.advance event.step
                (event.nonoverlap_root_survives component disjoint) ∈
              (active.replace event).entries := by
          change _ ∈ event.newComponent ::
            retainedEntries event active.entries
          exact List.mem_cons_of_mem _
            (advance_mem_retainedEntries event active.entries component
              member disjoint)
        exact .chargeSurvives event active later component member
          disjoint (ih _ advancedMember)

/-- A new same-scale charge's component is present immediately after its
    birth step and has a lifecycle along the exact remaining trace. -/
noncomputable def FixedScaleTrace.newChargeLifecycle
    {height : Nat} {before middle after : Tree}
    {tail : PruneChain middle after}
    {final : ActiveComponents height after}
    (event : ScaleChargeEvent height before middle)
    (active : ActiveComponents height before)
    (later : FixedScaleTrace height tail (active.replace event) final) :
    ComponentLifecycle height later event.newComponent :=
  later.lifecycle event.newComponent (by
    change event.newComponent ∈
      event.newComponent :: retainedEntries event active.entries
    exact List.mem_cons_self)

/-- Every fate ends at a real component state (before a retirement step, or
    at the terminal state). The exact deletion count is read from the
    component's recorded birth-to-state chain. -/
theorem ComponentLifecycle.componentPayment_prefix
    {height : Nat} {before after : Tree}
    {chain : PruneChain before after}
    {active : ActiveComponents height before}
    {final : ActiveComponents height after}
    {trace : FixedScaleTrace height chain active final}
    {component : ActiveComponent height before}
    (life : ComponentLifecycle height trace component)
    (terminalSmall : after.nodeCount ≤ 1) :
    ∃ endpoint : Σ tree : Tree, ActiveComponent height tree,
      2 ^ (height + 1) - 1 ≤
        endpoint.2.insideDeleteCount := by
  induction life with
  | terminal active component member =>
      rcases component.terminal_inside_payment terminalSmall with
        ⟨count, trace, bound⟩
      have exact := component.insideDeleteCount_spec
      have same := trace.nodeCount_exact
      have exactSize := exact.2
      refine ⟨⟨_, component⟩, ?_⟩
      change 2 ^ (height + 1) - 1 ≤ component.insideDeleteCount
      omega
  | ordinaryDeath step active later component member rootDeath =>
      rcases component.rootDeath_inside_payment step rootDeath with
        ⟨count, trace, _, bound⟩
      have exact := component.insideDeleteCount_spec
      have same := trace.nodeCount_exact
      refine ⟨⟨_, component⟩, ?_⟩
      change 2 ^ (height + 1) - 1 ≤ component.insideDeleteCount
      omega
  | ordinarySurvives step active later component member survives
      continued ih =>
      exact ih terminalSmall
  | chargeRetired event active later component member overlap =>
      rcases component.merge_inside_payment event overlap with
        ⟨count, trace, bound⟩
      have exact := component.insideDeleteCount_spec
      have same := trace.nodeCount_exact
      refine ⟨⟨_, component⟩, ?_⟩
      change 2 ^ (height + 1) - 1 ≤ component.insideDeleteCount
      omega
  | chargeSurvives event active later component member disjoint
      continued ih =>
      exact ih terminalSmall

/-- The paid count also carries the precise marked-region size equation and
    an `RegionInsideCount` certificate over the actual birth-to-end segment. -/
theorem ComponentLifecycle.componentPayment_exact
    {height : Nat} {before after : Tree}
    {chain : PruneChain before after}
    {active : ActiveComponents height before}
    {final : ActiveComponents height after}
    {trace : FixedScaleTrace height chain active final}
    {component : ActiveComponent height before}
    (life : ComponentLifecycle height trace component)
    (terminalSmall : after.nodeCount ≤ 1) :
    ∃ endpoint : Σ tree : Tree, ActiveComponent height tree,
      RegionInsideCount endpoint.2.root endpoint.2.sinceBirth
        endpoint.2.initialRegion endpoint.2.region
        endpoint.2.insideDeleteCount ∧
      endpoint.2.region.nodeCount + endpoint.2.insideDeleteCount =
        endpoint.2.initialRegion.nodeCount ∧
      2 ^ (height + 1) - 1 ≤
        endpoint.2.insideDeleteCount := by
  rcases life.componentPayment_prefix terminalSmall with
    ⟨endpoint, bound⟩
  exact ⟨endpoint, endpoint.2.insideDeleteCount_spec.1,
    endpoint.2.insideDeleteCount_spec.2, bound⟩

/-- The complete lifecycle count includes the retirement prune itself when
    its deleted key is inside the region. Its pre-retirement prefix is the
    count used by the conservative global payment argument. -/
noncomputable def ComponentLifecycle.insideDeleteCount
    {height : Nat} {before after : Tree}
    {chain : PruneChain before after}
    {active : ActiveComponents height before}
    {final : ActiveComponents height after}
    {trace : FixedScaleTrace height chain active final}
    {component : ActiveComponent height before}
    (life : ComponentLifecycle height trace component) : Nat :=
  match life with
  | .terminal _ component _ => component.insideDeleteCount
  | .ordinaryDeath _ _ _ component _ _ =>
      component.insideDeleteCount + 1
  | .ordinarySurvives _ _ _ _ _ _ continued =>
      continued.insideDeleteCount
  | .chargeRetired event _ _ component _ _ => by
      classical
      exact component.insideDeleteCount +
        if event.step.deleted ∈ component.region.keys then 1 else 0
  | .chargeSurvives _ _ _ _ _ _ continued =>
      continued.insideDeleteCount

/-- At root death the final marked region is empty. At a merge with a
    surviving root it is the region immediately after the merge prune. -/
noncomputable def ComponentLifecycle.finalRegion
    {height : Nat} {before after : Tree}
    {chain : PruneChain before after}
    {active : ActiveComponents height before}
    {final : ActiveComponents height after}
    {trace : FixedScaleTrace height chain active final}
    {component : ActiveComponent height before}
    (life : ComponentLifecycle height trace component) : Tree :=
  match life with
  | .terminal _ component _ => component.region
  | .ordinaryDeath .. => .nil
  | .ordinarySurvives _ _ _ _ _ _ continued =>
      continued.finalRegion
  | .chargeRetired event _ _ component _ _ => by
      classical
      exact if survives : component.root ≠ event.step.deleted then
        (component.advance event.step survives).region else .nil
  | .chargeSurvives _ _ _ _ _ _ continued =>
      continued.finalRegion

/-- `none` means survival to the terminal tree; the two `some` cases are
    exactly the existing root-death and same-scale merge retirement tags. -/
noncomputable def ComponentLifecycle.endReason
    {height : Nat} {before after : Tree}
    {chain : PruneChain before after}
    {active : ActiveComponents height before}
    {final : ActiveComponents height after}
    {trace : FixedScaleTrace height chain active final}
    {component : ActiveComponent height before}
    (life : ComponentLifecycle height trace component) :
    Option ComponentRetirement :=
  match life with
  | .terminal .. => none
  | .ordinaryDeath .. => some .rootDeath
  | .ordinarySurvives _ _ _ _ _ _ continued =>
      continued.endReason
  | .chargeRetired event _ _ component _ _ =>
      event.retirementReason component
  | .chargeSurvives _ _ _ _ _ _ continued =>
      continued.endReason

theorem ComponentLifecycle.insideDeleteCount_exact
    {height : Nat} {before after : Tree}
    {chain : PruneChain before after}
    {active : ActiveComponents height before}
    {final : ActiveComponents height after}
    {trace : FixedScaleTrace height chain active final}
    {component : ActiveComponent height before}
    (life : ComponentLifecycle height trace component) :
    life.finalRegion.nodeCount + life.insideDeleteCount =
      component.initialRegion.nodeCount := by
  induction life with
  | terminal active component member =>
      exact component.insideDeleteCount_spec.2
  | ordinaryDeath step active later component member rootDeath =>
      have markedDeleted := component.rooted
      rw [rootDeath] at markedDeleted
      rcases step.shape.deleted_root_is_leaf step.beforeRB.1.1
          markedDeleted with ⟨color, leafEq⟩
      have one : component.region.nodeCount = 1 := by
        rw [leafEq]
        rfl
      have exact := component.insideDeleteCount_spec.2
      change 0 + (component.insideDeleteCount + 1) =
        component.initialRegion.nodeCount
      omega
  | ordinarySurvives step active later component member survives
      continued ih =>
      change continued.finalRegion.nodeCount +
        continued.insideDeleteCount =
          component.initialRegion.nodeCount
      have sameInitial :
          (component.advance step survives).initialRegion =
            component.initialRegion := rfl
      rw [sameInitial] at ih
      exact ih

  | chargeRetired event active later component member overlap =>
      by_cases survives : component.root ≠ event.step.deleted
      · have delta := component.advance_insideDeleteCount
          event.step survives
        have afterExact :=
          (component.advance event.step survives).insideDeleteCount_spec.2
        have sameInitial :
            (component.advance event.step survives).initialRegion =
              component.initialRegion := rfl
        rw [sameInitial] at afterExact
        simp only [ComponentLifecycle.finalRegion,
          ComponentLifecycle.insideDeleteCount,
          dite_eq_left survives]
        omega
      · have rootDeath : component.root = event.step.deleted := by
          by_cases equal : component.root = event.step.deleted
          · exact equal
          · exact False.elim (survives equal)
        have markedDeleted := component.rooted
        rw [rootDeath] at markedDeleted
        rcases event.step.shape.deleted_root_is_leaf
            event.step.beforeRB.1.1 markedDeleted with
          ⟨color, leafEq⟩
        have one : component.region.nodeCount = 1 := by
          rw [leafEq]
          rfl
        have inside : event.step.deleted ∈ component.region.keys := by
          rw [← rootDeath]
          exact Tree.rootKey_mem component.rooted.1
        have exact := component.insideDeleteCount_spec.2
        simp only [ComponentLifecycle.finalRegion,
          ComponentLifecycle.insideDeleteCount,
          dite_eq_right survives, ite_eq_left inside,
          Tree.nodeCount]
        omega
  | chargeSurvives event active later component member disjoint
      continued ih =>
      change continued.finalRegion.nodeCount +
        continued.insideDeleteCount =
          component.initialRegion.nodeCount
      have sameInitial :
          (component.advance event.step
            (event.nonoverlap_root_survives component disjoint)).initialRegion =
              component.initialRegion := rfl
      rw [sameInitial] at ih
      exact ih

/-- Every complete birth-to-retirement or birth-to-terminal lifecycle pays
    the scale threshold. The stronger conservative prefix payment proved
    above means the retirement step is never needed for this bound. -/
theorem ComponentLifecycle.componentPayment
    {height : Nat} {before after : Tree}
    {chain : PruneChain before after}
    {active : ActiveComponents height before}
    {final : ActiveComponents height after}
    {trace : FixedScaleTrace height chain active final}
    {component : ActiveComponent height before}
    (life : ComponentLifecycle height trace component)
    (terminalSmall : after.nodeCount ≤ 1) :
    2 ^ (height + 1) - 1 ≤ life.insideDeleteCount := by
  induction life with
  | terminal active component member =>
      exact component.terminal_payment_count terminalSmall
  | ordinaryDeath step active later component member rootDeath =>
      have priorPayment := component.rootDeath_payment_count step rootDeath
      change 2 ^ (height + 1) - 1 ≤
        component.insideDeleteCount + 1
      omega
  | ordinarySurvives step active later component member survives
      continued ih =>
      exact ih terminalSmall
  | chargeRetired event active later component member overlap =>
      have priorPayment := component.merge_payment_count event overlap
      change 2 ^ (height + 1) - 1 ≤
        component.insideDeleteCount +
          (if event.step.deleted ∈ component.region.keys then 1 else 0)
      omega
  | chargeSurvives event active later component member disjoint
      continued ih =>
      exact ih terminalSmall

/-- The trace is produced by the same aligned recursion that chooses the
    actual Reachability program and reverse-prune steps. -/
noncomputable def ReachabilityPruneAligned.fixedScaleTrace
    {target terminal : Tree} {program : List Operation} {count : Nat}
    {chain : PruneChain target terminal}
    (aligned : ReachabilityPruneAligned target program count chain)
    (fixedHeight : Nat)
    (active : ActiveComponents fixedHeight target) :
    Σ final : ActiveComponents fixedHeight terminal,
      FixedScaleTrace fixedHeight chain active final := by
  induction aligned generalizing fixedHeight with
  | empty => exact ⟨active, .done active⟩
  | singleton key => exact ⟨active, .done active⟩
  | redLeaf located restore priorProgram step sameSmaller sameDeleted
      tail aligned ih =>
      obtain ⟨final, trace⟩ := ih fixedHeight (active.advance step)
      exact ⟨final, .ordinary step active trace⟩
  | @redTop target terminal left right pruned context root leaf height
      priorCount path rightShape located restore priorProgram step
      sameSmaller sameDeleted marked tail aligned ih =>
      by_cases sameHeight : fixedHeight = height
      · subst fixedHeight
        let event := ScaleChargeEvent.ofRedTop path rightShape located
          restore priorProgram step sameSmaller sameDeleted marked tail
          aligned
        obtain ⟨final, trace⟩ := ih height (active.replace event)
        exact ⟨final, .charge event active trace⟩
      · obtain ⟨final, trace⟩ := ih fixedHeight (active.advance step)
        exact ⟨final, .ordinary step active trace⟩
  | @allBlackRoot terminal left right pruned root leaf height priorCount
      path rightShape restore priorProgram step sameSmaller sameDeleted
      marked tail aligned ih =>
      by_cases sameHeight : fixedHeight = height
      · subst fixedHeight
        let event := ScaleChargeEvent.ofAllBlackRoot path rightShape
          restore priorProgram step sameSmaller sameDeleted marked tail
          aligned
        obtain ⟨final, trace⟩ := ih height (active.replace event)
        exact ⟨final, .charge event active trace⟩
      · obtain ⟨final, trace⟩ := ih fixedHeight (active.advance step)
        exact ⟨final, .ordinary step active trace⟩

noncomputable def ReachabilityHistoryWitness.fixedScaleTrace
    {target : Tree} (history : ReachabilityHistoryWitness target)
    (height : Nat) :
    Σ final : ActiveComponents height history.terminal,
      FixedScaleTrace height history.chain
        (ActiveComponents.empty height target) final :=
  history.aligned.fixedScaleTrace height
    (ActiveComponents.empty height target)

/-- The scale-specific count refers to the exact aligned trace paired with
    the selected Reachability program. -/
noncomputable def ReachabilityHistoryWitness.scaleChargeCount
    {target : Tree} (history : ReachabilityHistoryWitness target)
    (height : Nat) : Nat :=
  (history.fixedScaleTrace height).2.chargeCount

theorem ReachabilityHistoryWitness.scaleChargeCount_bound
    {target : Tree} (history : ReachabilityHistoryWitness target)
    (height : Nat) :
    history.scaleChargeCount height * (2 ^ (height + 1) - 1) ≤
      target.nodeCount := by
  rcases result : history.fixedScaleTrace height with ⟨final, trace⟩
  have paid := trace.chargeCount_mul_le_deletions
    history.terminalBase.nodeCount_le_one
  have total := history.chain.nodeCount_exact
  unfold ReachabilityHistoryWitness.scaleChargeCount
  rw [result]
  change trace.chargeCount * (2 ^ (height + 1) - 1) ≤
    target.nodeCount
  omega

theorem ReachabilityHistoryWitness.scaleRestoreCost_bound
    {target : Tree} (history : ReachabilityHistoryWitness target)
    (height : Nat) :
    history.scaleChargeCount height *
        restoreUpdateCount (height + 2) ≤
      4 * target.nodeCount := by
  have localBound := restoreUpdateCount_le_four_scalePayment height
  have countBound := history.scaleChargeCount_bound height
  calc
    history.scaleChargeCount height *
        restoreUpdateCount (height + 2) ≤
        history.scaleChargeCount height *
          (4 * (2 ^ (height + 1) - 1)) :=
      Nat.mul_le_mul_left _ localBound
    _ = 4 * (history.scaleChargeCount height *
          (2 ^ (height + 1) - 1)) := by
      rw [← Nat.mul_assoc,
        Nat.mul_comm (history.scaleChargeCount height) 4,
        Nat.mul_assoc]
    _ ≤ 4 * target.nodeCount := Nat.mul_le_mul_left _ countBound

end RedBlackRat.Construction
