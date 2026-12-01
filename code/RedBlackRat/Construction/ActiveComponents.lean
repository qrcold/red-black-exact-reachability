import RedBlackRat.Construction.Reachability

namespace RedBlackRat.Construction

open RedBlackRat
open RedBlackRat.CLRS

/-- A scale-specific birth event with exactly the data of a complex head in
    `ReachabilityPruneAligned`. The tail is the selected recursive history. -/
inductive ScaleCharge (height : Nat) :
    Tree → Tree → Rat → Tree → Type where
  | redTop {target terminal left right pruned : Tree}
      {context : Context} {root leaf : Rat} {priorCount : Nat}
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
      ScaleCharge height target restore.smaller root
        (.node .black root pruned (right.recolor .red))
  | allBlackRoot {terminal left right pruned : Tree}
      {root leaf : Rat} {priorCount : Nat}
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
      ScaleCharge height (.node .black root left right) restore.smaller root
        (.node .black root pruned (right.recolor .red))

def ScaleCharge.step {height : Nat} {before after : Tree}
    {root : Rat} {localTree : Tree}
    (charge : ScaleCharge height before after root localTree) :
    PruneStep before after := by
  cases charge with
  | redTop _ _ _ _ _ step _ _ _ _ _ => exact step
  | allBlackRoot _ _ _ _ step _ _ _ _ _ => exact step

def ScaleCharge.block {height : Nat} {before after : Tree}
    {root : Rat} {localTree : Tree}
    (charge : ScaleCharge height before after root localTree) : Tree := by
  cases charge with
  | @redTop target terminal left right pruned context root leaf
      priorCount path rightShape located restore priorProgram step
      sameSmaller sameDeleted marked tail aligned =>
      exact .node .red root left right
  | @allBlackRoot terminal left right pruned root leaf priorCount
      path rightShape restore priorProgram step sameSmaller sameDeleted
      marked tail aligned =>
      exact .node .black root left right

theorem ScaleCharge.hasAlignedHead
    {height : Nat} {before after : Tree} {root : Rat}
    {localTree : Tree}
    (charge : ScaleCharge height before after root localTree) :
    ∃ terminal : Tree, ∃ tail : PruneChain after terminal,
      ∃ program : List Operation, ∃ count : Nat,
        Nonempty (ReachabilityPruneAligned before program count
          (.cons charge.step tail)) := by
  cases charge with
  | @redTop target terminal left right pruned context root leaf
      priorCount path rightShape located restore priorProgram step
      sameSmaller sameDeleted marked tail aligned =>
      exact ⟨terminal, tail, priorProgram ++ restore.program,
        priorCount + (restoreUpdateCount (height + 1) +
          2 * (2 ^ (height + 1) - 1)),
        ⟨.redTop path rightShape located restore priorProgram step
          sameSmaller sameDeleted marked tail aligned⟩⟩
  | @allBlackRoot terminal left right pruned root leaf priorCount
      path rightShape restore priorProgram step sameSmaller sameDeleted
      marked tail aligned =>
      exact ⟨terminal, tail, priorProgram ++ restore.program,
        priorCount + (restoreUpdateCount (height + 1) +
          2 * (2 ^ (height + 1) - 1)),
        ⟨.allBlackRoot path rightShape restore priorProgram step
          sameSmaller sameDeleted marked tail aligned⟩⟩

/-- The exact local key inclusion shared by redTop and allBlackRoot: pruning
    removes one real key and recolors, but imports no key into the block. -/
theorem BlackLeftPrune.smallerLocal_keys_subset_block
    {height : Nat} {left pruned right : Tree} {root leaf : Rat}
    (path : BlackLeftPrune (height + 1) left leaf pruned)
    (originalColor : Color) :
    KeysSubset
      (Tree.node .black root pruned (right.recolor .red)).keys
      (Tree.node originalColor root left right).keys := by
  intro key member
  simp only [Tree.keys, Tree.recolor_keys, List.mem_cons,
    List.mem_append] at member ⊢
  rcases member with equal | inPruned | inRight
  · exact Or.inl equal
  · exact Or.inr (Or.inl (path.prunedKeysSubset key inPruned))
  · exact Or.inr (Or.inr inRight)

/-- A complex head of the aligned history, exposing only the facts needed
    for fixed-scale component replacement. -/
structure ScaleChargeEvent (height : Nat) (before after : Tree) where
  root : Rat
  localTree : Tree
  block : Tree
  origin : ScaleCharge height before after root localTree
  step : PruneStep before after
  stepEq : step = origin.step
  blockEq : block = origin.block
  marked : RootedAt root localTree after
  blockOccurs : ∃ depth, TreeOccurs before depth block
  deletedInBlock : step.deleted ∈ block.keys
  localKeysSubsetBlock : KeysSubset localTree.keys block.keys

theorem ScaleChargeEvent.hasAlignedHead
    {height : Nat} {before after : Tree}
    (event : ScaleChargeEvent height before after) :
    ∃ terminal : Tree, ∃ tail : PruneChain after terminal,
      ∃ program : List Operation, ∃ count : Nat,
        Nonempty (ReachabilityPruneAligned before program count
          (.cons event.step tail)) := by
  rcases event.origin.hasAlignedHead with
    ⟨terminal, tail, program, count, aligned⟩
  refine ⟨terminal, tail, program, count, ?_⟩
  rw [event.stepEq]
  exact aligned

def ScaleChargeEvent.ofRedTop
    {height priorCount : Nat}
    {target terminal left right pruned : Tree}
    {context : Context} {root leaf : Rat}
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
    ScaleChargeEvent height target restore.smaller := {
  root := root
  localTree := .node .black root pruned (right.recolor .red)
  block := .node .red root left right
  origin := .redTop path rightShape located restore priorProgram step
    sameSmaller sameDeleted marked tail aligned
  step := step
  stepEq := rfl
  blockEq := rfl
  marked := marked
  blockOccurs := by
    rw [located.1]
    exact (TreeOccurs.here : TreeOccurs
      (.node .red root left right) 0
      (.node .red root left right)).contextPlug context
  deletedInBlock := by
    rw [sameDeleted]
    simp [Tree.keys, path.leafMem]
  localKeysSubsetBlock :=
    path.smallerLocal_keys_subset_block .red
}

def ScaleChargeEvent.ofAllBlackRoot
    {height priorCount : Nat}
    {terminal left right pruned : Tree} {root leaf : Rat}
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
    ScaleChargeEvent height (.node .black root left right)
      restore.smaller := {
  root := root
  localTree := .node .black root pruned (right.recolor .red)
  block := .node .black root left right
  origin := .allBlackRoot path rightShape restore priorProgram step
    sameSmaller sameDeleted marked tail aligned
  step := step
  stepEq := rfl
  blockEq := rfl
  marked := marked
  blockOccurs := ⟨0, .here⟩
  deletedInBlock := by
    rw [sameDeleted]
    simp [Tree.keys, path.leafMem]
  localKeysSubsetBlock :=
    path.smallerLocal_keys_subset_block .black
}

/-- The current region is identified by its surviving root, while its birth
    certificate and chronological prune segment retain its provenance. -/
structure ActiveComponent (height : Nat) (current : Tree) where
  origin : Tree
  birth : Tree
  root : Rat
  initialRegion : Tree
  charge : ScaleCharge height origin birth root initialRegion
  sinceBirth : PruneChain birth current
  region : Tree
  rooted : RootedAt root region current
  descends : RegionDescends initialRegion region

def ScaleChargeEvent.newComponent
    {height : Nat} {before after : Tree}
    (event : ScaleChargeEvent height before after) :
    ActiveComponent height after := {
  origin := before
  birth := after
  root := event.root
  initialRegion := event.localTree
  charge := event.origin
  sinceBirth := .refl after
  region := event.localTree
  rooted := event.marked
  descends := RegionDescends.refl event.localTree
}

theorem ActiveComponent.root_mem
    {height : Nat} {current : Tree}
    (component : ActiveComponent height current) :
    component.root ∈ current.keys := by
  rcases component.rooted with ⟨rootEq, _, occurs⟩
  exact occurs.key_mem_whole (Tree.rootKey_mem rootEq)

/-- The symmetric form makes list-order choices irrelevant. -/
def ComponentDisjoint {height : Nat} {tree : Tree}
    (first second : ActiveComponent height tree) : Prop :=
  KeysDisjoint first.region.keys second.region.keys

theorem ComponentDisjoint.symm {height : Nat} {tree : Tree}
    {first second : ActiveComponent height tree}
    (disjoint : ComponentDisjoint first second) :
    ComponentDisjoint second first := by
  intro key inSecond inFirst
  exact disjoint key inFirst inSecond

/-- A finite family of genuinely born, still rooted, shrinking regions. -/
structure ActiveComponents (height : Nat) (tree : Tree) where
  entries : List (ActiveComponent height tree)
  pairwise : entries.Pairwise ComponentDisjoint

theorem ActiveComponents.root_mem
    {height : Nat} {tree : Tree} (active : ActiveComponents height tree)
    (component : ActiveComponent height tree)
    (_member : component ∈ active.entries) :
    component.root ∈ tree.keys := component.root_mem

def ComponentOverlapsBlock {height : Nat} {before after : Tree}
    (component : ActiveComponent height before)
    (event : ScaleChargeEvent height before after) : Prop :=
  ∃ key, key ∈ component.region.keys ∧ key ∈ event.block.keys

theorem component_disjoint_block_iff_not_overlaps
    {height : Nat} {before after : Tree}
    (component : ActiveComponent height before)
    (event : ScaleChargeEvent height before after) :
    KeysDisjoint component.region.keys event.block.keys ↔
      ¬ ComponentOverlapsBlock component event := by
  constructor
  · intro disjoint overlap
    rcases overlap with ⟨key, inRegion, inBlock⟩
    exact disjoint key inRegion inBlock
  · intro noOverlap key inRegion inBlock
    exact noOverlap ⟨key, inRegion, inBlock⟩

noncomputable def ActiveComponents.overlapping
    {height : Nat} {before after : Tree}
    (active : ActiveComponents height before)
    (event : ScaleChargeEvent height before after) :
    List (ActiveComponent height before) := by
  classical
  exact active.entries.filter (fun component =>
    ComponentOverlapsBlock component event)

noncomputable def ActiveComponents.nonoverlapping
    {height : Nat} {before after : Tree}
    (active : ActiveComponents height before)
    (event : ScaleChargeEvent height before after) :
    List (ActiveComponent height before) := by
  classical
  exact active.entries.filter (fun component =>
    ¬ ComponentOverlapsBlock component event)

theorem ActiveComponents.mem_overlapping_iff
    {height : Nat} {before after : Tree}
    (active : ActiveComponents height before)
    (event : ScaleChargeEvent height before after)
    (component : ActiveComponent height before) :
    component ∈ active.overlapping event ↔
      component ∈ active.entries ∧
        ComponentOverlapsBlock component event := by
  classical
  simp [ActiveComponents.overlapping]

theorem ActiveComponents.mem_nonoverlapping_iff
    {height : Nat} {before after : Tree}
    (active : ActiveComponents height before)
    (event : ScaleChargeEvent height before after)
    (component : ActiveComponent height before) :
    component ∈ active.nonoverlapping event ↔
      component ∈ active.entries ∧
        KeysDisjoint component.region.keys event.block.keys := by
  classical
  simp [ActiveComponents.nonoverlapping,
    component_disjoint_block_iff_not_overlaps]

theorem ScaleChargeEvent.nonoverlap_root_survives
    {height : Nat} {before after : Tree}
    (event : ScaleChargeEvent height before after)
    (component : ActiveComponent height before)
    (disjoint : KeysDisjoint component.region.keys event.block.keys) :
    component.root ≠ event.step.deleted := by
  intro equal
  have rootMember : component.root ∈ component.region.keys :=
    Tree.rootKey_mem component.rooted.1
  have deletedMember := event.deletedInBlock
  rw [← equal] at deletedMember
  exact disjoint component.root rootMember deletedMember

/-- A surviving marked root follows one literal prune, without changing its
    charge origin or admitting keys from outside its old region. -/
noncomputable def ActiveComponent.advance
    {height : Nat} {before after : Tree}
    (component : ActiveComponent height before)
    (step : PruneStep before after)
    (survives : component.root ≠ step.deleted) :
    ActiveComponent height after := by
  classical
  let tracked := step.shape.trackRootedAt_exact step.beforeRB.1.1
    component.rooted survives
  let nextRegion := Classical.choose tracked
  have nextSpec := Classical.choose_spec tracked
  exact {
    origin := component.origin
    birth := component.birth
    root := component.root
    initialRegion := component.initialRegion
    charge := component.charge
    sinceBirth := component.sinceBirth.append
      (.cons step (.refl after))
    region := nextRegion
    rooted := nextSpec.1
    descends := component.descends.trans nextSpec.2.1
  }

theorem ActiveComponent.advance_keys_subset
    {height : Nat} {before after : Tree}
    (component : ActiveComponent height before)
    (step : PruneStep before after)
    (survives : component.root ≠ step.deleted) :
    KeysSubset (component.advance step survives).region.keys
      component.region.keys := by
  rcases step.shape.trackRootedAt_exact step.beforeRB.1.1
      component.rooted survives with
    ⟨nextRegion, nextRooted, descends, _, _, _⟩
  have same := RootedAt.unique step.afterRB.1.1
    (component.advance step survives).rooted nextRooted
  rw [same]
  exact descends.keys_subset

theorem ScaleChargeEvent.nonoverlap_after_disjoint
    {height : Nat} {before after : Tree}
    (event : ScaleChargeEvent height before after)
    (component : ActiveComponent height before)
    (disjoint : KeysDisjoint component.region.keys event.block.keys) :
    ComponentDisjoint
      (component.advance event.step
        (event.nonoverlap_root_survives component disjoint))
      event.newComponent := by
  intro key inOld inNew
  have oldMember := component.advance_keys_subset event.step
    (event.nonoverlap_root_survives component disjoint) key inOld
  have blockMember := event.localKeysSubsetBlock key inNew
  exact disjoint key oldMember blockMember

theorem ComponentDisjoint.advance
    {height : Nat} {before after : Tree}
    {first second : ActiveComponent height before}
    (disjoint : ComponentDisjoint first second)
    (step : PruneStep before after)
    (firstSurvives : first.root ≠ step.deleted)
    (secondSurvives : second.root ≠ step.deleted) :
    ComponentDisjoint (first.advance step firstSurvives)
      (second.advance step secondSurvives) := by
  intro key inFirst inSecond
  have oldFirst := first.advance_keys_subset step firstSurvives key inFirst
  have oldSecond := second.advance_keys_subset step secondSurvives key inSecond
  exact disjoint key oldFirst oldSecond

/-- Keep every component whose root survives this literal prune. -/
noncomputable def advanceEntries {height : Nat} {before after : Tree}
    (step : PruneStep before after) :
    List (ActiveComponent height before) →
      List (ActiveComponent height after)
  | [] => []
  | component :: rest =>
      if survives : component.root ≠ step.deleted then
        component.advance step survives :: advanceEntries step rest
      else advanceEntries step rest

theorem mem_advanceEntries {height : Nat} {before after : Tree}
    (step : PruneStep before after)
    (components : List (ActiveComponent height before))
    (current : ActiveComponent height after)
    (member : current ∈ advanceEntries step components) :
    ∃ previous, previous ∈ components ∧
      ∃ survives : previous.root ≠ step.deleted,
        current = previous.advance step survives := by
  induction components with
  | nil => simp [advanceEntries] at member
  | cons head tail ih =>
      by_cases survives : head.root ≠ step.deleted
      · simp only [advanceEntries, dite_eq_left survives, List.mem_cons] at member
        rcases member with equal | inTail
        · exact ⟨head, by simp, survives, equal⟩
        · rcases ih inTail with ⟨previous, previousMem, proof, equal⟩
          exact ⟨previous, by simp [previousMem], proof, equal⟩
      · simp only [advanceEntries, dite_eq_right survives] at member
        rcases ih member with ⟨previous, previousMem, proof, equal⟩
        exact ⟨previous, by simp [previousMem], proof, equal⟩

theorem advanceEntries_pairwise {height : Nat} {before after : Tree}
    (step : PruneStep before after)
    (components : List (ActiveComponent height before))
    (pairwise : components.Pairwise ComponentDisjoint) :
    (advanceEntries step components).Pairwise ComponentDisjoint := by
  induction components with
  | nil => exact .nil
  | cons head tail ih =>
      have parts := List.pairwise_cons.mp pairwise
      by_cases survives : head.root ≠ step.deleted
      · simp only [advanceEntries, dite_eq_left survives]
        apply List.pairwise_cons.mpr
        constructor
        · intro current member
          rcases mem_advanceEntries step tail current member with
            ⟨previous, previousMem, proof, equal⟩
          subst current
          exact (parts.1 previous previousMem).advance step
            survives proof
        · exact ih parts.2
      · simp only [advanceEntries, dite_eq_right survives]
        exact ih parts.2

/-- Ordinary prune update, including retirement when a marked root dies. -/
noncomputable def ActiveComponents.advance
    {height : Nat} {before after : Tree}
    (active : ActiveComponents height before)
    (step : PruneStep before after) :
    ActiveComponents height after :=
  ⟨advanceEntries step active.entries,
    advanceEntries_pairwise step active.entries active.pairwise⟩

/-- For a new charge, retain precisely the old components disjoint from its
    pre-prune block. Overlapping components may be arbitrarily numerous. -/
noncomputable def retainedEntries
    {height : Nat} {before after : Tree}
    (event : ScaleChargeEvent height before after) :
    List (ActiveComponent height before) →
      List (ActiveComponent height after)
  | [] => []
  | component :: rest => by
      classical
      by_cases disjoint :
          KeysDisjoint component.region.keys event.block.keys
      · exact component.advance event.step
          (event.nonoverlap_root_survives component disjoint) ::
            retainedEntries event rest
      · exact retainedEntries event rest

theorem mem_retainedEntries
    {height : Nat} {before after : Tree}
    (event : ScaleChargeEvent height before after)
    (components : List (ActiveComponent height before))
    (current : ActiveComponent height after)
    (member : current ∈ retainedEntries event components) :
    ∃ previous, previous ∈ components ∧
      ∃ disjoint : KeysDisjoint previous.region.keys event.block.keys,
        current = previous.advance event.step
          (event.nonoverlap_root_survives previous disjoint) := by
  induction components with
  | nil => simp [retainedEntries] at member
  | cons head tail ih =>
      by_cases disjoint : KeysDisjoint head.region.keys event.block.keys
      · simp only [retainedEntries, dite_eq_left disjoint, List.mem_cons] at member
        rcases member with equal | inTail
        · exact ⟨head, by simp, disjoint, equal⟩
        · rcases ih inTail with ⟨previous, previousMem, proof, equal⟩
          exact ⟨previous, by simp [previousMem], proof, equal⟩
      · simp only [retainedEntries, dite_eq_right disjoint] at member
        rcases ih member with ⟨previous, previousMem, proof, equal⟩
        exact ⟨previous, by simp [previousMem], proof, equal⟩

theorem advance_mem_retainedEntries
    {height : Nat} {before after : Tree}
    (event : ScaleChargeEvent height before after)
    (components : List (ActiveComponent height before))
    (component : ActiveComponent height before)
    (member : component ∈ components)
    (disjoint : KeysDisjoint component.region.keys event.block.keys) :
    component.advance event.step
        (event.nonoverlap_root_survives component disjoint) ∈
      retainedEntries event components := by
  induction components with
  | nil => simp at member
  | cons head tail ih =>
      rcases List.mem_cons.mp member with equal | inTail
      · subst component
        simp only [retainedEntries, dite_eq_left disjoint, List.mem_cons]
        exact Or.inl True.intro
      · by_cases headDisjoint :
          KeysDisjoint head.region.keys event.block.keys
        · simp only [retainedEntries, dite_eq_left headDisjoint, List.mem_cons]
          exact Or.inr (ih inTail)
        · simp only [retainedEntries, dite_eq_right headDisjoint]
          exact ih inTail

theorem retainedEntries_pairwise
    {height : Nat} {before after : Tree}
    (event : ScaleChargeEvent height before after)
    (components : List (ActiveComponent height before))
    (pairwise : components.Pairwise ComponentDisjoint) :
    (retainedEntries event components).Pairwise ComponentDisjoint := by
  induction components with
  | nil => exact .nil
  | cons head tail ih =>
      have parts := List.pairwise_cons.mp pairwise
      by_cases disjoint : KeysDisjoint head.region.keys event.block.keys
      · simp only [retainedEntries, dite_eq_left disjoint]
        apply List.pairwise_cons.mpr
        constructor
        · intro current member
          rcases mem_retainedEntries event tail current member with
            ⟨previous, previousMem, proof, equal⟩
          subst current
          exact (parts.1 previous previousMem).advance event.step
            (event.nonoverlap_root_survives head disjoint)
            (event.nonoverlap_root_survives previous proof)
        · exact ih parts.2
      · simp only [retainedEntries, dite_eq_right disjoint]
        exact ih parts.2

theorem retainedEntries_disjoint_new
    {height : Nat} {before after : Tree}
    (event : ScaleChargeEvent height before after)
    (components : List (ActiveComponent height before)) :
    ∀ current ∈ retainedEntries event components,
      ComponentDisjoint event.newComponent current := by
  intro current member
  rcases mem_retainedEntries event components current member with
    ⟨previous, _, disjoint, equal⟩
  subst current
  exact (event.nonoverlap_after_disjoint previous disjoint).symm

/-- Retire every overlapping component, advance every other component, and
    install the newly charged post-prune local region. -/
noncomputable def ActiveComponents.replace
    {height : Nat} {before after : Tree}
    (active : ActiveComponents height before)
    (event : ScaleChargeEvent height before after) :
    ActiveComponents height after := {
  entries := event.newComponent :: retainedEntries event active.entries
  pairwise := List.pairwise_cons.mpr
    ⟨retainedEntries_disjoint_new event active.entries,
      retainedEntries_pairwise event active.entries active.pairwise⟩
}

/-- Traverse the selected reverse prune history at one fixed scale. The
    invariant is carried by the result type at every recursive call. -/
noncomputable def ReachabilityPruneAligned.propagateComponents
    {target terminal : Tree} {program : List Operation} {count : Nat}
    {chain : PruneChain target terminal}
    (aligned : ReachabilityPruneAligned target program count chain)
    (fixedHeight : Nat)
    (active : ActiveComponents fixedHeight target) :
    ActiveComponents fixedHeight terminal := by
  induction aligned generalizing fixedHeight with
  | empty => exact active
  | singleton key => exact active
  | redLeaf located restore priorProgram step sameSmaller sameDeleted
      tail aligned ih =>
      exact ih fixedHeight (active.advance step)
  | @redTop target terminal left right pruned context root leaf height
      priorCount path rightShape located restore priorProgram step
      sameSmaller sameDeleted marked tail aligned ih =>
      by_cases sameHeight : fixedHeight = height
      · subst fixedHeight
        let event := ScaleChargeEvent.ofRedTop path rightShape located
          restore priorProgram step sameSmaller sameDeleted marked tail
          aligned
        exact ih height (active.replace event)
      · exact ih fixedHeight (active.advance step)

  | @allBlackRoot terminal left right pruned root leaf height priorCount
      path rightShape restore priorProgram step sameSmaller sameDeleted
      marked tail aligned ih =>
      by_cases sameHeight : fixedHeight = height
      · subst fixedHeight
        let event := ScaleChargeEvent.ofAllBlackRoot path rightShape
          restore priorProgram step sameSmaller sameDeleted marked tail
          aligned
        exact ih height (active.replace event)
      · exact ih fixedHeight (active.advance step)

def ActiveComponents.empty (height : Nat) (tree : Tree) :
    ActiveComponents height tree := ⟨[], .nil⟩

/-- The fixed-scale invariant, run from no active marks, on the exact
    history paired with the chosen reachability program. -/
noncomputable def ReachabilityHistoryWitness.activeAtTerminal
    {target : Tree} (history : ReachabilityHistoryWitness target)
    (height : Nat) : ActiveComponents height history.terminal :=
  history.aligned.propagateComponents height
    (ActiveComponents.empty height target)

/-- At an all-black-root charge the charged block is the whole pre-prune
    tree, so every existing marked region overlaps it. -/
theorem ScaleChargeEvent.allBlackRoot_overlaps_every_component
    {height priorCount : Nat}
    {terminal left right pruned : Tree} {root leaf : Rat}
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
      priorCount tail)
    (component : ActiveComponent height
      (.node .black root left right)) :
    ComponentOverlapsBlock component
      (ScaleChargeEvent.ofAllBlackRoot path rightShape restore
        priorProgram step sameSmaller sameDeleted marked tail aligned) := by
  exact ⟨component.root, Tree.rootKey_mem component.rooted.1,
    component.root_mem⟩

theorem retainedEntries_nil_of_all_overlap
    {height : Nat} {before after : Tree}
    (event : ScaleChargeEvent height before after)
    (components : List (ActiveComponent height before))
    (allOverlap : ∀ component ∈ components,
      ComponentOverlapsBlock component event) :
    retainedEntries event components = [] := by
  induction components with
  | nil => rfl
  | cons head tail ih =>
      have overlap := allOverlap head (by simp)
      have noDisjoint : ¬ KeysDisjoint head.region.keys
          event.block.keys := by
        intro disjoint
        exact (component_disjoint_block_iff_not_overlaps head event).mp
          disjoint overlap
      simp only [retainedEntries, dite_eq_right noDisjoint]
      exact ih (by
        intro component member
        exact allOverlap component (by simp [member]))

theorem ScaleChargeEvent.allBlackRoot_replace_singleton
    {height priorCount : Nat}
    {terminal left right pruned : Tree} {root leaf : Rat}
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
      priorCount tail)
    (active : ActiveComponents height (.node .black root left right)) :
    (active.replace (ScaleChargeEvent.ofAllBlackRoot path rightShape
      restore priorProgram step sameSmaller sameDeleted marked tail
      aligned)).entries =
      [(ScaleChargeEvent.ofAllBlackRoot path rightShape restore
        priorProgram step sameSmaller sameDeleted marked tail
        aligned).newComponent] := by
  let event := ScaleChargeEvent.ofAllBlackRoot path rightShape restore
    priorProgram step sameSmaller sameDeleted marked tail aligned
  have noneRetained : retainedEntries event active.entries = [] := by
    apply retainedEntries_nil_of_all_overlap
    intro component member
    exact ScaleChargeEvent.allBlackRoot_overlaps_every_component
      path rightShape restore priorProgram step sameSmaller sameDeleted
      marked tail aligned component
  change event.newComponent :: retainedEntries event active.entries =
    [event.newComponent]
  simp [noneRetained]

/-- Root deletion retires a component; otherwise it advances by the same
    prune step. This numeric tag records the reason but no payment. -/
inductive ComponentRetirement where
  | rootDeath
  | mergedByCharge
  deriving DecidableEq

/-- A non-charge step retires exactly marked roots deleted by that step. -/
noncomputable def ordinaryRetirementReason
    {height : Nat} {before after : Tree}
    (step : PruneStep before after)
    (component : ActiveComponent height before) :
    Option ComponentRetirement :=
  if component.root = step.deleted then some .rootDeath else none

/-- Every overlapping component retires at a charge. If its root is the
    deleted key, record root death; otherwise record merge/replacement. -/
noncomputable def ScaleChargeEvent.retirementReason
    {height : Nat} {before after : Tree}
    (event : ScaleChargeEvent height before after)
    (component : ActiveComponent height before) :
    Option ComponentRetirement := by
  classical
  exact if ComponentOverlapsBlock component event then
    if component.root = event.step.deleted then
      some .rootDeath
    else some .mergedByCharge
    else none

theorem ordinaryRetirementReason_rootDeath_iff
    {height : Nat} {before after : Tree}
    (step : PruneStep before after)
    (component : ActiveComponent height before) :
    ordinaryRetirementReason step component = some .rootDeath ↔
      component.root = step.deleted := by
  by_cases equal : component.root = step.deleted <;>
    simp [ordinaryRetirementReason, equal]

theorem ScaleChargeEvent.retirementReason_rootDeath_iff
    {height : Nat} {before after : Tree}
    (event : ScaleChargeEvent height before after)
    (component : ActiveComponent height before) :
    event.retirementReason component = some .rootDeath ↔
      ComponentOverlapsBlock component event ∧
        component.root = event.step.deleted := by
  classical
  by_cases overlap : ComponentOverlapsBlock component event
  · by_cases equal : component.root = event.step.deleted <;>
      simp [ScaleChargeEvent.retirementReason, overlap, equal]
  · simp [ScaleChargeEvent.retirementReason, overlap]

theorem ScaleChargeEvent.retirementReason_merge_iff
    {height : Nat} {before after : Tree}
    (event : ScaleChargeEvent height before after)
    (component : ActiveComponent height before) :
    event.retirementReason component = some .mergedByCharge ↔
      ComponentOverlapsBlock component event ∧
        component.root ≠ event.step.deleted := by
  classical
  by_cases overlap : ComponentOverlapsBlock component event
  · by_cases equal : component.root = event.step.deleted <;>
      simp [ScaleChargeEvent.retirementReason, overlap, equal]
  · simp [ScaleChargeEvent.retirementReason, overlap]

/-- Only roots deleted by an ordinary prune appear in this reason log. -/
noncomputable def ActiveComponents.ordinaryRetirements
    {height : Nat} {before after : Tree}
    (active : ActiveComponents height before)
    (step : PruneStep before after) :
    List (Rat × ComponentRetirement) :=
  active.entries.filterMap fun component =>
    (ordinaryRetirementReason step component).map
      (fun reason => (component.root, reason))

theorem ActiveComponents.root_death_logged
    {height : Nat} {before after : Tree}
    (active : ActiveComponents height before)
    (step : PruneStep before after)
    (component : ActiveComponent height before)
    (member : component ∈ active.entries)
    (deletedRoot : component.root = step.deleted) :
    (component.root, .rootDeath) ∈ active.ordinaryRetirements step := by
  have reasonEq :=
    (ordinaryRetirementReason_rootDeath_iff step component).mpr
      deletedRoot
  apply List.mem_filterMap.mpr
  exact ⟨component, member, by simp [reasonEq]⟩

/-- At a charge, log every overlapping old component as either root death
    or merge/replacement. No deletion payments are assigned here. -/
noncomputable def ActiveComponents.chargeRetirements
    {height : Nat} {before after : Tree}
    (active : ActiveComponents height before)
    (event : ScaleChargeEvent height before after) :
    List (Rat × ComponentRetirement) :=
  active.entries.filterMap fun component =>
    (event.retirementReason component).map
      (fun reason => (component.root, reason))

theorem ActiveComponents.overlap_has_retirement
    {height : Nat} {before after : Tree}
    (active : ActiveComponents height before)
    (event : ScaleChargeEvent height before after)
    (component : ActiveComponent height before)
    (member : component ∈ active.overlapping event) :
    ∃ reason, (component.root, reason) ∈
      active.chargeRetirements event := by
  rcases (active.mem_overlapping_iff event component).mp member with
    ⟨inEntries, overlap⟩
  by_cases rootDeath : component.root = event.step.deleted
  · refine ⟨.rootDeath, ?_⟩
    have reasonEq :=
      (event.retirementReason_rootDeath_iff component).mpr
        ⟨overlap, rootDeath⟩
    apply List.mem_filterMap.mpr
    exact ⟨component, inEntries, by simp [reasonEq]⟩
  · refine ⟨.mergedByCharge, ?_⟩
    have reasonEq :=
      (event.retirementReason_merge_iff component).mpr
        ⟨overlap, rootDeath⟩
    apply List.mem_filterMap.mpr
    exact ⟨component, inEntries, by simp [reasonEq]⟩

theorem ActiveComponents.advance_root_death_absent
    {height : Nat} {before after : Tree}
    (active : ActiveComponents height before)
    (step : PruneStep before after)
    (component : ActiveComponent height after)
    (_member : component ∈ (active.advance step).entries) :
    component.root ≠ step.deleted := by
  intro equal
  have survives := component.root_mem
  rw [equal] at survives
  exact step.deleted_not_mem_after survives

end RedBlackRat.Construction
