import RedBlackRat.Construction.PruneCoverage

namespace RedBlackRat.Construction

open RedBlackRat
open RedBlackRat.CLRS

/-- One literal prune from the existing coverage branches, with no restore
    operations. The shape field certifies that surviving nodes never move. -/
structure PruneStep (before after : Tree) where
  deleted : Rat
  beforeRB : RBTree before
  afterRB : RBTree after
  shape : OneLeafPruneShape deleted before after
  count : after.nodeCount + 1 = before.nodeCount

theorem OneLeafPruneShape.count
    {deleted : Rat} {before after : Tree}
    (shape : OneLeafPruneShape deleted before after) :
    after.nodeCount + 1 = before.nodeCount := by
  have lengthEq := shape.keysPerm.length_eq
  simp only [List.length_cons] at lengthEq
  rw [Tree.keys_length_eq_nodeCount,
    Tree.keys_length_eq_nodeCount] at lengthEq
  omega

def PruneStep.ofShape
    {before after : Tree} {deleted : Rat}
    (beforeRB : RBTree before) (afterRB : RBTree after)
    (shape : OneLeafPruneShape deleted before after) :
    PruneStep before after :=
  ⟨deleted, beforeRB, afterRB, shape, shape.count⟩

theorem PruneStep.deleted_mem_before
    {before after : Tree} (step : PruneStep before after) :
    step.deleted ∈ before.keys := by
  exact step.shape.keysPerm.mem_iff.mpr (by simp)

theorem PruneStep.deleted_not_mem_after
    {before after : Tree} (step : PruneStep before after) :
    step.deleted ∉ after.keys :=
  step.shape.deleted_not_mem step.beforeRB.1.1

theorem PruneStep.keys_subset
    {before after : Tree} (step : PruneStep before after) :
    ∀ key, key ∈ after.keys → key ∈ before.keys := by
  intro key member
  exact step.shape.keysPerm.mem_iff.mpr (by simp [member])

def PruneStep.redLeaf
    {target : Tree} {context : Context} {key : Rat}
    (legal : RBTree target)
    (located : context.Locates target (.node .red key .nil .nil)) :
    PruneStep target (context.plug .nil) := by
  have afterRB :=
    (delete_located_redLeaf_complete_correct legal located).2.1
  have shape : OneLeafPruneShape key target (context.plug .nil) := by
    rw [located.1]
    exact redLeaf_oneLeafShape context key
  exact PruneStep.ofShape legal afterRB shape

def PruneStep.redTop
    {height : Nat} {target left right pruned : Tree}
    {context : Context} {root leaf : Rat}
    (path : BlackLeftPrune (height + 1) left leaf pruned)
    (rightShape : IsE (height + 1) right)
    (legal : RBTree target)
    (located : context.Locates target (.node .red root left right)) :
    PruneStep target
      (context.plug (.node .black root pruned (right.recolor .red))) := by
  have parent := locatedRed_hasBlackParent legal located
  have afterRB :=
    (path.deleteBelowRed_correct rightShape legal located parent).1
  have shape : OneLeafPruneShape leaf target
      (context.plug (.node .black root pruned (right.recolor .red))) := by
    rw [located.1]
    exact path.redTop_oneLeafShape context
  exact PruneStep.ofShape legal afterRB shape

def PruneStep.allBlackRoot
    {height : Nat} {left right pruned : Tree} {root leaf : Rat}
    (path : BlackLeftPrune (height + 1) left leaf pruned)
    (rightShape : IsE (height + 1) right)
    (legal : RBTree (.node .black root left right)) :
    PruneStep (.node .black root left right)
      (.node .black root pruned (right.recolor .red)) := by
  have wholePath : BlackLeftPrune (height + 2)
      (.node .black root left right) leaf
      (.node .black root pruned (right.recolor .red)) :=
    .grow path rightShape
  exact PruneStep.ofShape legal
    (wholePath.prunedRBAtRoot legal.1.1)
    path.allBlackRoot_oneLeafShape

/-- A chronological chain of actual-tree prune certificates. -/
inductive PruneChain : Tree → Tree → Type where
  | refl (tree : Tree) : PruneChain tree tree
  | cons {before middle after : Tree}
      (step : PruneStep before middle)
      (tail : PruneChain middle after) : PruneChain before after

def PruneChain.deletedKeys {before after : Tree}
    (chain : PruneChain before after) : List Rat :=
  match chain with
  | .refl _ => []
  | .cons step tail => step.deleted :: tail.deletedKeys

theorem PruneChain.keysPerm {before after : Tree}
    (chain : PruneChain before after) :
    before.keys.Perm (chain.deletedKeys ++ after.keys) := by
  induction chain with
  | refl tree => exact List.Perm.refl _
  | cons step tail ih =>
      exact step.shape.keysPerm.trans (ih.cons step.deleted)

theorem PruneChain.keys_subset {before after : Tree}
    (chain : PruneChain before after) :
    ∀ key, key ∈ after.keys → key ∈ before.keys := by
  intro key member
  exact chain.keysPerm.mem_iff.mpr (by simp [member])

theorem PruneChain.deletedKeys_mem_before {before after : Tree}
    (chain : PruneChain before after) :
    ∀ key, key ∈ chain.deletedKeys → key ∈ before.keys := by
  intro key member
  exact chain.keysPerm.mem_iff.mpr
    (List.mem_append.mpr (Or.inl member))

theorem PruneChain.deletedKeys_nodup {before after : Tree}
    (chain : PruneChain before after)
    (ordered : BST before) : chain.deletedKeys.Nodup := by
  have noDuplicates := BST.keys_nodup ordered
  have combined := chain.keysPerm.nodup_iff.mp noDuplicates
  exact (List.nodup_append.mp combined).1

theorem PruneChain.deleted_absent_at_end
    {before after : Tree} (chain : PruneChain before after)
    {key : Rat} (deleted : key ∈ chain.deletedKeys) :
    key ∉ after.keys := by
  have ordered : BST before := by
    cases chain with
    | refl tree => simp [PruneChain.deletedKeys] at deleted
    | cons step tail => exact step.beforeRB.1.1
  have combined := chain.keysPerm.nodup_iff.mp
    (BST.keys_nodup ordered)
  have disjoint := (List.nodup_append.mp combined).2.2
  intro member
  exact (disjoint key deleted key member) rfl

theorem PruneChain.nodeCount_exact {before after : Tree}
    (chain : PruneChain before after) :
    after.nodeCount + chain.deletedKeys.length = before.nodeCount := by
  induction chain with
  | refl tree => simp [PruneChain.deletedKeys]
  | cons step tail ih =>
      simp only [PruneChain.deletedKeys, List.length_cons]
      have stepCount := step.count
      omega

def PruneChain.append {first middle last : Tree}
    (earlier : PruneChain first middle)
    (later : PruneChain middle last) : PruneChain first last :=
  match earlier with
  | .refl _ => later
  | .cons step tail => .cons step (tail.append later)

theorem PruneChain.deletedKeys_append {first middle last : Tree}
    (earlier : PruneChain first middle)
    (later : PruneChain middle last) :
    (earlier.append later).deletedKeys =
      earlier.deletedKeys ++ later.deletedKeys := by
  induction earlier with
  | refl tree => rfl
  | cons step tail ih =>
      simp only [PruneChain.append, PruneChain.deletedKeys,
        ih, List.cons_append]

theorem PruneChain.segment_deletedKeys_disjoint
    {first middle last : Tree}
    (earlier : PruneChain first middle)
    (later : PruneChain middle last)
    (ordered : BST first) :
    ∀ key, key ∈ earlier.deletedKeys →
      key ∉ later.deletedKeys := by
  have unique := (earlier.append later).deletedKeys_nodup ordered
  rw [earlier.deletedKeys_append later] at unique
  have distinct := (List.nodup_append.mp unique).2.2
  intro key inEarlier inLater
  exact (distinct key inEarlier key inLater) rfl

inductive PruneTerminal : Tree → Prop where
  | empty : PruneTerminal .nil
  | singleton (key : Rat) :
      PruneTerminal (.node .black key .nil .nil)

/-- Follows the same `pruneCoverage` branch rule as `reachableAll`, stopping
    at exactly its empty and singleton construction bases. -/
theorem pruneCoverage_chain :
    ∀ target : Tree, RBTree target →
      ∃ terminal, PruneTerminal terminal ∧
        Nonempty (PruneChain target terminal) := by
  intro target legal
  have build : ∀ n (tree : Tree),
      tree.nodeCount = n → RBTree tree →
      ∃ terminal, PruneTerminal terminal ∧
        Nonempty (PruneChain tree terminal) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
        intro tree count treeLegal
        cases pruneCoverage tree treeLegal with
        | @redLeaf context key located blackParent =>
            let step := PruneStep.redLeaf treeLegal located
            have smaller : (context.plug .nil).nodeCount < n := by
              have decrease := step.count
              omega
            rcases ih _ smaller (context.plug .nil) rfl step.afterRB with
              ⟨terminal, terminalBase, ⟨tail⟩⟩
            exact ⟨terminal, terminalBase, ⟨.cons step tail⟩⟩
        | @deepestRed height context root leaf left right pruned
            path rightShape located blackParent =>
            let step := PruneStep.redTop path rightShape treeLegal located
            have smaller :
                (context.plug (.node .black root pruned
                  (right.recolor .red))).nodeCount < n := by
              have decrease := step.count
              omega
            rcases ih _ smaller _ rfl step.afterRB with
              ⟨terminal, terminalBase, ⟨tail⟩⟩
            exact ⟨terminal, terminalBase, ⟨.cons step tail⟩⟩
        | @allBlack height shape =>
            cases shape with
            | zero =>
                exact ⟨.nil, .empty, ⟨.refl .nil⟩⟩
            | @succ childHeight root left right leftShape rightShape =>
                cases childHeight with
                | zero =>
                    cases leftShape
                    cases rightShape
                    exact ⟨.node .black root .nil .nil,
                      .singleton root, ⟨.refl _⟩⟩
                | succ h =>
                    rcases IsE.existsBlackLeftPrune leftShape (by omega) with
                      ⟨leaf, pruned, path⟩
                    let step := PruneStep.allBlackRoot path rightShape
                      treeLegal
                    have smaller :
                        (Tree.node .black root pruned
                          (right.recolor .red)).nodeCount < n := by
                      have decrease := step.count
                      omega
                    rcases ih _ smaller _ rfl step.afterRB with
                      ⟨terminal, terminalBase, ⟨tail⟩⟩
                    exact ⟨terminal, terminalBase, ⟨.cons step tail⟩⟩
  exact build target.nodeCount target rfl legal

theorem Tree.rootKey_mem {tree : Tree} {key : Rat}
    (root : tree.rootKey = some key) : key ∈ tree.keys := by
  cases tree with
  | nil => simp [Tree.rootKey] at root
  | node color pivot left right =>
      simp only [Tree.rootKey, Option.some.injEq] at root
      subst pivot
      simp [Tree.keys]

theorem TreeOccurs.sameRoot_eq
    {whole region : Tree} {depth : Nat} {key : Rat}
    (occurs : TreeOccurs whole depth region)
    (ordered : BST whole)
    (wholeRoot : whole.rootKey = some key)
    (regionRoot : region.rootKey = some key) :
    region = whole := by
  cases occurs with
  | here => rfl
  | @left color pivot left right depth region inside =>
      have inLeft := inside.key_mem_whole
        (Tree.rootKey_mem regionRoot)
      have below := ordered.2.2.1 key inLeft
      simp only [Tree.rootKey, Option.some.injEq] at wholeRoot
      subst pivot
      grind
  | @right color pivot left right depth region inside =>
      have inRight := inside.key_mem_whole
        (Tree.rootKey_mem regionRoot)
      have above := ordered.2.2.2 key inRight
      simp only [Tree.rootKey, Option.some.injEq] at wholeRoot
      subst pivot
      grind

theorem RootedAt.unique
    {whole first second : Tree} {rootKey : Rat}
    (ordered : BST whole)
    (firstAt : RootedAt rootKey first whole)
    (secondAt : RootedAt rootKey second whole) :
    first = second := by
  rcases firstAt with ⟨firstRoot, firstDepth, firstOccurs⟩
  rcases secondAt with ⟨secondRoot, secondDepth, secondOccurs⟩
  have rootInFirst := Tree.rootKey_mem firstRoot
  have rootInSecond := Tree.rootKey_mem secondRoot
  rcases firstOccurs.comparable_of_shared_key secondOccurs ordered
      rootInFirst rootInSecond with
    ⟨depth, inside⟩ | ⟨depth, inside⟩
  · exact (inside.sameRoot_eq (firstOccurs.bst ordered)
      firstRoot secondRoot).symm
  · exact inside.sameRoot_eq (secondOccurs.bst ordered)
      secondRoot firstRoot

theorem OneLeafPruneShape.deletedLeafOccurs
    {deleted : Rat} {before after : Tree}
    (shape : OneLeafPruneShape deleted before after) :
    ∃ color depth,
      TreeOccurs before depth (.node color deleted .nil .nil) := by
  induction shape with
  | leaf color => exact ⟨color, 0, .here⟩
  | left step siblingColor ih =>
      rcases ih with ⟨color, depth, occurs⟩
      exact ⟨color, depth + 1, .left occurs⟩
  | right step siblingColor ih =>
      rcases ih with ⟨color, depth, occurs⟩
      exact ⟨color, depth + 1, .right occurs⟩

theorem OneLeafPruneShape.deleted_root_is_leaf
    {deleted : Rat} {before after region : Tree}
    (shape : OneLeafPruneShape deleted before after)
    (ordered : BST before)
    (marked : RootedAt deleted region before) :
    ∃ color, region = .node color deleted .nil .nil := by
  rcases shape.deletedLeafOccurs with ⟨color, depth, occurs⟩
  have deletedLeaf : RootedAt deleted
      (.node color deleted .nil .nil) before :=
    ⟨rfl, depth, occurs⟩
  have equal := RootedAt.unique ordered marked deletedLeaf
  exact ⟨color, equal⟩

/-- Counts exactly those prune steps whose deleted key belonged to the
    current marked region. Each constructor follows the chronological chain. -/
inductive RegionInsideCount (rootKey : Rat) :
    {before after : Tree} → PruneChain before after →
      Tree → Tree → Nat → Prop where
  | refl {tree region : Tree}
      (marked : RootedAt rootKey region tree) :
      RegionInsideCount rootKey (.refl tree) region region 0
  | outside {before middle after region nextRegion finalRegion : Tree}
      {tail : PruneChain middle after} {count : Nat}
      (step : PruneStep before middle)
      (marked : RootedAt rootKey region before)
      (nextMarked : RootedAt rootKey nextRegion middle)
      (outside : step.deleted ∉ region.keys)
      (same : region.keys = nextRegion.keys)
      (later : RegionInsideCount rootKey tail nextRegion finalRegion count) :
      RegionInsideCount rootKey (.cons step tail)
        region finalRegion count
  | inside {before middle after region nextRegion finalRegion : Tree}
      {tail : PruneChain middle after} {count : Nat}
      (step : PruneStep before middle)
      (marked : RootedAt rootKey region before)
      (nextMarked : RootedAt rootKey nextRegion middle)
      (inside : step.deleted ∈ region.keys)
      (removed : region.keys.Perm
        (step.deleted :: nextRegion.keys))
      (later : RegionInsideCount rootKey tail nextRegion finalRegion count) :
      RegionInsideCount rootKey (.cons step tail)
        region finalRegion (count + 1)

theorem RegionInsideCount.nodeCount_exact
    {rootKey : Rat} {before after initial final : Tree}
    {chain : PruneChain before after} {insideCount : Nat}
    (trace : RegionInsideCount rootKey chain initial final insideCount) :
    final.nodeCount + insideCount = initial.nodeCount := by
  induction trace with
  | refl marked => rfl
  | outside step marked nextMarked outside same later ih =>
      have lengthEq := congrArg List.length same
      rw [Tree.keys_length_eq_nodeCount,
        Tree.keys_length_eq_nodeCount] at lengthEq
      omega
  | @inside before middle after region nextRegion finalRegion tail count
      step marked nextMarked inside removed later ih =>
      have lengthEq := removed.length_eq
      simp only [List.length_cons] at lengthEq
      rw [Tree.keys_length_eq_nodeCount,
        Tree.keys_length_eq_nodeCount] at lengthEq
      omega

theorem RegionInsideCount.descends
    {rootKey : Rat} {before after initial final : Tree}
    {chain : PruneChain before after} {insideCount : Nat}
    (trace : RegionInsideCount rootKey chain initial final insideCount) :
    RegionDescends initial final := by
  induction trace with
  | refl marked => exact RegionDescends.refl _
  | outside step marked nextMarked outside same later ih =>
      have first := step.shape.tracked_regionDescends
        step.beforeRB.1.1 marked nextMarked (Or.inl same)
      exact first.trans ih
  | inside step marked nextMarked inside removed later ih =>
      have first := step.shape.tracked_regionDescends
        step.beforeRB.1.1 marked nextMarked (Or.inr removed)
      exact first.trans ih

theorem RegionInsideCount.le_chain_length
    {rootKey : Rat} {before after initial final : Tree}
    {chain : PruneChain before after} {insideCount : Nat}
    (trace : RegionInsideCount rootKey chain initial final insideCount) :
    insideCount ≤ chain.deletedKeys.length := by
  induction trace with
  | refl marked => simp [PruneChain.deletedKeys]
  | outside step marked nextMarked outside same later ih =>
      simp only [PruneChain.deletedKeys, List.length_cons]
      omega
  | inside step marked nextMarked inside removed later ih =>
      simp only [PruneChain.deletedKeys, List.length_cons]
      omega

/-- The inside-step counter enumerates distinct real deleted keys from the
    interval, rather than counting recolors or restore operations. -/
theorem RegionInsideCount.distinct_inside_keys
    {rootKey : Rat} {before after initial final : Tree}
    {chain : PruneChain before after} {insideCount : Nat}
    (trace : RegionInsideCount rootKey chain initial final insideCount) :
    ∃ insideKeys : List Rat,
      insideKeys.length = insideCount ∧
      insideKeys.Nodup ∧
      (∀ key, key ∈ insideKeys → key ∈ chain.deletedKeys) := by
  induction trace with
  | refl marked =>
      exact ⟨[], rfl, by simp, by simp⟩
  | outside step marked nextMarked outside same later ih =>
      rcases ih with ⟨insideKeys, countEq, distinct, subset⟩
      refine ⟨insideKeys, countEq, distinct, ?_⟩
      intro key member
      exact List.mem_cons_of_mem _ (subset key member)
  | @inside before middle after region nextRegion finalRegion tail count
      step marked nextMarked inside removed later ih =>
      rcases ih with ⟨insideKeys, countEq, distinct, subset⟩
      have fresh : step.deleted ∉ insideKeys := by
        intro member
        have inTail := subset step.deleted member
        have chainNoDup :=
          (PruneChain.cons step tail).deletedKeys_nodup
            step.beforeRB.1.1
        exact (List.nodup_cons.mp chainNoDup).1 inTail
      refine ⟨step.deleted :: insideKeys, by simp [countEq],
        List.nodup_cons.mpr ⟨fresh, distinct⟩, ?_⟩
      intro key member
      simp only [PruneChain.deletedKeys, List.mem_cons] at member ⊢
      rcases member with equal | inTail
      · exact Or.inl equal
      · exact Or.inr (subset key inTail)

/-- Iterate the exact one-step root tracking through an actual prune chain.
    Membership in the last tree is the root-survival premise. -/
theorem PruneChain.trackRootedAt
    {before after region : Tree} {rootKey : Rat}
    (chain : PruneChain before after)
    (marked : RootedAt rootKey region before)
    (survives : rootKey ∈ after.keys) :
    ∃ finalRegion insideCount,
      RootedAt rootKey finalRegion after ∧
      RegionDescends region finalRegion ∧
      RegionInsideCount rootKey chain region finalRegion insideCount ∧
      finalRegion.nodeCount + insideCount = region.nodeCount := by
  induction chain generalizing region with
  | refl tree =>
      exact ⟨region, 0, marked, RegionDescends.refl region,
        .refl marked, rfl⟩
  | cons step tail ih =>
      have rootInMiddle := tail.keys_subset rootKey survives
      have rootNotDeleted : rootKey ≠ step.deleted := by
        intro equal
        subst rootKey
        exact step.deleted_not_mem_after rootInMiddle
      rcases step.shape.trackRootedAt_exact step.beforeRB.1.1
          marked rootNotDeleted with
        ⟨nextRegion, nextMarked, firstDescends,
          exactKeys, sameOutside, removedInside⟩
      rcases ih nextMarked survives with
        ⟨finalRegion, laterCount, finalMarked,
          laterDescends, laterTrace, laterSize⟩
      by_cases inside : step.deleted ∈ region.keys
      · have trace : RegionInsideCount rootKey (.cons step tail)
            region finalRegion (laterCount + 1) :=
          .inside step marked nextMarked inside
            (removedInside inside) laterTrace
        exact ⟨finalRegion, laterCount + 1, finalMarked,
          firstDescends.trans laterDescends,
          trace, trace.nodeCount_exact⟩
      · have trace : RegionInsideCount rootKey (.cons step tail)
            region finalRegion laterCount :=
          .outside step marked nextMarked inside
            (sameOutside inside) laterTrace
        exact ⟨finalRegion, laterCount, finalMarked,
          firstDescends.trans laterDescends,
          trace, trace.nodeCount_exact⟩

/-- Every future same-scale overlap with the still-living charged root has
    already paid for at least one E-child's worth of internal deletions in
    the intervening prune interval. No first-overlap hypothesis is needed. -/
theorem BlackLeftPrune.sameScale_overlap_inside_payment
    {height : Nat} {left pruned right : Tree} {root leaf : Rat}
    (path : BlackLeftPrune (height + 1) left leaf pruned)
    (rightShape : IsE (height + 1) right)
    (context : Context)
    {futureWhole region redLeft redRight : Tree}
    {redRoot : Rat} {blockDepth : Nat}
    (chain : PruneChain
      (context.plug (.node .black root pruned (right.recolor .red)))
      futureWhole)
    (rootSurvives : root ∈ futureWhole.keys)
    (futureBST : BST futureWhole)
    (futureMarked : RootedAt root region futureWhole)
    (block : TreeOccurs futureWhole blockDepth
      (.node .red redRoot redLeft redRight))
    (redLeftShape : IsE (height + 1) redLeft)
    (redRightShape : IsE (height + 1) redRight)
    (shared : ∃ key, key ∈ region.keys ∧
      key ∈ (Tree.node .red redRoot redLeft redRight).keys) :
    ∃ insideCount,
      RegionInsideCount root chain
        (.node .black root pruned (right.recolor .red))
        region insideCount ∧
      2 ^ (height + 1) - 1 ≤ insideCount := by
  let initial := Tree.node .black root pruned (right.recolor .red)
  have initialOccurs : ∃ depth,
      TreeOccurs (context.plug initial) depth initial :=
    (TreeOccurs.here : TreeOccurs initial 0 initial).contextPlug context
  rcases initialOccurs with ⟨depth, occurs⟩
  have initialMarked : RootedAt root initial (context.plug initial) :=
    ⟨rfl, depth, occurs⟩
  rcases chain.trackRootedAt initialMarked rootSurvives with
    ⟨finalRegion, insideCount, finalMarked, finalDescends,
      trace, sizeEq⟩
  have sameRegion := RootedAt.unique futureBST finalMarked futureMarked
  subst region
  rcases path.future_sameScale_overlap_size_gap rightShape
      finalDescends futureBST finalMarked block
      redLeftShape redRightShape shared with
    ⟨lost, gap, payment⟩
  dsimp [initial] at sizeEq
  exact ⟨insideCount, trace, by omega⟩

/-- If the charged root itself is deleted next, its current region is a
    singleton. All other nodes of the original local region were deleted
    inside the preceding marked lifecycle interval. -/
theorem BlackLeftPrune.root_death_inside_payment
    {height : Nat} {left pruned right : Tree} {root leaf : Rat}
    (path : BlackLeftPrune (height + 1) left leaf pruned)
    (rightShape : IsE (height + 1) right)
    (context : Context)
    {beforeDeath afterDeath : Tree}
    (chain : PruneChain
      (context.plug (.node .black root pruned (right.recolor .red)))
      beforeDeath)
    (death : PruneStep beforeDeath afterDeath)
    (deathKey : death.deleted = root) :
    ∃ regionBefore insideCount,
      RootedAt root regionBefore beforeDeath ∧
      RegionInsideCount root chain
        (.node .black root pruned (right.recolor .red))
        regionBefore insideCount ∧
      (∃ color, regionBefore = .node color root .nil .nil) ∧
      insideCount = 2 ^ (height + 2) - 3 ∧
      2 ^ (height + 1) - 1 ≤ insideCount := by
  let initial := Tree.node .black root pruned (right.recolor .red)
  rcases (TreeOccurs.here : TreeOccurs initial 0 initial).contextPlug
      context with ⟨depth, initialOccurs⟩
  have initialMarked : RootedAt root initial (context.plug initial) :=
    ⟨rfl, depth, initialOccurs⟩
  have rootInBefore : root ∈ beforeDeath.keys := by
    rw [← deathKey]
    exact death.deleted_mem_before
  rcases chain.trackRootedAt initialMarked rootInBefore with
    ⟨regionBefore, insideCount, beforeMarked, descends,
      trace, sizeEq⟩
  have markedAtDeleted : RootedAt death.deleted regionBefore beforeDeath := by
    simpa only [deathKey] using beforeMarked
  rcases death.shape.deleted_root_is_leaf death.beforeRB.1.1
      markedAtDeleted with ⟨color, leafEq⟩
  have leafEqRoot : regionBefore = .node color root .nil .nil := by
    simpa only [deathKey] using leafEq
  have one : regionBefore.nodeCount = 1 := by
    rw [leafEqRoot]
    rfl
  have initialSize := path.smallerLocal_nodeCount_exact
    (root := root) rightShape
  dsimp [initial] at sizeEq
  have powerPositive : 0 < 2 ^ height := Nat.pow_pos (by decide)
  have powerOne : 2 ^ (height + 1) = 2 * 2 ^ height := by
    rw [Nat.pow_succ]
    omega
  have powerTwo : 2 ^ (height + 2) =
      2 * 2 ^ (height + 1) := by
    rw [Nat.pow_succ]
    omega
  have childBound : 1 ≤ 2 ^ (height + 1) - 1 := by omega
  have account : 1 + insideCount =
      (2 ^ (height + 2) - 1) - 1 := by
    omega
  have payment := sameScale_child_size_gap height 1 insideCount
    childBound account
  refine ⟨regionBefore, insideCount, beforeMarked, trace,
    ⟨color, leafEqRoot⟩, ?_, payment⟩
  omega

end RedBlackRat.Construction
