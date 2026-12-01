import RedBlackRat.Construction.PruneRestoreSpec

namespace RedBlackRat.Construction

open RedBlackRat
open RedBlackRat.CLRS

/-- Literal occurrence at a given depth; the focus is the original subtree,
    so no shape quotient or key renaming is involved. -/
inductive TreeOccurs : Tree → Nat → Tree → Prop where
  | here {tree} : TreeOccurs tree 0 tree
  | left {color key left right depth focus}
      (inside : TreeOccurs left depth focus) :
      TreeOccurs (.node color key left right) (depth + 1) focus
  | right {color key left right depth focus}
      (inside : TreeOccurs right depth focus) :
      TreeOccurs (.node color key left right) (depth + 1) focus

def AllBlack : Tree → Prop
  | .nil => True
  | .node color _ left right =>
      color = .black ∧ AllBlack left ∧ AllBlack right

theorem IsE.allBlack {height : Nat} {tree : Tree}
    (shape : IsE height tree) : AllBlack tree := by
  induction shape with
  | zero => trivial
  | succ _ _ leftIH rightIH => exact ⟨rfl, leftIH, rightIH⟩

theorem TreeOccurs.allBlack {tree focus : Tree} {depth : Nat}
    (occurs : TreeOccurs tree depth focus) :
    AllBlack tree → AllBlack focus := by
  induction occurs with
  | here => intro black; exact black
  | left inside ih => intro black; exact ih black.2.1
  | right inside ih => intro black; exact ih black.2.2

theorem AllBlack.no_red_occurs
    {tree : Tree} {depth : Nat} {key : Rat} {left right : Tree}
    (black : AllBlack tree)
    (occurs : TreeOccurs tree depth (.node .red key left right)) : False := by
  have redBlack := occurs.allBlack black
  simp [AllBlack] at redBlack

theorem IsE.height_unique {first second : Nat} {tree : Tree}
    (firstShape : IsE first tree) (secondShape : IsE second tree) :
    first = second :=
  BlackHeight.unique firstShape.blackHeight secondShape.blackHeight

/-- An E-tree has no red descendants.  Recoloring its root red can expose
    only that root as a red-top block, at its exact child height. -/
theorem IsE.recolorRed_redTop_height_eq
    {height : Nat} {tree : Tree} (shape : IsE height tree)
    {depth k : Nat} {key : Rat} {left right : Tree}
    (occurs : TreeOccurs (tree.recolor .red) depth
      (.node .red key left right))
    (leftShape : IsE (k + 1) left) : k + 2 = height := by
  cases shape with
  | zero => cases occurs
  | @succ childHeight root first second firstShape secondShape =>
      change TreeOccurs (.node .red root first second) depth
        (.node .red key left right) at occurs
      cases occurs with
      | here =>
          have equal := IsE.height_unique leftShape firstShape
          omega
      | left inside =>
          exact False.elim
            ((IsE.allBlack firstShape).no_red_occurs inside)
      | right inside =>
          exact False.elim
            ((IsE.allBlack secondShape).no_red_occurs inside)

/-- Red-top blocks generated inside the pruned left subtree are two
    successor levels below the original perfect black subtree. -/
theorem BlackLeftPrune.pruned_redTop_scale
    {height : Nat} {original pruned : Tree} {leaf : Rat}
    (path : BlackLeftPrune height original leaf pruned)
    {depth k : Nat} {key : Rat} {left right : Tree}
    (occurs : TreeOccurs pruned depth (.node .red key left right))
    (leftShape : IsE (k + 1) left) : k + 2 < height := by
  induction path generalizing depth k key left right with
  | leaf => cases occurs
  | @grow childHeight root leaf originalLeft originalRight prunedLeft
      leftPrune rightShape ih =>
      change TreeOccurs
        (.node .black root prunedLeft (originalRight.recolor .red))
        depth (.node .red key left right) at occurs
      cases occurs with
      | left inside =>
          have smaller := ih inside leftShape
          omega
      | right inside =>
          have smaller := IsE.recolorRed_redTop_height_eq rightShape inside leftShape
          omega

theorem BlackHeight.isE_of_allBlack
    {tree : Tree} {height : Nat}
    (balanced : BlackHeight tree height) (allBlack : AllBlack tree) :
    IsE height tree := by
  induction balanced with
  | nil => exact .zero
  | red leftHeight rightHeight leftIH rightIH =>
      exact False.elim (by simpa [AllBlack] using allBlack.1)
  | black leftHeight rightHeight leftIH rightIH =>
      exact .succ (leftIH allBlack.2.1) (rightIH allBlack.2.2)

/-- A left-child localization, symmetric to the existing `rightChild`. -/
theorem Cursor.FitsAt.leftChild
    {outer : Cursor} {interval : KeyInterval}
    {color : Color} {parentKey : Rat} {left right : Tree}
    (localized : Cursor.FitsAt outer interval
      (.node color parentKey left right))
    (ordered : BST (.node color parentKey left right)) :
    Cursor.FitsAt (Frame.left color parentKey right :: outer)
      (interval.leftOf parentKey) left := by
  have wholeFits := localized.focusFits
  have pivotFits : interval.Contains parentKey :=
    wholeFits parentKey (by simp [Tree.keys])
  have leftFits : Fits (interval.leftOf parentKey) left := by
    intro child member
    have inWhole := wholeFits child (by simp [Tree.keys, member])
    exact ⟨inWhole.1, ordered.2.2.1 child member⟩
  have rightFits : Fits (interval.rightOf parentKey) right := by
    intro child member
    have inWhole := wholeFits child (by simp [Tree.keys, member])
    exact ⟨ordered.2.2.2 child member, inWhole.2⟩
  exact .left pivotFits leftFits rightFits localized

theorem TreeOccurs.locate
    {tree focus whole : Tree} {depth : Nat} {context : Context}
    (occurs : TreeOccurs tree depth focus)
    (located : context.Locates whole tree) (ordered : BST tree) :
    ∃ inner : Context, inner.Locates whole focus := by
  induction occurs generalizing whole context with
  | here => exact ⟨context, located⟩
  | @left color key left right depth focus inside ih =>
      let inner : Context :=
        ⟨Frame.left color key right :: context.cursor,
          context.interval.leftOf key⟩
      have childLocated : inner.Locates whole left := by
        refine ⟨?_, Cursor.FitsAt.leftChild located.2 ordered⟩
        simpa [inner, Context.plug, Cursor.plug, Frame.plug, Frame.left]
          using located.1
      exact ih childLocated ordered.1
  | @right color key left right depth focus inside ih =>
      let inner : Context :=
        ⟨Frame.right color key left :: context.cursor,
          context.interval.rightOf key⟩
      have childLocated : inner.Locates whole right := by
        refine ⟨?_, Cursor.FitsAt.rightChild located.2 ordered⟩
        simpa [inner, Context.plug, Cursor.plug, Frame.plug, Frame.right]
          using located.1
      exact ih childLocated ordered.2.1

theorem TreeOccurs.compose
    {tree middle focus : Tree} {outerDepth innerDepth : Nat}
    (outer : TreeOccurs tree outerDepth middle)
    (inner : TreeOccurs middle innerDepth focus) :
    TreeOccurs tree (outerDepth + innerDepth) focus := by
  induction outer with
  | here => simpa using inner
  | left _ ih =>
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
        using TreeOccurs.left (ih inner)
  | right _ ih =>
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
        using TreeOccurs.right (ih inner)

theorem TreeOccurs.nodeCount_le
    {whole focus : Tree} {depth : Nat}
    (occurs : TreeOccurs whole depth focus) :
    focus.nodeCount ≤ whole.nodeCount := by
  induction occurs with
  | here => exact Nat.le_refl _
  | left inside ih => simp only [Tree.nodeCount]; omega
  | right inside ih => simp only [Tree.nodeCount]; omega

theorem TreeOccurs.key_mem_whole
    {whole focus : Tree} {depth : Nat}
    (occurs : TreeOccurs whole depth focus)
    {key : Rat} (member : key ∈ focus.keys) : key ∈ whole.keys := by
  induction occurs with
  | here => exact member
  | left inside ih =>
      simp only [Tree.keys, List.mem_cons, List.mem_append]
      exact Or.inr (Or.inl (ih member))
  | right inside ih =>
      simp only [Tree.keys, List.mem_cons, List.mem_append]
      exact Or.inr (Or.inr (ih member))

/-- Rooted occurrences in a BST are nested or have disjoint key sets.
    This uses literal subtree paths; no interval approximation is needed. -/
theorem TreeOccurs.laminar_or_keysDisjoint
    {whole first : Tree} {firstDepth : Nat}
    (firstOccurs : TreeOccurs whole firstDepth first) :
    ∀ {second : Tree} {secondDepth : Nat},
      TreeOccurs whole secondDepth second → BST whole →
      (∃ depth, TreeOccurs first depth second) ∨
        (∃ depth, TreeOccurs second depth first) ∨
        KeysDisjoint first.keys second.keys := by
  induction firstOccurs with
  | here =>
      intro second secondDepth secondOccurs ordered
      exact Or.inl ⟨secondDepth, secondOccurs⟩
  | @left color pivot left right depth first inside ih =>
      intro second secondDepth secondOccurs ordered
      cases secondOccurs with
      | here => exact Or.inr (Or.inl ⟨depth + 1, TreeOccurs.left inside⟩)
      | left other => exact ih other ordered.1
      | right other =>
          right
          right
          intro shared firstMember secondMember
          have inLeft := inside.key_mem_whole firstMember
          have inRight := other.key_mem_whole secondMember
          have below := ordered.2.2.1 shared inLeft
          have above := ordered.2.2.2 shared inRight
          grind
  | @right color pivot left right depth first inside ih =>
      intro second secondDepth secondOccurs ordered
      cases secondOccurs with
      | here => exact Or.inr (Or.inl ⟨depth + 1, TreeOccurs.right inside⟩)
      | left other =>
          right
          right
          intro shared firstMember secondMember
          have inRight := inside.key_mem_whole firstMember
          have inLeft := other.key_mem_whole secondMember
          have below := ordered.2.2.1 shared inLeft
          have above := ordered.2.2.2 shared inRight
          grind
      | right other => exact ih other ordered.2.1

theorem TreeOccurs.comparable_of_shared_key
    {whole first second : Tree} {firstDepth secondDepth : Nat}
    (firstOccurs : TreeOccurs whole firstDepth first)
    (secondOccurs : TreeOccurs whole secondDepth second)
    (ordered : BST whole) {key : Rat}
    (inFirst : key ∈ first.keys) (inSecond : key ∈ second.keys) :
    (∃ depth, TreeOccurs first depth second) ∨
      (∃ depth, TreeOccurs second depth first) := by
  rcases firstOccurs.laminar_or_keysDisjoint secondOccurs ordered with
    inside | contains | disjoint
  · exact Or.inl inside
  · exact Or.inr contains
  · exact False.elim (disjoint key inFirst inSecond)

theorem TreeOccurs.framePlug
    {focus subtree : Tree} {depth : Nat}
    (occurs : TreeOccurs focus depth subtree) (frame : Frame) :
    TreeOccurs (frame.plug focus) (depth + 1) subtree := by
  cases frame with
  | mk side color key sibling =>
      cases side with
      | left => exact TreeOccurs.left occurs
      | right => exact TreeOccurs.right occurs

theorem TreeOccurs.cursorPlug
    {focus subtree : Tree} {depth : Nat}
    (occurs : TreeOccurs focus depth subtree) (cursor : Cursor) :
    ∃ wholeDepth, TreeOccurs (cursor.plug focus) wholeDepth subtree := by
  induction cursor generalizing focus depth with
  | nil => exact ⟨depth, occurs⟩
  | cons frame outer ih =>
      exact ih (occurs.framePlug frame)

theorem TreeOccurs.contextPlug
    {focus subtree : Tree} {depth : Nat}
    (occurs : TreeOccurs focus depth subtree) (context : Context) :
    ∃ wholeDepth, TreeOccurs (context.plug focus) wholeDepth subtree := by
  exact occurs.cursorPlug context.cursor

/-- The last right sibling on the prune path becomes a red leaf.  A
    recursive grow case carries that leaf unchanged inside its left child. -/
theorem BlackLeftPrune.with_sibling_has_redLeaf
    {height : Nat} {original pruned : Tree} {leaf : Rat}
    (path : BlackLeftPrune height original leaf pruned) :
    ∀ {root : Rat} {right : Tree}, IsE height right →
      ∃ key depth, TreeOccurs
        (.node .black root pruned (right.recolor .red)) depth
        (.node .red key .nil .nil) := by
  induction path with
  | leaf leaf =>
      intro root right rightShape
      cases rightShape with
      | succ leftShape rightShape =>
          cases leftShape
          cases rightShape
          exact ⟨_, 1, TreeOccurs.right TreeOccurs.here⟩
  | @grow childHeight root leaf left right prunedLeft
      leftPrune rightShape ih =>
      intro outerRoot outerRight outerShape
      rcases ih (root := root) rightShape with ⟨key, depth, inside⟩
      exact ⟨key, depth + 1, TreeOccurs.left inside⟩

/-- The shape needed at a redTop focus, without a choice of surrounding
    context or any assumption about the rest of the tree. -/
def RedTopBlock (height : Nat) (tree : Tree) : Prop :=
  ∃ depth key left right,
    TreeOccurs tree depth (.node .red key left right) ∧
      IsE (height + 1) left ∧ IsE (height + 1) right

/-- The focus of every scale-`height` red-top block has the charged size. -/
theorem redTopBlock_focus_nodeCount
    {height : Nat} {left right : Tree} {root : Rat}
    (leftShape : IsE (height + 1) left)
    (rightShape : IsE (height + 1) right) :
    (Tree.node .red root left right).nodeCount =
      2 ^ (height + 2) - 1 := by
  simpa only [Tree.nodeCount] using
    (IsE.succ (key := root) leftShape rightShape).nodeCount

/-- The charged focus has this size whether its original root is red or
    black.  The former is the redTop case; the latter is allBlackRoot. -/
theorem BlackLeftPrune.chargedLocal_nodeCount
    {height : Nat} {left pruned right : Tree} {root leaf : Rat}
    (path : BlackLeftPrune (height + 1) left leaf pruned)
    (rightShape : IsE (height + 1) right) (color : Color) :
    (Tree.node color root left right).nodeCount =
      2 ^ (height + 2) - 1 := by
  cases color <;>
    simpa only [Tree.nodeCount] using
      path.redTop_local_nodeCount (root := root) rightShape

/-- One genuine leaf is absent from the literal local result. -/
theorem BlackLeftPrune.smallerLocal_nodeCount_add_one
    {height : Nat} {left pruned right : Tree} {root leaf : Rat}
    (path : BlackLeftPrune (height + 1) left leaf pruned)
    (rightShape : IsE (height + 1) right) :
    (Tree.node .black root pruned (right.recolor .red)).nodeCount + 1 =
      2 ^ (height + 2) - 1 := by
  have original :=
    path.chargedLocal_nodeCount (root := root) rightShape .black
  have removed := path.count
  have recolored : (right.recolor .red).nodeCount = right.nodeCount := by
    cases right <;> rfl
  simp only [Tree.nodeCount] at original ⊢
  rw [recolored]
  omega

theorem BlackLeftPrune.smallerLocal_nodeCount_exact
    {height : Nat} {left pruned right : Tree} {root leaf : Rat}
    (path : BlackLeftPrune (height + 1) left leaf pruned)
    (rightShape : IsE (height + 1) right) :
    (Tree.node .black root pruned (right.recolor .red)).nodeCount =
      (2 ^ (height + 2) - 1) - 1 := by
  have count := path.smallerLocal_nodeCount_add_one
    (root := root) rightShape
  omega

/-- Both complex prune branches have this same literal modified local tree.
    All red-top blocks inside it have strictly smaller E-child parameter. -/
theorem BlackLeftPrune.smallerLocal_redTop_scale_lt
    {height : Nat} {left pruned right : Tree} {root leaf : Rat}
    (path : BlackLeftPrune (height + 1) left leaf pruned)
    (rightShape : IsE (height + 1) right)
    {laterHeight : Nat}
    (later : RedTopBlock laterHeight
      (.node .black root pruned (right.recolor .red))) :
    laterHeight < height := by
  rcases later with ⟨depth, key, redLeft, redRight, occurs, leftShape, _⟩
  cases occurs with
  | left inside =>
      have smaller :=
        BlackLeftPrune.pruned_redTop_scale path inside leftShape
      omega
  | right inside =>
      have smaller :=
        IsE.recolorRed_redTop_height_eq rightShape inside leftShape
      omega

theorem BlackLeftPrune.smallerLocal_no_same_or_larger_redTop
    {height : Nat} {left pruned right : Tree} {root leaf : Rat}
    (path : BlackLeftPrune (height + 1) left leaf pruned)
    (rightShape : IsE (height + 1) right) :
    ¬ ∃ laterHeight, height ≤ laterHeight ∧
      RedTopBlock laterHeight
        (.node .black root pruned (right.recolor .red)) := by
  rintro ⟨laterHeight, large, later⟩
  have smaller := path.smallerLocal_redTop_scale_lt rightShape later
  omega

/-- A same-scale redTop root cannot strictly contain the modified local
    tree: either E-child is smaller than that tree, including when h = 0. -/
theorem BlackLeftPrune.smallerLocal_not_inside_sameScale_redTop
    {height : Nat} {left pruned right : Tree} {root leaf : Rat}
    (path : BlackLeftPrune (height + 1) left leaf pruned)
    (rightShape : IsE (height + 1) right)
    {redRoot : Rat} {redLeft redRight : Tree} {depth : Nat}
    (redLeftShape : IsE (height + 1) redLeft)
    (redRightShape : IsE (height + 1) redRight) :
    ¬ TreeOccurs (.node .red redRoot redLeft redRight) depth
      (.node .black root pruned (right.recolor .red)) := by
  intro occurs
  have localSize := path.smallerLocal_nodeCount_add_one
    (root := root) rightShape
  have leftSize := redLeftShape.nodeCount
  have rightSize := redRightShape.nodeCount
  have powerPositive : 0 < 2 ^ height := Nat.pow_pos (by decide)
  have powerOne : 2 ^ (height + 1) = 2 * 2 ^ height := by
    rw [Nat.pow_succ]
    omega
  have powerTwo : 2 ^ (height + 2) =
      2 * 2 ^ (height + 1) := by
    rw [Nat.pow_succ]
    omega
  cases occurs with
  | left inside =>
      have insideSize := inside.nodeCount_le
      omega
  | right inside =>
      have insideSize := inside.nodeCount_le
      omega

/-- Immediately after a complex prune, any same-scale redTop focus elsewhere
    in the BST has no surviving key from the modified local tree. -/
theorem BlackLeftPrune.immediate_sameScale_keysDisjoint
    {height : Nat} {left pruned right : Tree} {root leaf : Rat}
    (path : BlackLeftPrune (height + 1) left leaf pruned)
    (rightShape : IsE (height + 1) right) (context : Context)
    (ordered : BST
      (context.plug (.node .black root pruned (right.recolor .red))))
    {depth : Nat} {redRoot : Rat} {redLeft redRight : Tree}
    (later : TreeOccurs
      (context.plug (.node .black root pruned (right.recolor .red)))
      depth (.node .red redRoot redLeft redRight))
    (redLeftShape : IsE (height + 1) redLeft)
    (redRightShape : IsE (height + 1) redRight) :
    KeysDisjoint
      (Tree.node .black root pruned (right.recolor .red)).keys
      (Tree.node .red redRoot redLeft redRight).keys := by
  let smallerLocal := Tree.node .black root pruned (right.recolor .red)
  have localHere : TreeOccurs smallerLocal 0 smallerLocal := .here
  rcases localHere.contextPlug context with ⟨localDepth, localOccurs⟩
  rcases localOccurs.laminar_or_keysDisjoint later ordered with
    ⟨insideDepth, inside⟩ | ⟨ancestorDepth, ancestor⟩ | disjoint
  · have block : RedTopBlock height smallerLocal :=
      ⟨insideDepth, redRoot, redLeft, redRight,
        inside, redLeftShape, redRightShape⟩
    exact False.elim
      ((path.smallerLocal_no_same_or_larger_redTop rightShape)
        ⟨height, Nat.le_refl height, block⟩)
  · exact False.elim
      ((path.smallerLocal_not_inside_sameScale_redTop rightShape
        redLeftShape redRightShape) ancestor)
  · exact disjoint

theorem BlackLeftPrune.allBlackRoot_smaller_no_sameScale_redTop
    {height : Nat} {left pruned right : Tree} {root leaf : Rat}
    (path : BlackLeftPrune (height + 1) left leaf pruned)
    (rightShape : IsE (height + 1) right) :
    ¬ RedTopBlock height
      (.node .black root pruned (right.recolor .red)) := by
  intro block
  have impossible := path.smallerLocal_redTop_scale_lt rightShape block
  omega

theorem BlackLeftPrune.redTop_immediate_sameScale_keysDisjoint
    {height : Nat} {left pruned right target : Tree}
    {root leaf : Rat} {context : Context}
    (path : BlackLeftPrune (height + 1) left leaf pruned)
    (rightShape : IsE (height + 1) right)
    (legal : RBTree target)
    (located : context.Locates target (.node .red root left right))
    {depth : Nat} {redRoot : Rat} {redLeft redRight : Tree}
    (later : TreeOccurs
      (context.plug (.node .black root pruned (right.recolor .red)))
      depth (.node .red redRoot redLeft redRight))
    (redLeftShape : IsE (height + 1) redLeft)
    (redRightShape : IsE (height + 1) redRight) :
    KeysDisjoint
      (Tree.node .black root pruned (right.recolor .red)).keys
      (Tree.node .red redRoot redLeft redRight).keys := by
  have parent := locatedRed_hasBlackParent legal located
  have smallerRB :=
    (path.deleteBelowRed_correct rightShape legal located parent).1
  exact path.immediate_sameScale_keysDisjoint rightShape context
    smallerRB.1.1 later redLeftShape redRightShape

def redDepths : Tree → List Nat
  | .nil => []
  | .node color _ left right =>
      (if color = .red then [0] else []) ++
        (redDepths left).map Nat.succ ++
        (redDepths right).map Nat.succ

theorem TreeOccurs.redDepth_mem
    {tree focus : Tree} {depth : Nat}
    (occurs : TreeOccurs tree depth focus)
    (atRoot : 0 ∈ redDepths focus) :
    depth ∈ redDepths tree := by
  induction occurs with
  | here => exact atRoot
  | left inside ih =>
      simp only [redDepths, List.mem_append, List.mem_map]
      exact Or.inl (Or.inr ⟨_, ih atRoot, rfl⟩)
  | right inside ih =>
      simp only [redDepths, List.mem_append, List.mem_map]
      exact Or.inr ⟨_, ih atRoot, rfl⟩

theorem redDepths_mem_occurs
    {tree : Tree} {depth : Nat} (member : depth ∈ redDepths tree) :
    ∃ key left right, TreeOccurs tree depth (.node .red key left right) := by
  induction tree generalizing depth with
  | nil => simp [redDepths] at member
  | node color key left right leftIH rightIH =>
      change depth ∈
        ((if color = .red then [0] else []) ++
          (redDepths left).map Nat.succ) ++
          (redDepths right).map Nat.succ at member
      rw [List.mem_append, List.mem_append] at member
      rcases member with (atRoot | inLeft) | inRight
      · cases color with
        | black => simp at atRoot
        | red =>
            simp at atRoot
            cases atRoot
            exact ⟨key, left, right, .here⟩
      · rcases List.mem_map.mp inLeft with ⟨childDepth, childMem, equal⟩
        rcases leftIH childMem with ⟨redKey, redLeft, redRight, redOcc⟩
        cases equal
        exact ⟨redKey, redLeft, redRight, .left redOcc⟩
      · rcases List.mem_map.mp inRight with ⟨childDepth, childMem, equal⟩
        rcases rightIH childMem with ⟨redKey, redLeft, redRight, redOcc⟩
        cases equal
        exact ⟨redKey, redLeft, redRight, .right redOcc⟩

theorem allBlack_of_no_red
    {tree : Tree}
    (none : ∀ depth key left right,
      ¬ TreeOccurs tree depth (.node .red key left right)) :
    AllBlack tree := by
  induction tree with
  | nil => trivial
  | node color key left right leftIH rightIH =>
      cases color with
      | red => exact False.elim (none 0 key left right .here)
      | black =>
          exact ⟨rfl,
            leftIH (fun d k l r occ => none (d + 1) k l r (.left occ)),
            rightIH (fun d k l r occ => none (d + 1) k l r (.right occ))⟩

/-- The finite list of red-node depths has a largest member, witnessed by
    the literal node at that depth. -/
theorem exists_deepest_red
    {tree : Tree}
    (some : ∃ depth key left right,
      TreeOccurs tree depth (.node .red key left right)) :
    ∃ depth key left right,
      TreeOccurs tree depth (.node .red key left right) ∧
      ∀ other key' left' right',
        TreeOccurs tree other (.node .red key' left' right') →
        other ≤ depth := by
  rcases some with ⟨initialDepth, initialKey, initialLeft,
    initialRight, initial⟩
  have initialMem : initialDepth ∈ redDepths tree :=
    initial.redDepth_mem (by simp [redDepths])
  have nonempty : redDepths tree ≠ [] := List.ne_nil_of_mem initialMem
  let depth := (redDepths tree).max nonempty
  have chosenMem : depth ∈ redDepths tree := List.max_mem nonempty
  rcases redDepths_mem_occurs chosenMem with
    ⟨key, left, right, chosen⟩
  refine ⟨depth, key, left, right, chosen, ?_⟩
  intro other key' left' right' occurrence
  have otherMem : other ∈ redDepths tree :=
    occurrence.redDepth_mem (by simp [redDepths])
  simpa [depth] using List.le_max_of_mem otherMem

theorem deepest_red_children_allBlack
    {tree left right : Tree} {depth : Nat} {key : Rat}
    (chosen : TreeOccurs tree depth (.node .red key left right))
    (greatest : ∀ other key' left' right',
      TreeOccurs tree other (.node .red key' left' right') →
      other ≤ depth) :
    AllBlack left ∧ AllBlack right := by
  constructor
  · apply allBlack_of_no_red
    intro other redKey redLeft redRight occurrence
    have descendant : TreeOccurs tree (depth + (other + 1))
        (.node .red redKey redLeft redRight) := by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
        using chosen.compose (TreeOccurs.left occurrence)
    have bound := greatest _ _ _ _ descendant
    omega
  · apply allBlack_of_no_red
    intro other redKey redLeft redRight occurrence
    have descendant : TreeOccurs tree (depth + (other + 1))
        (.node .red redKey redLeft redRight) := by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
        using chosen.compose (TreeOccurs.right occurrence)
    have bound := greatest _ _ _ _ descendant
    omega

/-- Each branch carries the literal inputs of an already-proved local
    prune/restore theorem.  The all-black branch also includes NIL and the
    one-node base case; `IsE.large_root_inputs` extracts the non-base case. -/
inductive PruneCoverage (target : Tree) : Prop where
  | redLeaf {context : Context} {key : Rat}
      (located : context.Locates target (.node .red key .nil .nil))
      (blackParent : HasBlackParentContext context) :
      PruneCoverage target
  | deepestRed {height : Nat} {context : Context}
      {root leaf : Rat} {left right pruned : Tree}
      (path : BlackLeftPrune (height + 1) left leaf pruned)
      (rightShape : IsE (height + 1) right)
      (located : context.Locates target (.node .red root left right))
      (blackParent : HasBlackParentContext context) :
      PruneCoverage target
  | allBlack {height : Nat} (shape : IsE height target) :
      PruneCoverage target

/-- The red-top deletion has the same local result as the structural prune;
    embedding that result in its unchanged context preserves the red leaf. -/
theorem BlackLeftPrune.redTop_smaller_has_redLeaf
    {height : Nat} {left pruned right : Tree} {root leaf : Rat}
    (path : BlackLeftPrune (height + 1) left leaf pruned)
    (rightShape : IsE (height + 1) right) (context : Context) :
    ∃ key depth, TreeOccurs
      (context.plug (.node .black root pruned (right.recolor .red)))
      depth (.node .red key .nil .nil) := by
  rcases path.with_sibling_has_redLeaf (root := root) rightShape with
    ⟨key, depth, localOcc⟩
  rcases localOcc.contextPlug context with ⟨wholeDepth, whole⟩
  exact ⟨key, wholeDepth, whole⟩

theorem BlackLeftPrune.allBlackRoot_smaller_has_redLeaf
    {height : Nat} {left pruned right : Tree} {root leaf : Rat}
    (path : BlackLeftPrune (height + 1) left leaf pruned)
    (rightShape : IsE (height + 1) right) :
    ∃ key depth, TreeOccurs
      (.node .black root pruned (right.recolor .red)) depth
      (.node .red key .nil .nil) :=
  path.with_sibling_has_redLeaf (root := root) rightShape

/-- Exactly the premises of `PruneCoverage.redLeaf`, obtained from a
    literal red-leaf occurrence in a legal whole tree. -/
theorem redLeafCoverage_of_occurs
    {tree : Tree} {depth : Nat} {key : Rat}
    (legal : RBTree tree)
    (occurs : TreeOccurs tree depth (.node .red key .nil .nil)) :
    ∃ context : Context,
      context.Locates tree (.node .red key .nil .nil) ∧
      HasBlackParentContext context := by
  let rootContext : Context := ⟨[], .unbounded⟩
  have rootLocated : rootContext.Locates tree tree :=
    ⟨rfl, .root (Fits.unbounded tree)⟩
  rcases occurs.locate rootLocated legal.1.1 with ⟨context, located⟩
  exact ⟨context, located, locatedRed_hasBlackParent legal located⟩

theorem BlackLeftPrune.redTop_smaller_redLeafCoverage
    {height : Nat} {left pruned right target : Tree}
    {root leaf : Rat} {context : Context}
    (path : BlackLeftPrune (height + 1) left leaf pruned)
    (rightShape : IsE (height + 1) right)
    (legal : RBTree target)
    (located : context.Locates target (.node .red root left right)) :
    ∃ (inner : Context) (key : Rat),
      inner.Locates
        (context.plug (.node .black root pruned (right.recolor .red)))
        (.node .red key .nil .nil) ∧
      HasBlackParentContext inner := by
  have parent := locatedRed_hasBlackParent legal located
  have smallerRB :=
    (path.deleteBelowRed_correct rightShape legal located parent).1
  rcases path.redTop_smaller_has_redLeaf rightShape context with
    ⟨key, depth, occurs⟩
  rcases redLeafCoverage_of_occurs smallerRB occurs with
    ⟨inner, innerLocated, innerParent⟩
  exact ⟨inner, key, innerLocated, innerParent⟩

theorem BlackLeftPrune.allBlackRoot_smaller_redLeafCoverage
    {height : Nat} {left pruned right : Tree} {root leaf : Rat}
    (path : BlackLeftPrune (height + 1) left leaf pruned)
    (rightShape : IsE (height + 1) right)
    (legal : RBTree (.node .black root left right)) :
    ∃ (inner : Context) (key : Rat),
      inner.Locates
        (.node .black root pruned (right.recolor .red))
        (.node .red key .nil .nil) ∧
      HasBlackParentContext inner := by
  have wholePath : BlackLeftPrune (height + 2)
      (.node .black root left right) leaf
      (.node .black root pruned (right.recolor .red)) :=
    .grow path rightShape
  have smallerRB := wholePath.prunedRBAtRoot legal.1.1
  rcases path.allBlackRoot_smaller_has_redLeaf rightShape with
    ⟨key, depth, occurs⟩
  rcases redLeafCoverage_of_occurs smallerRB occurs with
    ⟨inner, innerLocated, innerParent⟩
  exact ⟨inner, key, innerLocated, innerParent⟩

theorem IsE.large_root_inputs
    {height : Nat} {target : Tree}
    (shape : IsE height target)
    (large : 1 < target.nodeCount) :
    ∃ h root left right leaf pruned,
      target = .node .black root left right ∧
      BlackLeftPrune (h + 1) left leaf pruned ∧
      IsE (h + 1) right := by
  cases shape with
  | zero => simp [Tree.nodeCount] at large
  | @succ h root left right leftShape rightShape =>
      cases h with
      | zero =>
          cases leftShape
          cases rightShape
          simp [Tree.nodeCount] at large
      | succ smaller =>
          rcases IsE.existsBlackLeftPrune leftShape (by omega) with
            ⟨leaf, pruned, path⟩
          exact ⟨smaller, root, left, right, leaf, pruned,
            rfl, path, rightShape⟩

/-- Coverage of the final induction's three local cases, without performing
    that induction or changing any of its genuine operation constructions. -/
theorem pruneCoverage (target : Tree) (legal : RBTree target) :
    PruneCoverage target := by
  classical
  by_cases hasLeaf : ∃ (context : Context) (key : Rat),
      context.Locates target (.node .red key .nil .nil)
  · rcases hasLeaf with ⟨context, key, located⟩
    exact .redLeaf located (locatedRed_hasBlackParent legal located)
  by_cases hasRed : ∃ depth key left right,
      TreeOccurs target depth (.node .red key left right)
  · rcases exists_deepest_red hasRed with
      ⟨depth, key, left, right, chosen, greatest⟩
    let rootContext : Context := ⟨[], .unbounded⟩
    have rootLocated : rootContext.Locates target target :=
      ⟨rfl, .root (Fits.unbounded target)⟩
    rcases chosen.locate rootLocated legal.1.1 with
      ⟨context, located⟩
    have childBlack := deepest_red_children_allBlack chosen greatest
    obtain ⟨_, _, ⟨height, balanced⟩⟩ :=
      Context.Locates.localRB located legal
    cases balanced with
    | red leftHeight rightHeight =>
        have leftShape :=
          BlackHeight.isE_of_allBlack leftHeight childBlack.1
        have rightShape :=
          BlackHeight.isE_of_allBlack rightHeight childBlack.2
        cases height with
        | zero =>
            cases leftShape
            cases rightShape
            exact False.elim (hasLeaf ⟨context, key, located⟩)
        | succ smaller =>
            rcases IsE.existsBlackLeftPrune leftShape (by omega) with
              ⟨leaf, pruned, path⟩
            exact .deepestRed path rightShape located
              (locatedRed_hasBlackParent legal located)
  · have noRed : ∀ depth key left right,
        ¬ TreeOccurs target depth (.node .red key left right) := by
      intro depth key left right occurrence
      exact hasRed ⟨depth, key, left, right, occurrence⟩
    have allBlack := allBlack_of_no_red noRed
    rcases legal.1.2.2 with ⟨height, balanced⟩
    exact .allBlack (BlackHeight.isE_of_allBlack balanced allBlack)

/-- A current rooted subtree identified by its root key.  The color and
    descendants belong to the current state, not to the identity. -/
def RootedAt (rootKey : Rat) (region whole : Tree) : Prop :=
  region.rootKey = some rootKey ∧
    ∃ depth, TreeOccurs whole depth region

theorem Tree.recolor_rootKey (tree : Tree) (color : Color) :
    (tree.recolor color).rootKey = tree.rootKey := by
  cases tree <;> rfl

theorem Tree.recolor_rootColor (tree : Tree) :
    tree.recolor tree.rootColor = tree := by
  cases tree <;> rfl

theorem TreeOccurs.recolorRoot
    {whole region : Tree} {depth : Nat}
    (occurs : TreeOccurs whole depth region) (color : Color) :
    ∃ newRegion,
      TreeOccurs (whole.recolor color) depth newRegion ∧
      newRegion.rootKey = region.rootKey ∧
      newRegion.keys = region.keys := by
  cases occurs with
  | here =>
      exact ⟨whole.recolor color, .here,
        by cases whole <;> rfl, by simp [Tree.recolor_keys]⟩
  | left inside =>
      exact ⟨region, TreeOccurs.left inside, rfl, rfl⟩
  | right inside =>
      exact ⟨region, TreeOccurs.right inside, rfl, rfl⟩

/-- A structural certificate extracted from the literal prune constructors.
    It removes one leaf and permits recoloring on its ancestor path and at
    sibling roots; the position of every surviving key stays fixed. -/
inductive OneLeafPruneShape (deleted : Rat) : Tree → Tree → Prop where
  | leaf (color : Color) :
      OneLeafPruneShape deleted (.node color deleted .nil .nil) .nil
  | left {before after sibling : Tree} {oldColor newColor : Color}
      {root : Rat} (step : OneLeafPruneShape deleted before after)
      (siblingColor : Color) :
      OneLeafPruneShape deleted
        (.node oldColor root before sibling)
        (.node newColor root after (sibling.recolor siblingColor))
  | right {before after sibling : Tree} {oldColor newColor : Color}
      {root : Rat} (step : OneLeafPruneShape deleted before after)
      (siblingColor : Color) :
      OneLeafPruneShape deleted
        (.node oldColor root sibling before)
        (.node newColor root (sibling.recolor siblingColor) after)

theorem OneLeafPruneShape.keysPerm
    {deleted : Rat} {before after : Tree}
    (shape : OneLeafPruneShape deleted before after) :
    before.keys.Perm (deleted :: after.keys) := by
  induction shape with
  | leaf => simp [Tree.keys]
  | @left before after sibling oldColor newColor root step siblingColor ih =>
      simp only [Tree.keys, Tree.recolor_keys]
      exact ((ih.append_right sibling.keys).cons root).trans
        (List.Perm.swap deleted root (after.keys ++ sibling.keys))
  | @right before after sibling oldColor newColor root step siblingColor ih =>
      simp only [Tree.keys, Tree.recolor_keys]
      exact (((ih.append_left sibling.keys).cons root).trans
        ((List.perm_middle (l₁ := sibling.keys)
          (l₂ := after.keys) (a := deleted)).cons root)).trans
        (List.Perm.swap deleted root (sibling.keys ++ after.keys))

/-- A surviving root remains at the same depth.  Its current subtree either
    keeps exactly its keys or loses the one deleted leaf, as a permutation. -/
theorem OneLeafPruneShape.trackRoot
    {deleted : Rat} {before after : Tree}
    (shape : OneLeafPruneShape deleted before after) :
    ∀ {depth : Nat} {region : Tree} {rootKey : Rat},
      TreeOccurs before depth region →
      region.rootKey = some rootKey → rootKey ≠ deleted →
      ∃ newRegion,
        TreeOccurs after depth newRegion ∧
        newRegion.rootKey = some rootKey ∧
        (region.keys = newRegion.keys ∨
          region.keys.Perm (deleted :: newRegion.keys)) := by
  induction shape with
  | leaf color =>
      intro depth region rootKey occurs rootEq survives
      cases occurs with
      | here => simp [Tree.rootKey] at rootEq; exact False.elim (survives rootEq.symm)
      | left inside => cases inside <;> simp [Tree.rootKey] at rootEq
      | right inside => cases inside <;> simp [Tree.rootKey] at rootEq
  | @left before after sibling oldColor newColor root step siblingColor ih =>
      intro depth region rootKey occurs rootEq survives
      cases occurs with
      | here =>
          exact ⟨.node newColor root after (sibling.recolor siblingColor),
            .here, rootEq, Or.inr
              (OneLeafPruneShape.keysPerm
                (OneLeafPruneShape.left step siblingColor))⟩
      | left inside =>
          rcases ih inside rootEq survives with
            ⟨newRegion, newOccurs, newRoot, keys⟩
          exact ⟨newRegion, .left newOccurs, newRoot, keys⟩
      | right inside =>
          rcases inside.recolorRoot siblingColor with
            ⟨newRegion, newOccurs, newRoot, newKeys⟩
          exact ⟨newRegion, .right newOccurs,
            newRoot.trans rootEq, Or.inl newKeys.symm⟩
  | @right before after sibling oldColor newColor root step siblingColor ih =>
      intro depth region rootKey occurs rootEq survives
      cases occurs with
      | here =>
          exact ⟨.node newColor root (sibling.recolor siblingColor) after,
            .here, rootEq, Or.inr
              (OneLeafPruneShape.keysPerm
                (OneLeafPruneShape.right step siblingColor))⟩
      | left inside =>
          rcases inside.recolorRoot siblingColor with
            ⟨newRegion, newOccurs, newRoot, newKeys⟩
          exact ⟨newRegion, .left newOccurs,
            newRoot.trans rootEq, Or.inl newKeys.symm⟩
      | right inside =>
          rcases ih inside rootEq survives with
            ⟨newRegion, newOccurs, newRoot, keys⟩
          exact ⟨newRegion, .right newOccurs, newRoot, keys⟩

theorem BlackLeftPrune.oneLeafShape
    {height : Nat} {original pruned : Tree} {leaf : Rat}
    (path : BlackLeftPrune height original leaf pruned) :
    OneLeafPruneShape leaf original pruned := by
  induction path with
  | leaf => exact .leaf .black
  | grow leftPrune rightShape ih => exact .left ih .red

theorem OneLeafPruneShape.framePlug
    {deleted : Rat} {before after : Tree}
    (step : OneLeafPruneShape deleted before after) (frame : Frame) :
    OneLeafPruneShape deleted (frame.plug before) (frame.plug after) := by
  cases frame with
  | mk side color root sibling =>
      cases side with
      | left =>
          simpa [Frame.plug, Tree.recolor_rootColor] using
            (OneLeafPruneShape.left (sibling := sibling)
              (oldColor := color) (newColor := color) (root := root)
              step sibling.rootColor)
      | right =>
          simpa [Frame.plug, Tree.recolor_rootColor] using
            (OneLeafPruneShape.right (sibling := sibling)
              (oldColor := color) (newColor := color) (root := root)
              step sibling.rootColor)

theorem OneLeafPruneShape.cursorPlug
    {deleted : Rat} {before after : Tree}
    (step : OneLeafPruneShape deleted before after) (cursor : Cursor) :
    OneLeafPruneShape deleted
      (cursor.plug before) (cursor.plug after) := by
  induction cursor generalizing before after with
  | nil => exact step
  | cons frame outer ih => exact ih (step.framePlug frame)

theorem OneLeafPruneShape.contextPlug
    {deleted : Rat} {before after : Tree}
    (step : OneLeafPruneShape deleted before after) (context : Context) :
    OneLeafPruneShape deleted
      (context.plug before) (context.plug after) :=
  step.cursorPlug context.cursor

theorem redLeaf_oneLeafShape (context : Context) (key : Rat) :
    OneLeafPruneShape key
      (context.plug (.node .red key .nil .nil))
      (context.plug .nil) :=
  (OneLeafPruneShape.leaf .red).contextPlug context

theorem BlackLeftPrune.redTop_oneLeafShape
    {height : Nat} {left right pruned : Tree} {root leaf : Rat}
    (path : BlackLeftPrune (height + 1) left leaf pruned)
    (context : Context) :
    OneLeafPruneShape leaf
      (context.plug (.node .red root left right))
      (context.plug (.node .black root pruned (right.recolor .red))) :=
  (OneLeafPruneShape.left path.oneLeafShape .red).contextPlug context

theorem BlackLeftPrune.allBlackRoot_oneLeafShape
    {height : Nat} {left right pruned : Tree} {root leaf : Rat}
    (path : BlackLeftPrune (height + 1) left leaf pruned) :
    OneLeafPruneShape leaf
      (.node .black root left right)
      (.node .black root pruned (right.recolor .red)) :=
  .left path.oneLeafShape .red

theorem TreeOccurs.bst
    {whole region : Tree} {depth : Nat}
    (occurs : TreeOccurs whole depth region) (ordered : BST whole) :
    BST region := by
  induction occurs with
  | here => exact ordered
  | left inside ih => exact ih ordered.1
  | right inside ih => exact ih ordered.2.1

/-- This relation records only the monotone key-set part of rooted-region
    identity; colors and exact tree terms may change between states. -/
def RegionDescends (before after : Tree) : Prop :=
  (∀ key, key ∈ after.keys → key ∈ before.keys) ∧
    after.nodeCount ≤ before.nodeCount

theorem RegionDescends.refl (region : Tree) :
    RegionDescends region region :=
  ⟨by intro key member; exact member, Nat.le_refl _⟩

theorem RegionDescends.keys_subset {before after : Tree}
    (descends : RegionDescends before after) :
    ∀ key, key ∈ after.keys → key ∈ before.keys :=
  descends.1

theorem RegionDescends.trans {first middle last : Tree}
    (firstMiddle : RegionDescends first middle)
    (middleLast : RegionDescends middle last) :
    RegionDescends first last := by
  constructor
  · intro key member
    exact firstMiddle.1 key (middleLast.1 key member)
  · exact Nat.le_trans middleLast.2 firstMiddle.2

theorem RegionDescends.sizeGap_add {first middle last : Tree}
    (firstMiddle : RegionDescends first middle)
    (middleLast : RegionDescends middle last) :
    (first.nodeCount - middle.nodeCount) +
      (middle.nodeCount - last.nodeCount) =
      first.nodeCount - last.nodeCount := by
  have firstLe := firstMiddle.2
  have middleLe := middleLast.2
  omega

theorem OneLeafPruneShape.trackRootedAt
    {deleted rootKey : Rat} {before after region : Tree}
    (shape : OneLeafPruneShape deleted before after)
    (marked : RootedAt rootKey region before)
    (survives : rootKey ≠ deleted) :
    ∃ newRegion, RootedAt rootKey newRegion after ∧
      (region.keys = newRegion.keys ∨
        region.keys.Perm (deleted :: newRegion.keys)) := by
  rcases marked with ⟨rootEq, depth, occurs⟩
  rcases shape.trackRoot occurs rootEq survives with
    ⟨newRegion, newOccurs, newRoot, keys⟩
  exact ⟨newRegion, ⟨newRoot, depth, newOccurs⟩, keys⟩

theorem OneLeafPruneShape.deleted_not_mem
    {deleted : Rat} {before after : Tree}
    (shape : OneLeafPruneShape deleted before after)
    (ordered : BST before) : deleted ∉ after.keys := by
  have noDuplicates := BST.keys_nodup ordered
  have afterNoDuplicates := shape.keysPerm.nodup_iff.mp noDuplicates
  exact (List.nodup_cons.mp afterNoDuplicates).1

theorem OneLeafPruneShape.tracked_keys_exact
    {deleted rootKey : Rat} {before after region newRegion : Tree}
    (shape : OneLeafPruneShape deleted before after)
    (ordered : BST before)
    (_old : RootedAt rootKey region before)
    (new : RootedAt rootKey newRegion after)
    (keys : region.keys = newRegion.keys ∨
      region.keys.Perm (deleted :: newRegion.keys)) :
    ∀ key, key ∈ newRegion.keys ↔
      key ∈ region.keys ∧ key ≠ deleted := by
  have noDeletedWhole := shape.deleted_not_mem ordered
  have noDeletedRegion : deleted ∉ newRegion.keys := by
    intro member
    rcases new with ⟨_, depth, occurs⟩
    exact noDeletedWhole (occurs.key_mem_whole member)
  intro key
  constructor
  · intro member
    constructor
    · rcases keys with same | removed
      · simpa [same] using member
      · exact removed.mem_iff.mpr (by simp [member])
    · intro equal
      subst key
      exact noDeletedRegion member
  · rintro ⟨member, notDeleted⟩
    rcases keys with same | removed
    · simpa [same] using member
    · have inCons := removed.mem_iff.mp member
      simp only [List.mem_cons] at inCons
      exact inCons.resolve_left notDeleted

theorem OneLeafPruneShape.tracked_regionDescends
    {deleted rootKey : Rat} {before after region newRegion : Tree}
    (shape : OneLeafPruneShape deleted before after)
    (ordered : BST before)
    (old : RootedAt rootKey region before)
    (new : RootedAt rootKey newRegion after)
    (keys : region.keys = newRegion.keys ∨
      region.keys.Perm (deleted :: newRegion.keys)) :
    RegionDescends region newRegion := by
  constructor
  · intro key member
    exact ((shape.tracked_keys_exact ordered old new keys key).mp member).1
  · rcases keys with same | removed
    · have lengthEq := congrArg List.length same
      rw [Tree.keys_length_eq_nodeCount,
        Tree.keys_length_eq_nodeCount] at lengthEq
      omega
    · have lengthEq := removed.length_eq
      simp only [List.length_cons] at lengthEq
      rw [Tree.keys_length_eq_nodeCount,
        Tree.keys_length_eq_nodeCount] at lengthEq
      omega

theorem OneLeafPruneShape.tracked_nodeCount_change
    {deleted rootKey : Rat} {before after region newRegion : Tree}
    (_shape : OneLeafPruneShape deleted before after)
    (_marked : RootedAt rootKey region before)
    (_tracked : RootedAt rootKey newRegion after)
    (keys : region.keys = newRegion.keys ∨
      region.keys.Perm (deleted :: newRegion.keys)) :
    region.nodeCount = newRegion.nodeCount ∨
      region.nodeCount = newRegion.nodeCount + 1 := by
  rcases keys with same | removed
  · left
    have lengthEq := congrArg List.length same
    rw [Tree.keys_length_eq_nodeCount,
      Tree.keys_length_eq_nodeCount] at lengthEq
    exact lengthEq
  · right
    have lengthEq := removed.length_eq
    simp only [List.length_cons] at lengthEq
    rw [Tree.keys_length_eq_nodeCount,
      Tree.keys_length_eq_nodeCount] at lengthEq
    exact lengthEq

theorem OneLeafPruneShape.tracked_keys_outside
    {deleted rootKey : Rat} {before after region newRegion : Tree}
    (_shape : OneLeafPruneShape deleted before after)
    (_marked : RootedAt rootKey region before)
    (_tracked : RootedAt rootKey newRegion after)
    (keys : region.keys = newRegion.keys ∨
      region.keys.Perm (deleted :: newRegion.keys))
    (outside : deleted ∉ region.keys) :
    region.keys = newRegion.keys := by
  rcases keys with same | removed
  · exact same
  · have member : deleted ∈ region.keys :=
      removed.mem_iff.mpr (by simp)
    exact False.elim (outside member)

theorem OneLeafPruneShape.tracked_keys_inside
    {deleted rootKey : Rat} {before after region newRegion : Tree}
    (shape : OneLeafPruneShape deleted before after)
    (ordered : BST before)
    (_marked : RootedAt rootKey region before)
    (tracked : RootedAt rootKey newRegion after)
    (keys : region.keys = newRegion.keys ∨
      region.keys.Perm (deleted :: newRegion.keys))
    (inside : deleted ∈ region.keys) :
    region.keys.Perm (deleted :: newRegion.keys) := by
  rcases keys with same | removed
  · have inNew : deleted ∈ newRegion.keys := by
      simpa [same] using inside
    rcases tracked with ⟨_, depth, occurs⟩
    exact False.elim
      ((shape.deleted_not_mem ordered) (occurs.key_mem_whole inNew))
  · exact removed

/-- The stable API for one prune: root identity, exact key deletion,
    monotone region size, and the two inside/outside permutation cases. -/
theorem OneLeafPruneShape.trackRootedAt_exact
    {deleted rootKey : Rat} {before after region : Tree}
    (shape : OneLeafPruneShape deleted before after)
    (ordered : BST before)
    (marked : RootedAt rootKey region before)
    (survives : rootKey ≠ deleted) :
    ∃ newRegion, RootedAt rootKey newRegion after ∧
      RegionDescends region newRegion ∧
      (∀ key, key ∈ newRegion.keys ↔
        key ∈ region.keys ∧ key ≠ deleted) ∧
      (deleted ∉ region.keys → region.keys = newRegion.keys) ∧
      (deleted ∈ region.keys →
        region.keys.Perm (deleted :: newRegion.keys)) := by
  rcases shape.trackRootedAt marked survives with
    ⟨newRegion, tracked, keys⟩
  exact ⟨newRegion, tracked,
    shape.tracked_regionDescends ordered marked tracked keys,
    shape.tracked_keys_exact ordered marked tracked keys,
    shape.tracked_keys_outside marked tracked keys,
    shape.tracked_keys_inside ordered marked tracked keys⟩

/-- Shrinking the post-prune region enough to fit in one same-scale E-child
    leaves a gap of at least `2^(height+1)-1` nodes. -/
theorem sameScale_child_size_gap
    (height remaining lost : Nat)
    (childBound : remaining ≤ 2 ^ (height + 1) - 1)
    (account : remaining + lost = (2 ^ (height + 2) - 1) - 1) :
    2 ^ (height + 1) - 1 ≤ lost := by
  have positive : 0 < 2 ^ (height + 1) :=
    Nat.pow_pos (by decide)
  have doubled : 2 ^ (height + 2) =
      2 * 2 ^ (height + 1) := by
    rw [Nat.pow_succ]
    omega
  omega

/-- In a later BST, any overlapping same-scale redTop block must contain
    the surviving marked region inside one of its E-children, provided the
    marked region remains smaller than the full block. -/
theorem sameScale_overlap_inside_child
    {height : Nat} {whole region redLeft redRight : Tree}
    {redRoot : Rat} {regionDepth blockDepth : Nat}
    (ordered : BST whole)
    (marked : TreeOccurs whole regionDepth region)
    (block : TreeOccurs whole blockDepth
      (.node .red redRoot redLeft redRight))
    (leftShape : IsE (height + 1) redLeft)
    (rightShape : IsE (height + 1) redRight)
    (regionSmall : region.nodeCount < 2 ^ (height + 2) - 1)
    (shared : ∃ key, key ∈ region.keys ∧
      key ∈ (Tree.node .red redRoot redLeft redRight).keys) :
    (∃ depth, TreeOccurs redLeft depth region) ∨
      (∃ depth, TreeOccurs redRight depth region) := by
  rcases shared with ⟨key, inRegion, inBlock⟩
  rcases marked.comparable_of_shared_key block ordered inRegion inBlock with
    ⟨insideDepth, inside⟩ | ⟨ancestorDepth, ancestor⟩
  · have blockSize :=
      redTopBlock_focus_nodeCount (root := redRoot) leftShape rightShape
    have bound := inside.nodeCount_le
    omega
  · cases ancestor with
    | here =>
        have blockSize :=
          redTopBlock_focus_nodeCount (root := redRoot) leftShape rightShape
        omega
    | left inside => exact Or.inl ⟨_, inside⟩
    | right inside => exact Or.inr ⟨_, inside⟩

/-- Conditional later-state payment: the marked root is still present,
    its key set has only shrunk, and a same-scale block overlaps it. -/
theorem BlackLeftPrune.future_sameScale_overlap_size_gap
    {height : Nat} {left pruned right : Tree} {root leaf : Rat}
    (path : BlackLeftPrune (height + 1) left leaf pruned)
    (rightShape : IsE (height + 1) right)
    {futureWhole region redLeft redRight : Tree}
    {redRoot : Rat} {blockDepth : Nat}
    (descends : RegionDescends
      (.node .black root pruned (right.recolor .red)) region)
    (ordered : BST futureWhole)
    (marked : RootedAt root region futureWhole)
    (block : TreeOccurs futureWhole blockDepth
      (.node .red redRoot redLeft redRight))
    (leftShape : IsE (height + 1) redLeft)
    (rightBlockShape : IsE (height + 1) redRight)
    (shared : ∃ key, key ∈ region.keys ∧
      key ∈ (Tree.node .red redRoot redLeft redRight).keys) :
    ∃ lost,
      region.nodeCount + lost =
        (Tree.node .black root pruned (right.recolor .red)).nodeCount ∧
      2 ^ (height + 1) - 1 ≤ lost := by
  have localSize := path.smallerLocal_nodeCount_exact
    (root := root) rightShape
  have fullPositive : 0 < 2 ^ (height + 2) :=
    Nat.pow_pos (by decide)
  have powerAtLeastTwo : 2 ≤ 2 ^ (height + 2) := by
    have expanded : 2 ^ (height + 2) =
        2 * 2 ^ (height + 1) := by
      rw [Nat.pow_succ]
      omega
    have childPositive : 0 < 2 ^ (height + 1) :=
      Nat.pow_pos (by decide)
    omega
  have regionLe : region.nodeCount ≤
      (Tree.node .black root pruned (right.recolor .red)).nodeCount :=
    descends.2
  have regionSmall : region.nodeCount < 2 ^ (height + 2) - 1 := by
    omega
  rcases marked with ⟨_, regionDepth, regionOccurs⟩
  rcases sameScale_overlap_inside_child ordered regionOccurs block
      leftShape rightBlockShape regionSmall shared with
    ⟨depth, inside⟩ | ⟨depth, inside⟩
  · have childBound := inside.nodeCount_le
    have childSize := leftShape.nodeCount
    refine ⟨(Tree.node .black root pruned (right.recolor .red)).nodeCount -
      region.nodeCount, by omega, ?_⟩
    apply sameScale_child_size_gap height region.nodeCount
      ((Tree.node .black root pruned (right.recolor .red)).nodeCount -
        region.nodeCount)
    · omega
    · omega
  · have childBound := inside.nodeCount_le
    have childSize := rightBlockShape.nodeCount
    refine ⟨(Tree.node .black root pruned (right.recolor .red)).nodeCount -
      region.nodeCount, by omega, ?_⟩
    apply sameScale_child_size_gap height region.nodeCount
      ((Tree.node .black root pruned (right.recolor .red)).nodeCount -
        region.nodeCount)
    · omega
    · omega

end RedBlackRat.Construction
