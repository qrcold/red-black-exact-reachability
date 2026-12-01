import RedBlackRat.CLRS.Insert
import RedBlackRat.DenseKeys

namespace RedBlackRat.Construction

open RedBlackRat
open RedBlackRat.CLRS

def KeysSubset (left right : List Rat) : Prop :=
  ∀ key ∈ left, key ∈ right

def KeysDisjoint (left right : List Rat) : Prop :=
  ∀ key, key ∈ left → key ∉ right

def KeysFit (interval : KeyInterval) (keys : List Rat) : Prop :=
  ∀ key ∈ keys, interval.Contains key

/-- Exact node-identity layout produced by A_h.  For h+1 the input E-core
    `B_q(L,R)` reappears as `B_q(L,R_z(R,U'))`: keys, colors, and both E
    subtrees are literal subtrees, not merely isomorphic shapes. -/
def AIdentityLayout : Nat → Tree → List Rat → Tree → Prop
  | 0, coreTree, _, resultTree =>
      coreTree = .nil ∧ resultTree = .nil
  | height + 1, coreTree, auxiliaryKeys, resultTree =>
      ∃ rootKey left right auxiliaryRoot auxiliaryRight,
        coreTree = .node .black rootKey left right ∧
        resultTree = .node .black rootKey left
          (.node .red auxiliaryRoot right auxiliaryRight) ∧
        IsE height left ∧
        IsE height right ∧
        IsU height auxiliaryRight ∧
        auxiliaryRoot ∈ auxiliaryKeys ∧
        KeysSubset auxiliaryRight.keys auxiliaryKeys

/-- Fresh keys made available to one A/B call.  Besides lying in the local
    context interval, every supplied key is strictly to the right of every key
    already in the localized subtree.  The list is not required to arrive in
    insertion order; `ProgramUses` permits the construction to permute it. -/
structure RightAuxSupply (interval : KeyInterval) (whole subtree : Tree)
    (count : Nat) where
  keys : List Rat
  length_eq : keys.length = count
  nodup : keys.Nodup
  fresh : ∀ key ∈ keys, key ∉ whole.keys
  within : KeysFit interval keys
  rightOfSubtree :
    ∀ oldKey ∈ subtree.keys, ∀ newKey ∈ keys, oldKey < newKey

def ProgramUses {interval whole subtree count}
    (supply : RightAuxSupply interval whole subtree count)
    (program : List Rat) : Prop :=
  program.Perm supply.keys

/-- Unproved supply-existence obligation used before A/B.  Quantification over
    an arbitrary valid `KeyInterval` covers both a finite upper bound and
    `Bound.posInf`; freshness additionally avoids every key of `whole`. -/
def RightAuxSupplyExistsStatement : Prop :=
  ∀ (whole subtree : Tree) (context : Context) (count : Nat),
    RBTree whole →
    context.Locates whole subtree →
    RBLocal subtree →
    context.interval.Valid →
    Nonempty
      (RightAuxSupply context.interval whole subtree count)

private def ratListMax (base : Rat) : List Rat → Rat
  | [] => base
  | key :: keys => ratListMax (max base key) keys

private theorem base_le_ratListMax (base : Rat) (keys : List Rat) :
    base ≤ ratListMax base keys := by
  induction keys generalizing base with
  | nil => simp [ratListMax]
  | cons key keys ih =>
      have step : base ≤ max base key := by grind
      have tail := ih (max base key)
      simp only [ratListMax]
      grind

private theorem mem_le_ratListMax {base key : Rat} {keys : List Rat}
    (member : key ∈ keys) : key ≤ ratListMax base keys := by
  induction keys generalizing base with
  | nil => simp at member
  | cons head tail ih =>
      simp only [List.mem_cons] at member
      simp only [ratListMax]
      have maxBound : max base head ≤ ratListMax (max base head) tail :=
        base_le_ratListMax _ _
      cases member with
      | inl equal =>
          subst key
          have headBound : head ≤ max base head := by grind
          grind
      | inr member => exact ih member

private theorem ratListMax_lt {base upper : Rat} {keys : List Rat}
    (baseLt : base < upper) (allLt : ∀ key ∈ keys, key < upper) :
    ratListMax base keys < upper := by
  induction keys generalizing base with
  | nil => simpa [ratListMax]
  | cons head tail ih =>
      have headLt : head < upper := allLt head (by simp)
      have maxLt : max base head < upper := by grind
      simp only [ratListMax]
      apply ih maxLt
      intro key member
      exact allLt key (by simp [member])

private def rightAuxSeed (interval : KeyInterval) : Rat :=
  match interval.lower, interval.upper with
  | .negInf, .finite upper => upper - 1
  | .negInf, .posInf => 0
  | .finite lower, _ => lower
  | _, _ => 0

private def rightAuxLower (interval : KeyInterval) (whole : Tree) : Rat :=
  match interval.upper with
  | .finite upper =>
      ratListMax (rightAuxSeed interval)
        (whole.keys.filter (fun key => decide (key < upper)))
  | .posInf => ratListMax (rightAuxSeed interval) whole.keys
  | .negInf => 0

private def rightAuxUpper (interval : KeyInterval) (whole : Tree) : Rat :=
  match interval.upper with
  | .finite upper => upper
  | .posInf => rightAuxLower interval whole + 1
  | .negInf => 1

private theorem rightAuxEndpoints
    (interval : KeyInterval) (whole : Tree) (valid : interval.Valid) :
    rightAuxLower interval whole < rightAuxUpper interval whole := by
  rcases interval with ⟨lower, upper⟩
  change Bound.Lt lower upper at valid
  cases lower with
  | negInf =>
      cases upper with
      | negInf => contradiction
      | finite upper =>
          change ratListMax (upper - 1)
            (whole.keys.filter (fun key => decide (key < upper))) < upper
          apply ratListMax_lt (by grind)
          intro key member
          have selected := (List.mem_filter.mp member).2
          simpa using selected
      | posInf =>
          change ratListMax 0 whole.keys < ratListMax 0 whole.keys + 1
          grind
  | finite lower =>
      cases upper with
      | negInf => contradiction
      | finite upper =>
          change ratListMax lower
            (whole.keys.filter (fun key => decide (key < upper))) < upper
          apply ratListMax_lt valid
          intro key member
          have selected := (List.mem_filter.mp member).2
          simpa using selected
      | posInf =>
          change ratListMax lower whole.keys < ratListMax lower whole.keys + 1
          grind
  | posInf =>
      cases upper <;> contradiction

private theorem finiteLower_le_rightAuxLower
    {interval : KeyInterval} {whole : Tree} {lower : Rat}
    (valid : interval.Valid) (lowerEq : interval.lower = .finite lower) :
    lower ≤ rightAuxLower interval whole := by
  rcases interval with ⟨intervalLower, upper⟩
  simp only at lowerEq
  subst intervalLower
  cases upper with
  | negInf => contradiction
  | finite upper =>
      exact base_le_ratListMax _ _
  | posInf =>
      exact base_le_ratListMax _ _

private theorem wholeKey_le_rightAuxLower_finite
    {interval : KeyInterval} {whole : Tree} {upper key : Rat}
    (upperEq : interval.upper = .finite upper)
    (member : key ∈ whole.keys) (less : key < upper) :
    key ≤ rightAuxLower interval whole := by
  unfold rightAuxLower
  rw [upperEq]
  apply mem_le_ratListMax
  exact List.mem_filter.mpr ⟨member, by simp [less]⟩

private theorem wholeKey_le_rightAuxLower_posInf
    {interval : KeyInterval} {whole : Tree} {key : Rat}
    (upperEq : interval.upper = .posInf)
    (member : key ∈ whole.keys) :
    key ≤ rightAuxLower interval whole := by
  unfold rightAuxLower
  rw [upperEq]
  exact mem_le_ratListMax member

theorem rightAuxSupply_exists
    (whole subtree : Tree) (context : Context) (count : Nat)
    (_wholeRB : RBTree whole) (located : context.Locates whole subtree)
    (_localRB : RBLocal subtree) (valid : context.interval.Valid) :
    Nonempty (RightAuxSupply context.interval whole subtree count) := by
  let lower := rightAuxLower context.interval whole
  let upper := rightAuxUpper context.interval whole
  have endpoints : lower < upper := rightAuxEndpoints _ _ valid
  let keys := denseKeys lower upper count
  refine ⟨{
    keys := keys
    length_eq := by simp [keys, denseKeys]
    nodup := denseKeys_nodup endpoints count
    fresh := ?_
    within := ?_
    rightOfSubtree := ?_
  }⟩
  · intro key keyMember wholeMember
    have between := denseKeys_mem_between endpoints keyMember
    cases upperEq : context.interval.upper with
    | negInf =>
        cases lowerEq : context.interval.lower <;>
          simp [KeyInterval.Valid, upperEq, lowerEq, Bound.Lt] at valid
    | finite intervalUpper =>
        have keyLtUpper : key < intervalUpper := by
          simpa [upper, rightAuxUpper, upperEq] using between.2
        have keyLeLower := wholeKey_le_rightAuxLower_finite
          upperEq wholeMember keyLtUpper
        have lowerLtKey : rightAuxLower context.interval whole < key := by
          simpa [lower] using between.1
        grind
    | posInf =>
        have keyLeLower := wholeKey_le_rightAuxLower_posInf
          upperEq wholeMember
        have lowerLtKey : rightAuxLower context.interval whole < key := by
          simpa [lower] using between.1
        grind
  · intro key keyMember
    have between := denseKeys_mem_between endpoints keyMember
    constructor
    · cases lowerEq : context.interval.lower with
      | negInf => trivial
      | finite intervalLower =>
          have lowerLe := finiteLower_le_rightAuxLower
            (whole := whole) valid lowerEq
          have lowerLtKey : rightAuxLower context.interval whole < key := by
            simpa [lower] using between.1
          simpa [KeyInterval.Contains, lowerEq, Bound.Lt] using
            (show intervalLower < key by grind)
      | posInf =>
          have impossible := valid
          simp [KeyInterval.Valid, lowerEq, Bound.Lt] at impossible
    · cases upperEq : context.interval.upper with
      | negInf =>
          cases lowerEq : context.interval.lower <;>
            simp [KeyInterval.Valid, upperEq, lowerEq, Bound.Lt] at valid
      | finite intervalUpper =>
          have keyLtUpper : key < intervalUpper := by
            simpa [upper, rightAuxUpper, upperEq] using between.2
          simpa [KeyInterval.Contains, upperEq, Bound.Lt] using keyLtUpper
      | posInf => trivial
  · intro oldKey oldMember newKey newMember
    have oldWhole := located.key_mem_whole oldMember
    have oldFits := located.fits oldKey oldMember
    have newBetween := denseKeys_mem_between endpoints newMember
    cases upperEq : context.interval.upper with
    | negInf =>
        cases lowerEq : context.interval.lower <;>
          simp [KeyInterval.Valid, upperEq, lowerEq, Bound.Lt] at valid
    | finite intervalUpper =>
        have oldLtUpper : oldKey < intervalUpper := by
          simpa [KeyInterval.Contains, upperEq, Bound.Lt] using oldFits.2
        have oldLeLower := wholeKey_le_rightAuxLower_finite
          upperEq oldWhole oldLtUpper
        have lowerLtNew : rightAuxLower context.interval whole < newKey := by
          simpa [lower] using newBetween.1
        grind
    | posInf =>
        have oldLeLower := wholeKey_le_rightAuxLower_posInf upperEq oldWhole
        have lowerLtNew : rightAuxLower context.interval whole < newKey := by
          simpa [lower] using newBetween.1
        grind

theorem rightAuxSupplyExists_correct : RightAuxSupplyExistsStatement := by
  intro whole subtree context count wholeRB located localRB valid
  exact rightAuxSupply_exists whole subtree context count
    wholeRB located localRB valid

/-- Input shared by the A and B specifications. -/
structure LocalInput (whole subtree : Tree) (context : Context)
    (core : ProtectedCore) : Prop where
  globalRB : RBTree whole
  located : context.Locates whole subtree
  localBST : BST subtree
  intervalValid : context.interval.Valid
  protectedKeysPresent : core.KeysHold subtree

/-- The desired pending local result of B_h.  The left E_h is precisely the
    protected core.  The red root and the right U_h region are globally
    auxiliary; they may include keys inserted by an earlier outer call. -/
def BLocalResult (height : Nat) (coreTree : Tree)
    (globalAux : List Rat) (tree : Tree) : Prop :=
  ∃ rootKey right,
    tree = .node .red rootKey coreTree right ∧
    IsE height coreTree ∧
    IsU height right ∧
    rootKey ∈ globalAux ∧
    KeysSubset right.keys globalAux

/-- The exact state at which a B local construction has completed but the
    enclosing CLRS insertion has not necessarily completed. -/
def AtLocalBoundary (context : Context) (subtree : Tree)
    (key : Rat) (state : InsertState) : Prop :=
  state.insertedKey = key ∧
  state.focus = subtree ∧
  state.cursor = context.cursor ∧
  state.phase = .fixup

end RedBlackRat.Construction
