import RedBlackRat.Shapes

namespace RedBlackRat

/-- The explicit i-th rational among `count` equally spaced interior keys. -/
def denseKey (lower upper : Rat) (count : Nat) (index : Fin count) : Rat :=
  lower + (((index.val + 1 : Nat) : Rat) / ((count + 1 : Nat) : Rat)) *
    (upper - lower)

def denseKeys (lower upper : Rat) (count : Nat) : List Rat :=
  List.ofFn (fun index : Fin count => denseKey lower upper count index)

/-- First-stage proof obligation for the explicit dense-key construction.
    It is a proposition definition, not an asserted theorem. -/
def DenseKeysStatement : Prop :=
  ∀ lower upper count,
    lower < upper →
    (∀ index : Fin count,
      lower < denseKey lower upper count index ∧
      denseKey lower upper count index < upper) ∧
    (∀ left right : Fin count,
      left.val < right.val →
      denseKey lower upper count left < denseKey lower upper count right) ∧
    (denseKeys lower upper count).Nodup

private theorem denseFraction_pos (count : Nat) (index : Fin count) :
    (0 : Rat) <
      ((index.val + 1 : Nat) : Rat) / ((count + 1 : Nat) : Rat) := by
  have numeratorPos : 0 < ((index.val + 1 : Nat) : Rat) :=
    Rat.natCast_pos.mpr (Nat.zero_lt_succ index.val)
  have denominatorPos : 0 < ((count + 1 : Nat) : Rat) :=
    Rat.natCast_pos.mpr (Nat.zero_lt_succ count)
  exact (Rat.lt_div_iff denominatorPos).2 (by simpa using numeratorPos)

private theorem denseFraction_lt_one (count : Nat) (index : Fin count) :
    ((index.val + 1 : Nat) : Rat) / ((count + 1 : Nat) : Rat) < 1 := by
  have denominatorPos : 0 < ((count + 1 : Nat) : Rat) :=
    Rat.natCast_pos.mpr (Nat.zero_lt_succ count)
  apply (Rat.div_lt_iff denominatorPos).2
  simp only [Rat.one_mul]
  exact Rat.natCast_lt_natCast.mpr
    (Nat.add_lt_add_right index.isLt 1)

private theorem denseFraction_strictMono (count : Nat)
    (left right : Fin count) (less : left.val < right.val) :
    ((left.val + 1 : Nat) : Rat) / ((count + 1 : Nat) : Rat) <
      ((right.val + 1 : Nat) : Rat) / ((count + 1 : Nat) : Rat) := by
  have denominatorPos : 0 < ((count + 1 : Nat) : Rat) :=
    Rat.natCast_pos.mpr (Nat.zero_lt_succ count)
  have denominatorNe : ((count + 1 : Nat) : Rat) ≠ 0 :=
    (Rat.ne_of_lt denominatorPos).symm
  apply (Rat.div_lt_iff denominatorPos).2
  rw [Rat.div_mul_cancel denominatorNe]
  exact Rat.natCast_lt_natCast.mpr (Nat.add_lt_add_right less 1)

theorem denseKey_between {lower upper : Rat} (less : lower < upper)
    (count : Nat) (index : Fin count) :
    lower < denseKey lower upper count index ∧
      denseKey lower upper count index < upper := by
  let fraction : Rat :=
    ((index.val + 1 : Nat) : Rat) / ((count + 1 : Nat) : Rat)
  have fractionPos : 0 < fraction := denseFraction_pos count index
  have fractionLtOne : fraction < 1 := denseFraction_lt_one count index
  have widthPos : 0 < upper - lower :=
    (Rat.lt_iff_sub_pos lower upper).mp less
  constructor
  · have productPos : 0 < fraction * (upper - lower) :=
      Rat.mul_pos fractionPos widthPos
    have shifted := (Rat.add_lt_add_left
      (a := 0) (b := fraction * (upper - lower)) (c := lower)).2 productPos
    simpa [denseKey, fraction, Rat.add_zero] using shifted
  · have productLt :=
      Rat.mul_lt_mul_of_pos_right fractionLtOne widthPos
    rw [Rat.one_mul] at productLt
    have shifted := (Rat.add_lt_add_left
      (a := fraction * (upper - lower))
      (b := upper - lower) (c := lower)).2 productLt
    have endpoint : lower + (upper - lower) = upper := by
      rw [Rat.add_comm]
      exact Rat.sub_add_cancel
    rw [endpoint] at shifted
    simpa [denseKey, fraction] using shifted

theorem denseKey_strictMono {lower upper : Rat} (less : lower < upper)
    (count : Nat) (left right : Fin count)
    (indexLess : left.val < right.val) :
    denseKey lower upper count left < denseKey lower upper count right := by
  have widthPos : 0 < upper - lower :=
    (Rat.lt_iff_sub_pos lower upper).mp less
  have fractionLess := denseFraction_strictMono count left right indexLess
  have productLess := Rat.mul_lt_mul_of_pos_right fractionLess widthPos
  exact (Rat.add_lt_add_left).2 productLess

theorem denseKeys_nodup {lower upper : Rat} (less : lower < upper)
    (count : Nat) : (denseKeys lower upper count).Nodup := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
  intro left right leftBound rightBound indexLess
  simp only [denseKeys, List.length_ofFn] at leftBound rightBound
  simp only [denseKeys, List.getElem_ofFn]
  exact Rat.ne_of_lt
    (denseKey_strictMono less count ⟨left, leftBound⟩
      ⟨right, rightBound⟩ indexLess)

theorem denseKeys_mem_between {lower upper : Rat} (less : lower < upper)
    {count : Nat} {key : Rat} (member : key ∈ denseKeys lower upper count) :
    lower < key ∧ key < upper := by
  rw [denseKeys, List.mem_ofFn] at member
  rcases member with ⟨index, rfl⟩
  exact denseKey_between less count index

theorem denseKeys_correct : DenseKeysStatement := by
  intro lower upper count less
  exact ⟨denseKey_between less count,
    denseKey_strictMono less count,
    denseKeys_nodup less count⟩

end RedBlackRat
