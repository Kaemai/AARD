import JointTerminalCounts
import JointPivot

/-! # Trace equations on specified lines in Section 9 -/

noncomputable section
namespace Anzis.Joint
open Finset
open scoped Classical

variable {K : Type*} [Field K] [Fintype K]

private theorem nz_sum (F : K → Prop) :
    (∑ x, pivotTick (x ≠ 0 ∧ F x)) = (∑ x, pivotTick (F x)) - pivotTick (F 0) := by
  have h (x : K) : pivotTick (x ≠ 0 ∧ F x) =
      pivotTick (F x) - if x = 0 then pivotTick (F 0) else 0 := by
    by_cases hx : x = 0 <;> simp [pivotTick, hx]
  simp [h, sum_sub_distrib]

private theorem scale_count (A d : K) :
    (∑ x, pivotTick (A*x = d)) =
      if A = 0 then (Fintype.card K : ℚ) * pivotTick (d = 0) else 1 := by
  by_cases h : A = 0
  · simp [h, pivotTick, eq_comm (a := (0 : K))]
  · have e (x : K) : A*x = d ↔ x = d/A := by rw [eq_div_iff h, mul_comm]
    simp [pivotTick, e, h]

/-- One nonzero scale with prescribed trace. For a rank-one line
the trace coefficient vanishes when its kernel equals its image. -/
theorem terminal_one_scale (A d : K) :
    (∑ x, pivotTick (x ≠ 0 ∧ A*x = d)) =
    if A = 0 then (Fintype.card K - 1 : ℚ)*pivotTick (d = 0) else pivotTick (d ≠ 0) := by
  rw [nz_sum, scale_count]
  by_cases ha : A = 0 <;> by_cases hd : d = 0 <;> simp [pivotTick, ha, hd, eq_comm (a := (0 : K))]

private theorem scale_pairs_sum (A B d : K) :
    (∑ x, ∑ y, pivotTick (A*x+B*y = d)) =
      if A = 0 ∧ B = 0 then (Fintype.card K : ℚ)^2 * pivotTick (d = 0)
      else Fintype.card K := by
  by_cases hb : B = 0
  · simp only [hb, zero_mul, add_zero, sum_const, card_univ, nsmul_eq_mul, ← mul_sum,
      scale_count, and_true]
    by_cases ha : A = 0 <;> simp [ha]
    ring
  · have e (x y : K) : A*x+B*y = d ↔ y = (d-A*x)/B := by
      rw [eq_div_iff hb, mul_comm y B, eq_sub_iff_add_eq', add_comm (A*x)]
    simp [pivotTick, hb, e]

/-- For a diagonal map relative to the prescribed input and output
bases, the two scales are nonzero. The formula handles all three
possibilities for the two trace coefficients. -/
theorem terminal_two_scales (A B d : K) :
    (∑ x, ∑ y, pivotTick (x ≠ 0 ∧ y ≠ 0 ∧ A*x+B*y = d)) =
    let q := (Fintype.card K : ℚ)
    if A = 0 ∧ B = 0 then (q-1)^2 * pivotTick (d = 0)
    else if A = 0 ∨ B = 0 then (q-1)*pivotTick (d ≠ 0)
    else q-1-pivotTick (d ≠ 0) := by
  have e (x y : K) : pivotTick (x ≠ 0 ∧ y ≠ 0 ∧ A*x+B*y = d) =
      pivotTick (A*x+B*y = d) -
      (if x = 0 then pivotTick (B*y = d) else 0) -
      (if y = 0 then pivotTick (A*x = d) else 0) +
      (if x = 0 then if y = 0 then pivotTick (d = 0) else 0 else 0) := by
    by_cases hx : x = 0 <;> by_cases hy : y = 0 <;>
      simp [hx, hy, pivotTick, eq_comm (a := (0 : K))]
  simp only [e, sum_add_distrib, sum_sub_distrib, scale_pairs_sum]
  rw [sum_comm (f := fun x y => if x = 0 then pivotTick (B*y = d) else 0),
    sum_comm (f := fun x y => if x = 0 then if y = 0 then pivotTick (d = 0) else 0 else 0)]
  simp only [sum_ite_eq', mem_univ, if_true, scale_count]
  by_cases ha : A = 0 <;> by_cases hb : B = 0 <;> by_cases hd : d = 0 <;>
    simp [pivotTick, ha, hb, hd]
  ring



open PivotOrder PivotPair

/-- Rank-two maps sending U to V in the normalized coordinates. -/
theorem terminal_full_aligned (same : Bool) (d : K) :
    (∑ a : K, ∑ b : K, ∑ c : K,
      pivotTick (pivotAligned same a c ∧ a*(d-a)-b*c ≠ 0)) =
    let q := (Fintype.card K : ℚ)
    if same then q*(q-1-pivotTick (d ≠ 0)) else (q-1)^2 := by
  have hp (a b c : K) : greedyPivot APAP same d a b c = AA ↔
      pivotAligned same a c ∧ a*(d-a)-b*c ≠ 0 := by
    by_cases ha : pivotAligned same a c
    · by_cases hs : a*(d-a)-b*c = 0
      · simp [greedyPivot, ha, hs]
        split_ifs <;> simp
      · simp [greedyPivot, ha, hs]
    · simp [greedyPivot, ha]
  have h := pivot_table APAP same d (fun p => pivotTick (p = AA))
  simp only [pivotMean, hp] at h
  have hq : (Fintype.card K : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [(div_eq_iff (pow_ne_zero _ hq)).mp h]
  cases same <;> by_cases hd : d = 0 <;>
    simp [pivotTable, pivotTick, hd] <;> field_simp <;> ring

end Anzis.Joint

