import JointPivotCounts

/-! # The six-by-six pivot table in the common coordinate frame -/

noncomputable section
namespace Anzis.Joint
open scoped Classical
open Finset

variable {K : Type*} [Field K]

open PivotPair PivotOrder

/-- Pointwise inclusion-exclusion for the various pivot orders. The six
arguments after F are the indicators of singularity, alignment, killed
input, restricted image, the previous two together and the zero matrix. -/
private def pivotLinear (o : PivotOrder) (F : PivotPair → ℚ)
    (D A X Y W Z : ℚ) : ℚ :=
  match o with
  | AAPP => F AA + D*(F AP11-F AA) + X*(F AP21-F AP11) + Y*(F AP12-F AP11) +
      W*(F AP22-F AP21-F AP12+F AP11) + Z*(F PP-F AP22)
  | APAP => F AP11 + A*(F AA-F AP11) + X*(F AP21-F AA) + Y*(F AP12-F AA) +
      W*(F PP-F AP21-F AP12+F AA)
  | APPA => F AP11 + A*(F AP12-F AP11) + X*(F PP-F AP12)
  | PAAP => F AP11 + A*(F AP21-F AP11) + Y*(F PP-F AP21)
  | PAPA => F AP11 + A*(F PP-F AP11)
  | PPAA => F PP

private theorem pivotK (same : Bool) (a c : K) :
    pivotKilled a c ↔ pivotAligned same a c ∧ pivotAligned (!same) a c := by
  cases same <;> simp [pivotAligned, pivotKilled, and_comm]

private theorem pivotZ (same : Bool) (d a b c : K) :
    (a = 0 ∧ c = 0 ∧ b = 0 ∧ d-a = 0) ↔
      pivotKilled a c ∧ pivotAligned same b (d-a) ∧ pivotAligned (!same) b (d-a) := by
  rw [← pivotK]
  simp only [pivotKilled, and_assoc]

private theorem pivotD (same : Bool) (d a b c : K) (ha : pivotAligned same a c) :
    a*(d-a)-b*c = 0 ↔ pivotAligned (!same) a c ∨ pivotAligned same b (d-a) := by
  cases same <;> simp [pivotAligned] at ha ⊢
  · simp [ha, or_comm]
  · simp [ha]

set_option maxHeartbeats 1200000 in
private theorem pivot_identity (o : PivotOrder) (same : Bool) (d a b c : K)
    (F : PivotPair → ℚ) :
    F (greedyPivot o same d a b c) = pivotLinear o F
      (pivotTick (a*(d-a)-b*c = 0)) (pivotTick (pivotAligned same a c))
      (pivotTick (pivotKilled a c)) (pivotTick (pivotImage same d a b c))
      (pivotTick (pivotKilled a c ∧ pivotImage same d a b c))
      (pivotTick (a = 0 ∧ c = 0 ∧ b = 0 ∧ d-a = 0)) := by
  have hz := pivotZ same d a b c
  have hk := pivotK same a c
  by_cases ha : pivotAligned same a c
  · have hd := pivotD same d a b c ha
    by_cases hx : pivotAligned (!same) a c <;> by_cases hy : pivotAligned same b (d-a) <;>
      by_cases hv : pivotAligned (!same) b (d-a) <;> cases o <;>
      simp [greedyPivot, pivotLinear, pivotTick, pivotImage, hz, hk, ne_eq, hd, ha, hx, hy, hv] <;>
      ring
  · by_cases hd : a*(d-a)-b*c = 0 <;> cases o <;>
      simp [greedyPivot, pivotLinear, pivotTick, pivotImage, hz, hk, ne_eq, hd, ha]


variable [Fintype K]

/-- Section 5, pivot probabilities in all six orders. The arbitrary
function F allows any linear combination of the six probabilities. -/
theorem pivot_table (o : PivotOrder) (same : Bool) (d : K) (F : PivotPair → ℚ) :
    pivotMean (fun a b c => F (greedyPivot o same d a b c)) =
      pivotTable o same d F := by
  simp only [pivot_identity]
  have hc : pivotTick (d ≠ 0) = 1-pivotTick (d = 0) := by
    by_cases h : d = 0 <;> simp [pivotTick, h]
  cases o <;> simp only [pivotLinear, pivotMean_add, pivotMean_mul, pivotMean_const,
    pivotMean_singular, pivotMean_aligned, pivotMean_killed, pivotMean_image,
    pivotMean_meet, pivotMean_zero, pivotTable, hc]
  all_goals first | ring1 | (cases same <;> by_cases hd : d = 0 <;> simp [pivotTick, hd] <;> ring)

/-- An individual cell of the table as a count of triples, with each
triple representing one matrix in the trace fiber. -/
theorem pivot_cell (o : PivotOrder) (same : Bool) (d : K) (p : PivotPair) :
    (Fintype.card {x : K × K × K // greedyPivot o same d x.1 x.2.1 x.2.2 = p} : ℚ) /
    (Fintype.card K : ℚ)^3 = pivotTable o same d (fun i => pivotTick (i = p)) := by
  rw [← pivot_table]
  unfold pivotMean
  congr 1
  rw [Fintype.card_subtype]
  rw [← Finset.sum_boole]
  simp only [Fintype.sum_prod_type, pivotTick]

  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
  by_cases h : greedyPivot o same d a b c = p <;> simp [h]

/-- Probability of a successful mixed pair on the final step, irrespective
of trace and alignment. -/
theorem pivot_last_mixed (same : Bool) (d : K) :
    pivotMean (fun a b c => pivotTick (greedyPivot APAP same d a b c = AP11)) =
    1-(Fintype.card K : ℚ)⁻¹ := by
  rw [pivot_table APAP same d (fun i => pivotTick (i = AP11))]
  simp [pivotTable, pivotTick]

theorem pivot_last_active (same : Bool) (d : K) :
    pivotMean (fun a b c => pivotTick (greedyPivot AAPP same d a b c = AA)) =
      let t := (Fintype.card K : ℚ)⁻¹
      1-t-t^2+t^2*pivotTick (d = 0) := by
  rw [pivot_table AAPP same d (fun i => pivotTick (i = AA))]
  simp [pivotTable, pivotTick]

/-- At 2110 the usable pivot pairs are AA and A₁P₁. Both leave a
mixed pair. The second trace and the alignment may depend arbitrarily
on all three first-step entries. -/
def gain2110 (same : Bool) (d : K) (next : K → K → K → Bool × K) : ℚ :=
  let t := (Fintype.card K : ℚ)⁻¹
  pivotMean (fun a b c =>
    let p := greedyPivot APAP same d a b c
    let u := next a b c
    pivotTick (p = AA ∨ p = AP11) *
      pivotMean (fun x y z => pivotTick (greedyPivot APAP u.1 u.2 x y z = AP11))) -
    (1-t-t^2)

theorem gain2110_exact (same : Bool) (d : K) (next : K → K → K → Bool × K) :
    gain2110 same d next =
    let t := (Fintype.card K : ℚ)⁻¹
    if same then (if d = 0 then t^3 else -(t^2)+2*t^3)
    else -(t^2)+3*t^3-t^4 := by
  simp only [gain2110, pivot_last_mixed, pivotMean_mul]
  rw [pivot_table APAP same d (fun i => pivotTick (i = AA ∨ i = AP11))]
  cases same <;> by_cases hd : d = 0 <;> simp [pivotTable, pivotTick, hd] <;> ring

end Anzis.Joint
