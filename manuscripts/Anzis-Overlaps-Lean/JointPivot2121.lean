import JointPivot
import JointPivotTrace
import Mathlib.Tactic.LinearCombination

/-!
# State 2121 in the conditional transition experiment

The trace offset at the current step is fixed. Later offsets may depend
on all three currently drawn entries. In the 2110 continuation, the trace
and alignment used at the last step can depend even on the next draw.
-/

noncomputable section
namespace Anzis.Joint
open Finset Matrix
open scoped Classical
open PivotOrder PivotPair

variable {K : Type*} [Field K] [Fintype K]

/-- The excess from state 1111 is exactly the conditional mean of the
last-step AA pivot event minus G, for any last-step line choices. -/
theorem gain1111_exact (k h : Matrix (Fin 2) (Fin 2) K) (d η : K)
    (line : K → K → K → Bool) :
    let t := (Fintype.card K : ℚ)⁻¹
    pivotMean (fun a b c =>
      pivotMean (fun x y z => pivotTick
        (greedyPivot AAPP (line a b c) (pivotTrace k h d η a b c) x y z = AA))) -
      (1-t-t^2) = gain1111 k h d η := by
  simp only [pivot_last_active, pivotMean_add, pivotMean_const, gain1111]
  rw [add_sub_cancel_left]
  simp only [pivotMean, ← mul_sum, mul_div_assoc]

/-- Branch determined by P₁,A₁,P₂,A₂ in the fixed coordinate frame.
On a mixed pivot, h' takes the first active discrepancy to e₁ and the
first passive discrepancy to zero. On PP the lines remain unchanged. -/
def gain2121Draw (same : Bool) (k h : Matrix (Fin 2) (Fin 2) K) (d η a b c β : K)
    (next : K → K → K → Bool × K) : ℚ :=
  let Z := !![a,b;c,d-a]
  let k' := k-h*Z-Z*h
  let d' := pivotTrace k h d η a b c
  if greedyPivot PAPA same d a b c = PP then gain2110 same d' next
  else
    let h' := if same then !![(0:K),c⁻¹;0,0] else !![a⁻¹,(0:K);0,0]
    gain1111 k' h' d' β

omit [Fintype K] in
/-- The scalar update is affine in c with slope k'₁₂. -/
theorem pivotTrace_slope (k h : Matrix (Fin 2) (Fin 2) K) (d η a b c : K) :
    let Z := !![a,b;c,d-a]
    pivotTrace k h d η a b c = pivotTrace k h d η a b 0 + (k-h*Z-Z*h) 0 1 * c := by
  rw [pivotTrace_affine]
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two, trace_fin_two]
  simp
  left
  ring

private theorem different_draw (k h : Matrix (Fin 2) (Fin 2) K) (d η a b c β : K)
    (next : K → K → K → Bool × K) :
    let t := (Fintype.card K : ℚ)⁻¹
    t^3-t^4 + pivotTick (pivotAligned false a c) * (-(t^2)+2*t^3) ≤
      gain2121Draw false k h d η a b c β next := by
  by_cases ha : a = 0
  · simp [gain2121Draw, greedyPivot, pivotTick, pivotAligned, ha, gain2110_exact]
    exact le_of_eq (by ring)
  · have hp : greedyPivot PAPA false d a b c ≠ PP := by simp [greedyPivot, pivotAligned, ha]
    have hr : ¬pivotAligned false a c := by simp [pivotAligned, ha]
    simp only [gain2121Draw, if_neg hp, pivotTick, if_neg hr, zero_mul, add_zero,
      Bool.false_eq_true, if_false]
    apply gain1111_trace
    simp [trace_fin_two_of, ha]

private theorem same_draw_good (k h : Matrix (Fin 2) (Fin 2) K) (d η a b c β : K)
    (next : K → K → K → Bool × K) (hg : pivotTrace k h d η a b 0 = 0) :
    pivotTick (c = 0) * ((Fintype.card K : ℚ)⁻¹)^3 ≤
      gain2121Draw true k h d η a b c β next := by
  by_cases hc : c = 0
  · simp [gain2121Draw, greedyPivot, pivotTick, pivotAligned, hc, hg, gain2110_exact]
  · simp [gain2121Draw, greedyPivot, pivotTick, pivotAligned, hc]
    exact gain1111_nonneg _ _ _ _

private theorem same_draw_bad (k h : Matrix (Fin 2) (Fin 2) K) (d η a b c β : K)
    (next : K → K → K → Bool × K) (hg : pivotTrace k h d η a b 0 ≠ 0) :
    let t := (Fintype.card K : ℚ)⁻¹
    t^3 + pivotTick (c = 0) * (-(t^2)+t^3) ≤
      gain2121Draw true k h d η a b c β next := by
  by_cases hc : c = 0
  · simp [gain2121Draw, greedyPivot, pivotTick, pivotAligned, hc, hg, gain2110_exact]
    exact le_of_eq (by ring)
  · have hp : greedyPivot PAPA true d a b c ≠ PP := by simp [greedyPivot, pivotAligned, hc]
    simp only [gain2121Draw, if_neg hp, pivotTick, if_neg hc, zero_mul, add_zero, if_true]
    apply le_of_eq
    symm
    apply gain1111_offdiag
    · simp [trace_fin_two_of]
    · rw [pivotTrace_slope k h d η a b c]
      let Z := !![a,b;c,d-a]
      let q := (k-h*Z-Z*h) 0 1
      change q - (pivotTrace k h d η a b 0 + q*c) * c⁻¹ ≠ 0
      intro he
      apply hg
      have hs := congrArg (fun x => x*c) he
      simp only [sub_mul, zero_mul, mul_assoc, inv_mul_cancel₀ hc, mul_one] at hs
      linear_combination -hs

private theorem same_total (k h : Matrix (Fin 2) (Fin 2) K) (d η a b : K)
    (β : K → K) (next : K → K → K → K → Bool × K) :
    ((Fintype.card K : ℚ)⁻¹)^3 ≤
      ∑ c, gain2121Draw true k h d η a b c (β c) (next c) := by
  by_cases hg : pivotTrace k h d η a b 0 = 0
  · refine le_trans ?_ (sum_le_sum fun c _ => same_draw_good k h d η a b c (β c) (next c) hg)
    simp [← sum_mul, pivotTick]
  · refine le_trans ?_ (sum_le_sum fun c _ => same_draw_bad k h d η a b c (β c) (next c) hg)
    have hq : (Fintype.card K : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp [sum_add_distrib, ← sum_mul, pivotTick]
    exact le_of_eq (by field_simp; ring)

/-- State 2121 always gains at least t⁴. This is the three-step
expectation under the conditional pivot and trace transitions. -/
theorem gain2121_bound (same : Bool) (k h : Matrix (Fin 2) (Fin 2) K) (d η : K)
    (β : K → K → K → K) (next : K → K → K → K → K → K → Bool × K) :
    ((Fintype.card K : ℚ)⁻¹)^4 ≤
      pivotMean (fun a b c => gain2121Draw same k h d η a b c (β a b c) (next a b c)) := by
  cases same
  · let t := (Fintype.card K : ℚ)⁻¹
    let lower := fun (a _ c : K) =>
      t^3-t^4 + pivotTick (pivotAligned false a c) * (-(t^2)+2*t^3)
    refine le_trans (b := pivotMean lower) ?_ ?_
    · unfold lower
      rw [pivotMean_add, pivotMean_const, pivotMean_mul, pivotMean_aligned K false]
      unfold t
      exact le_of_eq (by ring)
    · unfold pivotMean
      exact div_le_div_of_nonneg_right (sum_le_sum fun a _ => sum_le_sum fun b _ =>
        sum_le_sum fun c _ => different_draw k h d η a b c (β a b c) (next a b c))
        (by positivity)
  · have hq : (Fintype.card K : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    unfold pivotMean
    refine le_trans ?_ (div_le_div_of_nonneg_right
      (sum_le_sum fun a _ => sum_le_sum fun b _ => same_total k h d η a b (β a b) (next a b))
      (by positivity))
    simp only [sum_const, card_univ, nsmul_eq_mul]
    exact le_of_eq (by field_simp; ring)

end Anzis.Joint

