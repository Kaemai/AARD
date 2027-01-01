import JointPivotCounts
import JointTrace
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # The conditional gain at state 1111 -/

noncomputable section
namespace Anzis.Joint
open Finset Matrix
open scoped Classical

variable {K : Type*} [Field K]

/-- Concrete next trace for the update of Section 4. -/
def pivotTrace (k h : Matrix (Fin 2) (Fin 2) K) (d η a b c : K) : K :=
  let Z := !![a,b;c,d-a]
  η + trace (k*Z - h*Z^2)

theorem pivotTrace_affine (k h : Matrix (Fin 2) (Fin 2) K) (d η a b c : K) :
    pivotTrace k h d η a b c = pivotTrace k h d η a b 0 +
      ((k - d • h) 0 1 - trace h * b)*c := by
  have tr (x : K) : trace !![a,b;x,d-a] = d := by simp [trace_fin_two_of]
  simp only [pivotTrace, trace_rewrite, tr, trace_chart]
  ring

variable [Fintype K]

/-- Both passive columns pivot in state 1111. At the last step the two
active columns must pivot, an excess t² precisely for trace zero. -/
def gain1111 (k h : Matrix (Fin 2) (Fin 2) K) (d η : K) : ℚ :=
  ((Fintype.card K : ℚ)⁻¹)^2 *
    pivotMean (fun a b c => pivotTick (pivotTrace k h d η a b c = 0))

private theorem tick_nonneg (P : Prop) : 0 ≤ pivotTick P := by
  unfold pivotTick
  split <;> simp

theorem gain1111_nonneg (k h : Matrix (Fin 2) (Fin 2) K) (d η : K) :
    0 ≤ gain1111 k h d η := by
  unfold gain1111 pivotMean
  exact mul_nonneg (sq_nonneg _) (div_nonneg
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => tick_nonneg _)
    (by positivity))

private theorem pivotTrace_fiber (k h : Matrix (Fin 2) (Fin 2) K) (d η a b : K)
    (hs : (k - d • h) 0 1 - trace h * b ≠ 0) :
    (∑ c, pivotTick (pivotTrace k h d η a b c = 0)) = 1 := by
  have e (c : K) : pivotTrace k h d η a b c = 0 ↔
      c = -pivotTrace k h d η a b 0 / ((k - d • h) 0 1 - trace h * b) := by
    rw [pivotTrace_affine, eq_div_iff hs, mul_comm c, add_eq_zero_iff_neg_eq, eq_comm]
  simp [pivotTick, e]

theorem gain1111_offdiag (k h : Matrix (Fin 2) (Fin 2) K) (d η : K)
    (ht : trace h = 0) (hs : (k - d • h) 0 1 ≠ 0) :
    gain1111 k h d η = ((Fintype.card K : ℚ)⁻¹)^3 := by
  have hq : (Fintype.card K : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have e (a b : K) := pivotTrace_fiber k h d η a b (by simpa [ht] using hs)
  simp [gain1111, pivotMean, e]
  field_simp
  ring

theorem gain1111_trace (k h : Matrix (Fin 2) (Fin 2) K) (d η : K) (ht : trace h ≠ 0) :
    ((Fintype.card K : ℚ)⁻¹)^3 - ((Fintype.card K : ℚ)⁻¹)^4 ≤ gain1111 k h d η := by
  let b₀ := (k-d • h) 0 1 / trace h
  have lb (a b : K) : 1 - pivotTick (b = b₀) ≤
      ∑ c, pivotTick (pivotTrace k h d η a b c = 0) := by
    by_cases hb : b = b₀
    · simp only [pivotTick, if_pos hb, sub_self]
      exact sum_nonneg fun _ _ => tick_nonneg _
    · have hs : (k - d • h) 0 1 - trace h * b ≠ 0 := by
        apply sub_ne_zero.mpr
        intro he
        exact hb ((eq_div_iff ht).mpr (by rw [mul_comm]; exact he.symm))
      rw [pivotTrace_fiber k h d η a b hs]
      simp [pivotTick, hb]
  have hq : (0 : ℚ) < Fintype.card K := by positivity
  unfold gain1111 pivotMean
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (sum_le_sum fun a _ => sum_le_sum fun b _ => lb a b)
      (by positivity)) (sq_nonneg _))
  simp [pivotTick, sum_sub_distrib]
  field_simp
  apply le_of_eq
  field_simp
  ring

end Anzis.Joint

