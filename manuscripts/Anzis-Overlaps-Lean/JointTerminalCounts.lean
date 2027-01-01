import JointTerminalPayoff

/-! # One-evaluation marginals used by the odd-width transitions -/

noncomputable section
namespace Anzis.Joint
open Finset
open scoped Classical

variable {K : Type*} [Field K] [Fintype K]

private theorem projected_sum (x B s : K) (hx : x ≠ 0) :
    (∑ a, pivotTick (a*x+B = s)) = 1 := by
  have h (a : K) : a*x+B = s ↔ a = (s-B)/x := by
    rw [eq_div_iff hx, eq_sub_iff_add_eq]
  simp [pivotTick,h]

/-- Exactly q matrices in a trace fiber send a nonzero input to each
specified vector of the plane. -/
theorem terminal_vector_count (d x y s t : K) (hu : x ≠ 0 ∨ y ≠ 0) :
    (∑ a : K, ∑ b : K, ∑ c : K,
      pivotTick (a*x+b*y = s ∧ c*x+(d-a)*y = t)) = (Fintype.card K : ℚ) := by
  have h (P Q : Prop) : pivotTick (P ∧ Q) = pivotTick P * pivotTick Q := by
    by_cases hp : P <;> simp [hp, pivotTick]
  by_cases hx : x = 0
  · have hy := hu.resolve_left (not_ne_iff.mpr hx)
    have e (a : K) : (d-a)*y = t ↔ a = d-t/y := by
      rw [← eq_div_iff hy]
      constructor
      · intro he
        rw [← he, sub_sub_cancel]
      · intro he
        rw [he, sub_sub_cancel]
    have f (b : K) : b*y = s ↔ b = s/y := by rw [eq_div_iff hy]
    simp only [hx, mul_zero, zero_add, e, f, h, sum_const, card_univ, nsmul_eq_mul,
      ← mul_sum, ← sum_mul]
    simp [pivotTick]
  · rw [sum_comm]
    simp only [h, ← mul_sum, fun a => projected_sum x ((d-a)*y) t hx, mul_one,
      fun b => projected_sum x (b*y) s hx, sum_const, card_univ, nsmul_eq_mul]

/-- The transpose has exactly the same one-evaluation counts. -/
theorem terminal_covector_count (d x y s t : K) (hu : x ≠ 0 ∨ y ≠ 0) :
    (∑ a : K, ∑ b : K, ∑ c : K,
      pivotTick (a*x+c*y = s ∧ b*x+(d-a)*y = t)) = (Fintype.card K : ℚ) := by
  rw [← terminal_vector_count d x y s t hu]
  exact sum_congr rfl fun _ _ => sum_comm

/-- An APPA-type line count. For a fixed nonzero covector the image is
nonzero and on its kernel line in exactly q(q-1) draws. -/
theorem terminal_line_count (d e f x y : K) (hm : e ≠ 0 ∨ f ≠ 0)
    (hu : x ≠ 0 ∨ y ≠ 0) :
    (∑ a : K, ∑ b : K, ∑ c : K,
      pivotTick (e*(a*x+b*y)+f*(c*x+(d-a)*y) = 0 ∧
        ¬(a*x+b*y = 0 ∧ c*x+(d-a)*y = 0))) =
      (Fintype.card K : ℚ) * (Fintype.card K-1) := by
  have g (u v : K) :
      pivotTick (e*u+f*v = 0 ∧ ¬(u = 0 ∧ v = 0)) =
        pivotTick (e*u+f*v = 0) - pivotTick (u = 0 ∧ v = 0) := by
    by_cases h : u = 0 ∧ v = 0
    · rcases h with ⟨rfl,rfl⟩
      simp [pivotTick]
    · simp [h,pivotTick]
  simp only [g, sum_sub_distrib, terminal_vector_count d x y 0 0 hu]
  have he := marked_coordinate_uniform d e f x y 0 hm hu
  unfold pivotMean at he
  have hq : (Fintype.card K : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [(div_eq_iff (pow_ne_zero _ hq)).mp he]
  field_simp
  ring

/-- The PAAP counterpart, for the kernel line of a nonzero quotient map. -/
theorem terminal_dual_line_count (d e f x y : K) (hm : e ≠ 0 ∨ f ≠ 0)
    (hu : x ≠ 0 ∨ y ≠ 0) :
    (∑ a : K, ∑ b : K, ∑ c : K,
      pivotTick (e*(a*x+c*y)+f*(b*x+(d-a)*y) = 0 ∧
        ¬(a*x+c*y = 0 ∧ b*x+(d-a)*y = 0))) =
      (Fintype.card K : ℚ) * (Fintype.card K-1) := by
  rw [← terminal_line_count d e f x y hm hu]
  exact sum_congr rfl fun _ _ => sum_comm

end Anzis.Joint

