import JointTerminalDegrees

/-!
# Marked-line terminal probabilities

The marked line is the kernel of a nonzero linear functional (e,f).
This includes the original first coordinate and its transform under
any invertible change of basis of the discrepancy plane.
-/
noncomputable section
namespace Anzis.Joint
open Finset
open scoped Classical

variable {K : Type*} [Field K] [Fintype K]

private theorem terminal_affine_sum (A B t : K) (h : A ≠ 0) :
    (∑ a, pivotTick (A*a+B = t)) = 1 := by
  have e (a : K) : A*a+B = t ↔ a = (t-B)/A := by
    rw [eq_div_iff h, mul_comm a, eq_sub_iff_add_eq]
  simp [pivotTick, e]

/-- Any nonconstant scalar affine form of the three free entries is uniform. -/
theorem terminal_affine (A B C D t : K) (h : A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0) :
    pivotMean (fun a b c => pivotTick (A*a+B*b+C*c+D = t)) = (Fintype.card K : ℚ)⁻¹ := by
  have hq : (Fintype.card K : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have e : (∑ a, ∑ b, ∑ c, pivotTick (A*a+B*b+C*c+D = t)) = (Fintype.card K : ℚ)^2 := by
    by_cases hc : C = 0
    · by_cases hb : B = 0
      · have ha := h.resolve_right (by simp [hb, hc])
        simp only [hc, hb, zero_mul, add_zero, sum_const, card_univ, nsmul_eq_mul, ← mul_sum,
          terminal_affine_sum A D t ha]
        ring
      · have eq (a b : K) : A*a+B*b+D = B*b+(A*a+D) := by ring
        simp only [hc, zero_mul, add_zero, sum_const, card_univ, nsmul_eq_mul,
          ← mul_sum, eq, fun a => terminal_affine_sum B (A*a+D) t hb]
        ring
    · have eq (a b c : K) : A*a+B*b+C*c+D = C*c+(A*a+B*b+D) := by ring
      simp only [eq, fun a b => terminal_affine_sum C (A*a+B*b+D) t hc,
        sum_const, card_univ, nsmul_eq_mul]
      ring
  rw [pivotMean, e]
  field_simp
  ring

/-- Uniformity of (e,f)Z(x,y) under the trace condition, for any
nonzero functional and any nonzero active vector. -/
theorem marked_coordinate_uniform (d e f x y t : K) (hm : e ≠ 0 ∨ f ≠ 0)
    (hu : x ≠ 0 ∨ y ≠ 0) :
    pivotMean (fun a b c => pivotTick (e*(a*x+b*y)+f*(c*x+(d-a)*y) = t)) =
      (Fintype.card K : ℚ)⁻¹ := by
  have h : e*x-f*y ≠ 0 ∨ e*y ≠ 0 ∨ f*x ≠ 0 := by
    by_cases he : e = 0
    · have hf := hm.resolve_left (not_ne_iff.mpr he)
      by_cases hx : x = 0
      · have hy := hu.resolve_left (not_ne_iff.mpr hx)
        exact Or.inl (by simp [he,hf,hy])
      · exact Or.inr (Or.inr (mul_ne_zero hf hx))
    · by_cases hy : y = 0
      · have hx := hu.resolve_right (not_ne_iff.mpr hy)
        exact Or.inl (by simp [hy,he,hx])
      · exact Or.inr (Or.inl (mul_ne_zero he hy))
  have g (a b c : K) :
      e*(a*x+b*y)+f*(c*x+(d-a)*y) = (e*x-f*y)*a+e*y*b+f*x*c+f*d*y := by ring
  simp only [g]
  exact terminal_affine _ _ _ _ _ h

theorem terminal_active (d e f x y : K) (hm : e ≠ 0 ∨ f ≠ 0) (hu : x ≠ 0 ∨ y ≠ 0) :
    pivotMean (fun a b c => pivotTick (e*(a*x+b*y)+f*(c*x+(d-a)*y) ≠ 0)) =
      1-(Fintype.card K : ℚ)⁻¹ := by
  have h (v : K) : pivotTick (v ≠ 0) = 1 + pivotTick (v = 0) * (-1) := by
    by_cases hv : v = 0 <;> simp [pivotTick, hv]
  simp only [h, pivotMean_add, pivotMean_const, pivotMean_mul, marked_coordinate_uniform d e f x y 0 hm hu]
  ring

/-- A passive vector stays fixed on the trace fiber. Its value is one
precisely when the vector is outside the marked line. -/
theorem terminal_passive (e f x y : K) :
    pivotMean (fun (_ _ _ : K) => pivotTick (e*x+f*y ≠ 0)) =
      (if (x,y) ∈ {u : K × K | e*u.1 + f*u.2 = 0} then 0 else 1) := by
  rw [pivotMean_const]
  by_cases h : e*x+f*y = 0 <;> simp [pivotTick,h]

end Anzis.Joint

