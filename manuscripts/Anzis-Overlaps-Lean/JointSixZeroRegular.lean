import JointSixRegular

/-!
# The regular branch a = 0 at width six

When c vanishes, the sole root is v = 0. At nonzero c, the
coefficient of w vanishes exactly in characteristic two. There
the two linear factors in v have distinct roots.
-/

noncomputable section
namespace Anzis.Joint

open Finset
open scoped Classical
variable {K : Type*} [Field K]

private theorem six_zero_factor (b c d v u w : K) :
    sixTheta 0 b c d v u w =
      (v-b*c)*(c^3-b^2*(v+b*c)) + 2*b*c*(b*w-c*u) := by
  unfold sixTheta sixH
  ring

private theorem six_two_lines (b c d v u w : K)
    (hb : b ≠ 0) (hc : c ≠ 0) (ht : (2:K) = 0) :
    sixδ (sixTheta 0 b c d v u w) =
      (if v = b*c then 1 else 0) + (if v = c^3/b^2-b*c then 1 else 0) := by
  have nz : c^3/b^2 ≠ 0 := div_ne_zero (pow_ne_zero _ hc) (pow_ne_zero _ hb)
  have ne : b*c ≠ c^3/b^2-b*c := by
    intro e
    apply nz
    have hh : b*c+b*c = 0 := by rw [← two_mul,ht,zero_mul]
    exact (eq_sub_iff_add_eq.mp e).symm.trans hh
  have eq : c^3 - b^2 * (v + b*c) = 0 ↔ v = c^3/b^2 - b*c := by
    rw [sub_eq_zero, eq_sub_iff_add_eq, eq_div_iff (pow_ne_zero _ hb), mul_comm (v+b*c), eq_comm]
  simp only [sixδ, six_zero_factor, ht, zero_mul, add_zero, mul_eq_zero, eq,
    sub_eq_zero (a := v) (b := b*c)]
  by_cases h : v = b*c
  · simp [h, ne]
  · simp [h]

variable [Fintype K]

/-- Exact zero multiplicity for the critical parameter when the
first coefficient is zero but the two pivots are independent. -/
theorem six_theta_zero_count (b c d : K) (hb : b ≠ 0) :
    (∑ v, ∑ u, ∑ w, sixδ (sixTheta 0 b c d v u w)) =
    let q := (Fintype.card K : ℚ)
    q^2 + (if (2:K) = 0 ∧ c ≠ 0 then q^2 else 0) := by
  by_cases hc : c = 0
  · subst c
    have f (v u w : K) : sixδ (sixTheta 0 b 0 d v u w) =
        if v = 0 then 1 else 0 := by
      simp [sixδ, six_zero_factor, hb]
    simp only [f,sum_const,card_univ,nsmul_eq_mul,← mul_sum,sum_ite_eq',mem_univ,if_true]
    simp
    ring
  by_cases ht : (2:K) = 0
  · simp only [fun v u w => six_two_lines b c d v u w hb hc ht, sum_const,
      card_univ, nsmul_eq_mul, ← mul_sum, sum_add_distrib, sum_ite_eq',mem_univ,if_true]
    simp [ht,hc]
    ring
  · have hw (v u : K) : (∑ w, sixδ (sixTheta 0 b c d v u w)) = 1 := by
      let T := 2*b^2*c
      have hn : T ≠ 0 := mul_ne_zero (mul_ne_zero ht (pow_ne_zero _ hb)) hc
      have eq (w : K) : sixTheta 0 b c d v u w = 0 ↔
          w = -sixTheta 0 b c d v u 0/T := by
        have expand : sixTheta 0 b c d v u w = sixTheta 0 b c d v u 0 + T*w := by
          simp only [six_zero_factor,T]
          ring
        rw [expand, eq_div_iff hn, mul_comm w, add_eq_zero_iff_neg_eq, eq_comm]
      simp [sixδ,eq]
    simp [hw,ht]
    ring

/-- When a = 0 and b is nonzero, the regular count contains an
additional q^3 in characteristic two exactly when c is nonzero. -/
theorem six_zero_regular (b c d : K) (hb : b ≠ 0) :
    sixCount 0 b c d = let q := (Fintype.card K : ℚ)
      sixBase q + q^3 + (if (2:K) = 0 ∧ c ≠ 0 then q^3 else 0) := by
  have hh : b*b-(0:K)*c ≠ 0 := by simp [hb]
  simp only [sixCount, fun v u w => six_regular_inner 0 b c d v u w hh, sum_add_distrib,
    ← mul_sum, sum_const, card_univ, nsmul_eq_mul, six_theta_zero_count b c d hb, sixBase]
  split <;> ring

end Anzis.Joint
