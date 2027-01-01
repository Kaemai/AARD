import JointSixRegular

/-!
# Exact regular count in width six when a is nonzero

The critical slice has two affine factors. Their roots coincide on two
explicit loci, in every characteristic.
-/

noncomputable section
namespace Anzis.Joint
open Finset
open scoped Classical

variable {K : Type*} [Field K]

def sixCriticalNumerator (a b c : K) := a^3*b^2 - 2*a*b^3 - a*c^2 + 2*b^2*c

def sixLeft (a b c : K) :=
  -a^3*b^3 + a^3*c^2 - a^2*b^2*c + 2*a*b^4 + a*b*c^2 - 2*b^3*c

def sixRight (a b c : K) :=
  a^6*c - a^5*b^2 - 4*a^4*b*c + 3*a^3*b^3 + 3*a^3*c^2 +
    a^2*b^2*c - 2*a*b^4 - 3*a*b*c^2 + 2*b^3*c

set_option maxHeartbeats 1600000 in
theorem six_critical_factor (a b c d v u w : K)
    (hv : a^2*v = sixCriticalNumerator a b c) :
    a^4*sixTheta a b c d v u w =
      (a^3*u+sixLeft a b c)*(a^3*u+sixRight a b c) := by
  unfold sixTheta sixH sixLeft sixRight
  unfold sixCriticalNumerator at hv
  linear_combination (a^5*b^3-2*a^5*c^2-a^5*u+4*a^4*b^2*c-a^4*w-3*a^3*b^4-
      a^3*b*c^2+a^3*c*v-2*a^2*b^3*c-a^2*b^2*v+2*a*b^5+
      3*a*b^2*c^2-2*b^4*c)*hv

theorem six_critical_collision (a b c : K) (h : b*b-a*c ≠ 0) :
    sixLeft a b c = sixRight a b c ↔ a^2 = 2*b ∨ a^3-2*a*b+2*c = 0 := by
  have e : sixLeft a b c - sixRight a b c =
      (a^2-2*b)*(b*b-a*c)*(a^3-2*a*b+2*c) := by
    unfold sixLeft sixRight
    ring
  rw [← sub_eq_zero,e]
  simp [h,sub_eq_zero]

variable [Fintype K]

private theorem nz_linear_count (A L : K) (ha : A ≠ 0) :
    (∑ u : K, sixδ (A*u+L)) = 1 := by
  have e (u : K) : A*u+L = 0 ↔ u = -L/A := by
    rw [eq_div_iff ha, mul_comm u, eq_neg_iff_add_eq_zero]
  simp [sixδ,e]

private theorem nz_quadratic_count (A L R : K) (ha : A ≠ 0) :
    (∑ u : K, sixδ ((A*u+L)*(A*u+R))) = 1 + (if L = R then 0 else 1) := by
  by_cases h : L = R
  · subst R
    simp only [sixδ,mul_eq_zero,or_self,if_true,add_zero]
    exact nz_linear_count A L ha
  · have e (u : K) : sixδ ((A*u+L)*(A*u+R)) = sixδ (A*u+L) + sixδ (A*u+R) := by
      by_cases hl : A*u+L = 0
      · have hr : A*u+R ≠ 0 := fun hr => h (add_left_cancel (hl.trans hr.symm))
        simp [sixδ,hl,hr]
      · simp [sixδ,hl]
    simp only [e,sum_add_distrib,nz_linear_count A L ha,nz_linear_count A R ha,if_neg h]

theorem six_theta_nz_exact (a b c d : K) (ha : a ≠ 0) (h : b*b-a*c ≠ 0) :
    (∑ v : K, ∑ u : K, ∑ w : K, sixδ (sixTheta a b c d v u w)) =
      (Fintype.card K : ℚ)^2 +
        (if a^2 = 2*b ∨ a^3-2*a*b+2*c = 0 then 0 else (Fintype.card K : ℚ)) := by
  let q := (Fintype.card K : ℚ)
  let V := sixCriticalNumerator a b c / a^2
  let bonus : ℚ := if a^2 = 2*b ∨ a^3-2*a*b+2*c = 0 then 0 else q
  have e (v : K) : (∑ u : K, ∑ w : K, sixδ (sixTheta a b c d v u w)) =
      q + (if v = V then bonus else 0) := by
    by_cases hv : v = V
    · have hv' : a^2*v = sixCriticalNumerator a b c := by
        rw [hv]
        exact mul_div_cancel₀ _ (pow_ne_zero _ ha)
      have prod (u w : K) : sixδ (sixTheta a b c d v u w) =
          sixδ ((a^3*u+sixLeft a b c)*(a^3*u+sixRight a b c)) := by
        rw [← six_critical_factor a b c d v u w hv']
        simp [sixδ,ha]
      simp only [prod,sum_const,card_univ,nsmul_eq_mul,← mul_sum,
        nz_quadratic_count _ _ _ (pow_ne_zero 3 ha),six_critical_collision a b c h,if_pos hv]
      unfold bonus q
      split <;> ring
    · have hs : sixCriticalNumerator a b c-a^2*v ≠ 0 := by
        intro he
        apply hv
        unfold V
        rw [eq_div_iff (pow_ne_zero 2 ha), mul_comm v]
        exact (sub_eq_zero.mp he).symm
      have single (u : K) : (∑ w : K, sixδ (sixTheta a b c d v u w)) = 1 := by
        rw [← nz_linear_count _ (sixTheta a b c d v u 0) hs]
        refine sum_congr rfl fun w _ => ?_
        rw [six_theta_affine,add_comm]
        rfl
      simp [single,hv,q]
  simp only [e,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,sum_ite_eq',mem_univ,if_true]
  unfold bonus q
  ring

/-- The regular nonzero branch, including the correction from the two
exceptional loci where the critical roots coincide. -/
theorem six_nz_exact (a b c d : K) (ha : a ≠ 0) (h : b*b-a*c ≠ 0) :
    sixCount a b c d = let q : ℚ := Fintype.card K
      sixBase q + q^3 + (if a^2 = 2*b ∨ a^3-2*a*b+2*c = 0 then 0 else q^2) := by
  simp only [sixCount, fun v u w => six_regular_inner a b c d v u w h, sum_add_distrib,
    ← mul_sum, sum_const, card_univ, nsmul_eq_mul, six_theta_nz_exact a b c d ha h, sixBase]
  split <;> ring

end Anzis.Joint
