import JointSixBase

/-! The branches a = b = 0 in the six-row experiment. At c = 0
the determinant is a square. At c ≠ 0 there are two exceptional
values of u on the slice v = 0. -/

noncomputable section
namespace Anzis.Joint
open Matrix Finset
open scoped Classical

variable {K : Type*} [Field K] [Fintype K]

omit [Field K] in
theorem six_sum_cases (y : K) (a b : ℚ) :
    (∑ x : K, if x = y then a else b) = a + ((Fintype.card K : ℚ)-1)*b := by
  have f (x : K) : (if x = y then a else b) = (if x = y then a-b else 0) + b := by
    split <;> ring
  simp only [f, sum_add_distrib, sum_ite_eq', mem_univ, if_true, sum_const, card_univ,
    nsmul_eq_mul]
  ring

theorem six_sum_affine (a b : K) (ha : a ≠ 0) :
    (∑ x : K, sixHit (a*x+b)) = (Fintype.card K : ℚ)-1 := by
  have h (x : K) : a*x+b = 0 ↔ x = -b/a := by
    rw [eq_div_iff ha, mul_comm x a, eq_neg_iff_add_eq_zero]
  simp only [sixHit, h, six_sum_cases, zero_add, mul_one]


omit [Fintype K] in
private theorem square_slice (d v u w i j l : K) :
    sixHit (sixMat 0 0 0 d v u w i j l).det = sixHit ((-v)*w+u^2) := by
  have h : (sixMat 0 0 0 d v u w i j l).det = ((-v)*w+u^2)^2 := by
    simp only [sixMat, sixH, six_four]
    ring
  simp [sixHit,h]

theorem six_zero (d : K) :
    sixCount 0 0 0 d = let q : ℚ := Fintype.card K
      q^6-q^5 := by
  let q : ℚ := Fintype.card K
  have f (v : K) : (∑ u : K, ∑ w : K, sixHit ((-v)*w+u^2)) = q*(q-1) := by
    by_cases hv : v = 0
    · subst v
      simp only [neg_zero,zero_mul,zero_add,sum_const,card_univ,nsmul_eq_mul,← mul_sum]
      simp [sixHit,six_sum_cases,q,mul_sub]
    · simp only [six_sum_affine _ _ (neg_ne_zero.mpr hv),sum_const,card_univ,nsmul_eq_mul,q]
  simp only [sixCount,sixInner,square_slice,sum_const,card_univ,nsmul_eq_mul,← mul_sum]
  rw [show (∑ v : K, ∑ u : K, ∑ w : K, sixHit ((-v)*w+u^2)) = q*(q*(q-1)) by
    simp only [f,sum_const,card_univ,nsmul_eq_mul,q]]
  unfold q
  ring

omit [Fintype K] in
private theorem affine_slice (c d v u w i j l : K) :
    (sixMat 0 0 c d v u w i j l).det =
      (-c*v^2)*l + (sixMat 0 0 c d v u w i j 0).det := by
  simp only [sixMat,sixH,six_four]
  ring

omit [Fintype K] in
private theorem exceptional_slice (c d u w i j l : K) :
    (sixMat 0 0 c d 0 u w i j l).det =
      u*(u+c^2)*((-c)*i+(u+c^2)^2) := by
  simp only [sixMat,sixH,six_four]
  ring


private theorem small_slice (c d u w : K) (hc : c ≠ 0) :
    sixInner 0 0 c d 0 u w =
    let q : ℚ := Fintype.card K
    q^2*(q-1) - (if u = 0 then q^2*(q-1) else 0) -
      (if u = -(c^2) then q^2*(q-1) else 0) := by
  rw [sixInner]
  simp only [exceptional_slice, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
  by_cases hu : u = 0
  · simp [hu,hc,sixHit]
  by_cases hv : u = -(c^2)
  · have h : u+c^2 = 0 := eq_neg_iff_add_eq_zero.mp hv
    simp [h,hv,sixHit,hc]
  have hh : u*(u+c^2) ≠ 0 := mul_ne_zero hu (mt eq_neg_iff_add_eq_zero.mpr hv)
  have e (x : K) : sixHit (u*(u+c^2)*x) = sixHit x := by simp [sixHit,mul_eq_zero,hh]
  simp only [e, six_sum_affine _ _ (neg_ne_zero.mpr hc), hu,hv,if_false]
  ring

/-- The nonzero rank-one branch whose two lines agree. -/
theorem six_same (c d : K) (hc : c ≠ 0) :
    sixCount 0 0 c d = let q : ℚ := Fintype.card K
      sixBase q - q^4 + 2*q^3 := by
  let q : ℚ := Fintype.card K
  have f (v : K) : (∑ u : K, ∑ w : K, sixInner 0 0 c d v u w) =
      if v = 0 then q^3*(q-2)*(q-1) else q^4*(q-1) := by
    by_cases hv : v = 0
    · subst v
      simp only [small_slice c d _ _ hc, sum_const, card_univ, nsmul_eq_mul,
        ← mul_sum, sum_sub_distrib, sum_ite_eq', mem_univ, if_true]
      unfold q
      ring
    · have e (u w i j : K) : (∑ l : K, sixHit (sixMat 0 0 c d v u w i j l).det) = q-1 := by
        apply Eq.trans _ (six_sum_affine (-c*v^2) (sixMat 0 0 c d v u w i j 0).det
          (mul_ne_zero (neg_ne_zero.mpr hc) (pow_ne_zero _ hv)))
        exact sum_congr rfl fun l _ => congrArg sixHit (affine_slice c d v u w i j l)
      simp only [sixInner, e, hv, if_false, sum_const, card_univ, nsmul_eq_mul]
      unfold q
      ring
  simp only [sixCount,f,six_sum_cases,sixBase]
  unfold q
  ring

end Anzis.Joint
