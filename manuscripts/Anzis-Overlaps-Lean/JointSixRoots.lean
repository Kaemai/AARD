import JointSixSingular
import Mathlib.Data.Fintype.Card

/-! The extra root of the Schur polynomial at the critical value.
For each nonzero a and fixed b one c is excluded by rank loss and
at most one by a double root. Over an odd field the two exclusions
can coincide. Their coincidence is measured by x² + 1 = 0. -/
noncomputable section
namespace Anzis.Joint
open Finset
open scoped Classical

variable {K : Type*} [Field K]

def sixExtra (a b c : K) : ℚ :=
  if c = b*b/a then 0 else if a^2 = 2*b ∨ a^3-2*a*b+2*c = 0 then 0 else 1

/-- An actual count in the ground field. -/
def minusOneRoots (K : Type*) [Field K] := Nat.card {x : K // x^2+1 = 0}

private def rootCoord (a : K) (ha : a ≠ 0) (ht : (2:K) ≠ 0) : K ≃ K where
  toFun b := 2*b/a^2-1
  invFun x := (x+1)*a^2/2
  left_inv b := by
    dsimp only
    rw [sub_add_cancel, div_mul_cancel₀ _ (pow_ne_zero _ ha), mul_div_cancel_left₀ _ ht]
  right_inv x := by
    dsimp only
    rw [mul_div_cancel₀ _ ht, mul_div_cancel_right₀ _ (pow_ne_zero _ ha),add_sub_cancel_right]

private theorem double_iff (a b : K) (ha : a ≠ 0) (ht : (2:K) ≠ 0) :
    b*b/a = a*b-a^3/2 ↔ (rootCoord a ha ht b)^2 + 1 = 0 := by
  change _ ↔ (2*b/a^2 - 1)^2 + 1 = 0
  rw [div_eq_iff ha]
  have h : (2:K)*a^4 ≠ 0 := mul_ne_zero ht (pow_ne_zero _ ha)
  have id : (2:K)*a^4*((2*b/a^2-1)^2+1) = 2^3*(b*b-(a*b-a^3/2)*a) := by
    field_simp
    ring
  rw [← mul_eq_zero_iff_left h, id, mul_eq_zero_iff_left (pow_ne_zero _ ht), sub_eq_zero]

variable [Fintype K]

omit [Field K] in
private theorem omitTwo (x y : K) :
    (∑ c : K, if c = x then 0 else if c = y then 0 else (1 : ℚ)) =
    (Fintype.card K : ℚ)-2+(if x=y then 1 else 0) := by
  by_cases h : x = y
  · subst y
    have he (c : K) : (if c=x then 0 else if c=x then 0 else (1:ℚ)) = if c=x then 0 else 1 := by split <;> simp_all
    simp only [he, six_sum_cases, if_true]
    ring
  · have e (c : K) : (if c=x then 0 else if c=y then 0 else (1 : ℚ)) =
        1 - (if c=x then 1 else 0) - (if c=y then 1 else 0) := by
      by_cases hc : c=x
      · simp [hc,h]
      · by_cases hy : c=y <;> simp [hc,hy,Ne.symm h]
    simp [e, h, sum_sub_distrib]
    ring


private theorem cExtra (a b : K) (ha : a ≠ 0) (ht : (2:K) ≠ 0) :
    (∑ c : K, sixExtra a b c) =
      (if rootCoord a ha ht b = 0 then 0 else (Fintype.card K : ℚ)-2) +
      (if (rootCoord a ha ht b)^2+1 = 0 then 1 else 0) := by
  have hz : rootCoord a ha ht b = 0 ↔ a^2=2*b := by
    change 2*b/a^2-1 = 0 ↔ _
    rw [sub_eq_zero,div_eq_iff (pow_ne_zero _ ha),one_mul,eq_comm]
  by_cases hb : a^2 = 2*b
  · simp [sixExtra,hb,hz.mpr hb]
  have h (c : K) : a^3-2*a*b+2*c = 0 ↔ c = a*b-a^3/2 := by
    have e : a^3-2*a*b+2*c = 2*(c-(a*b-a^3/2)) := by
      field_simp
      ring
    rw [e,mul_eq_zero_iff_left ht,sub_eq_zero]
  simp only [sixExtra,hb,false_or,h,omitTwo,hz,if_false,double_iff a b ha ht]


/-- The number of regular pairs with a second distinct root at the critical v. -/
theorem six_extra_sum (a : K) (ha : a ≠ 0) :
    (∑ b : K, ∑ c : K, sixExtra a b c) =
      let q : ℚ := Fintype.card K
      if (2:K)=0 then q*(q-1) else (q-1)*(q-2) + minusOneRoots K := by
  dsimp only
  by_cases ht : (2:K) = 0
  · simp only [sixExtra,ht,zero_mul,sub_zero,add_zero,pow_ne_zero 2 ha,pow_ne_zero 3 ha,
      or_self,if_false,if_true,six_sum_cases,sum_const,card_univ,nsmul_eq_mul,zero_add,mul_one]
  rw [if_neg ht]
  let f (x : K) := (if x=0 then 0 else (Fintype.card K : ℚ)-2) +
      (if x^2+1=0 then (1:ℚ) else 0)
  simp only [fun b => cExtra a b ha ht]
  rw [show (∑ b, f (rootCoord a ha ht b)) = ∑ x, f x from Equiv.sum_comp _ f]
  simp only [f,sum_add_distrib,six_sum_cases,zero_add,minusOneRoots,
    Nat.card_eq_fintype_card,Fintype.card_subtype,sum_boole]

end Anzis.Joint
