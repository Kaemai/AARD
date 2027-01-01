import Mathlib.Tactic.Tauto
import JointFiveDet
import JointWindows
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators

/-!
# Direct count at five rows

Clear the two prescribed pivots. The last row of the remaining three
by three matrix has two fresh coordinates. Its last coordinate is
shared with the earlier rows, so the exceptional branch is counted
separately. All counts refer to the original ten random digits.
-/

noncomputable section
namespace Anzis.Joint

open Matrix Finset
open scoped Classical

variable {K : Type*} [Field K]

private def lastDiag (a b c u v : K) :=
  u - a*v + c*(c + a^3 - 2*a*b)

private def middle (a b c d u : K) :=
  u + (d-c*a)*b + c*c

private def smallDet (a b c d u v w i j : K) :=
  let z := lastDiag a b c u v
  let f := middle a b c d u
  (b*w-c*u)*i + (c*v-b*z)*j + f*(u*z-v*w)

private abbrev Digits (K : Type*) := K × K × K × K × K × K × K × K × K × K

private def fivePack (a d h b c v u w i j : K) : Fin 10 → K :=
  let e := v+(d-c*a)*a+c*b
  let f := middle a b c d u
  let g := w+(e-d*a)*b+d*c
  ![a,b,c,d,e,f,g,h,i+(h-g*a)*a+g*b,j+(h-g*a)*b+g*c]

private theorem detFive (a d h b c v u w i j : K) :
    (windows 5 2 (fivePack a d h b c v u w i j)).det = smallDet a b c d u v w i j := by
  unfold fivePack
  rw [detFiveRaw]
  unfold smallDet middle lastDiag
  ring


private def fiveChart (K : Type*) [Field K] : Digits K ≃ (Fin 10 → K) where
  toFun := fun ⟨a,d,h,b,c,v,u,w,i,j⟩ => fivePack a d h b c v u w i j
  invFun x := (x 0, x 3, x 7, x 1, x 2,
    x 4 - x 2*x 1 - (x 3-x 2*x 0)*x 0,
    x 5 - x 2*x 2 - (x 3-x 2*x 0)*x 1,
    x 6 - x 3*x 2 - (x 4-x 3*x 0)*x 1,
    x 8 - x 6*x 1 - (x 7-x 6*x 0)*x 0,
    x 9 - x 6*x 2 - (x 7-x 6*x 0)*x 1)
  left_inv := by
    rintro ⟨a,d,h,b,c,v,u,w,i,j⟩
    simp [fivePack, middle]
  right_inv x := by
    funext i
    fin_cases i <;> simp [fivePack, middle]

private def hit (x : K) : ℚ := if x = 0 then 0 else 1

variable [Fintype K]

omit [Field K] in
private theorem sumAway (y : K) (a b : ℚ) :
    (∑ x : K, if x = y then a else b) = a + ((Fintype.card K : ℚ)-1)*b := by
  have f (x : K) : (if x = y then a else b) = (if x = y then a-b else 0) + b := by
    split <;> ring
  simp only [f, sum_add_distrib, sum_ite_eq', mem_univ, if_true, sum_const, card_univ,
    nsmul_eq_mul]
  ring

private theorem sumAffine (a b : K) (ha : a ≠ 0) :
    (∑ x : K, hit (a*x+b)) = (Fintype.card K : ℚ)-1 := by
  have h (x : K) : a*x+b = 0 ↔ x = -b/a := by
    rw [eq_div_iff ha, mul_comm x a, eq_neg_iff_add_eq_zero]
  simp only [hit, h, sumAway, zero_add, mul_one]


private theorem lastSum (A B C : K) (hz : A = 0 → B = 0 → C = 0) :
    (∑ i : K, ∑ j : K, hit (A*i+B*j+C)) =
      if A = 0 ∧ B = 0 then 0 else (Fintype.card K : ℚ) * (Fintype.card K-1 : ℚ) := by
  by_cases hb : B = 0
  · subst B
    by_cases ha : A = 0
    · simp [ha,hz ha rfl,hit]
    rw [sum_comm]
    simp [ha,sumAffine A C ha]
    ring
  · have e (i j : K) : A*i+B*j+C = B*j+(A*i+C) := by ring
    simp only [e, sumAffine B _ hb]
    simp [hb]
    ring

omit [Fintype K] in
private theorem oneZero (a b c d v u w : K) (h : b ≠ 0 ∨ c ≠ 0)
    (hx : b*w-c*u = 0) (hy : c*v-b*lastDiag a b c u v = 0) :
    middle a b c d u * (u*lastDiag a b c u v-v*w) = 0 := by
  suffices e : u*lastDiag a b c u v-v*w = 0 from by rw [e,mul_zero]
  rcases h with hb | hc
  · apply mul_left_cancel₀ hb
    rw [mul_zero]
    linear_combination -v*hx-u*hy
  · apply mul_left_cancel₀ hc
    rw [mul_zero]
    linear_combination -(lastDiag a b c u v)*hx-w*hy

omit [Field K] in
private theorem dropOne (x y : K) (n : ℚ) :
    (∑ i : K, ∑ j : K, if j = y ∧ i = x then (0 : ℚ) else n) =
      ((Fintype.card K : ℚ)^2 - 1) * n := by
  have h (i : K) : (∑ j : K, if j = y ∧ i = x then (0 : ℚ) else n) =
      if i = x then ((Fintype.card K : ℚ)-1)*n else Fintype.card K * n := by
    by_cases e : i = x <;> simp [e,sumAway]
  simp only [h,sumAway]
  ring


omit [Fintype K] in
private theorem uniquePair (a b c v u w : K) (hb : b ≠ 0) :
    let x := c*v/b+a*v-c*(c+a^3-2*a*b)
    b*w-c*u = 0 ∧ c*v-b*lastDiag a b c u v = 0 ↔
      w = c*x/b ∧ u = x := by
  intro x
  have hx : b*lastDiag a b c x v = c*v := by
    have e : lastDiag a b c x v = c*v/b := by unfold lastDiag x; ring
    rw [e,mul_div_cancel₀ _ hb]
  rw [sub_eq_zero, sub_eq_zero]
  constructor
  · rintro ⟨hw,hu⟩
    have H := mul_left_cancel₀ hb (hx.trans hu)
    have eq : u = x := by unfold lastDiag at H; linear_combination -H
    exact ⟨(eq_div_iff hb).mpr (by rw [mul_comm, hw,eq]), eq⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨mul_div_cancel₀ _ hb, hx.symm⟩

private theorem regularFive (a d b c : K) (h : b ≠ 0 ∨ c ≠ 0) :
    (∑ v : K, ∑ u : K, ∑ w : K, ∑ i : K, ∑ j : K, hit (smallDet a b c d u v w i j)) =
      let q : ℚ := Fintype.card K
      q * ((q^2 - 1) * (q * (q-1))) := by
  simp only [smallDet, lastSum _ _ _ (oneZero a b c d _ _ _ h)]
  by_cases hb : b = 0
  · subst b
    have hc : c ≠ 0 := h.resolve_left (not_not.mpr rfl)
    simp only [zero_mul, zero_sub, neg_eq_zero, mul_eq_zero, hc, false_or, sub_zero]
    simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
    rw [dropOne]
  · simp only [uniquePair a b c _ _ _ hb, dropOne, sum_const, card_univ, nsmul_eq_mul]


private theorem specialFive (a d : K) :
    (∑ v : K, ∑ u : K, ∑ w : K, ∑ i : K, ∑ j : K, hit (smallDet a 0 0 d u v w i j)) =
      let q : ℚ := Fintype.card K
      q^2 * (q-1) * (q + (q-1)^2) := by
  let q : ℚ := Fintype.card K
  have f (v u w i j : K) : smallDet a 0 0 d u v w i j =
      (-(u*v))*w + u^2*(u-a*v) := by
    unfold smallDet lastDiag middle
    ring
  simp only [f, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
  have hw (v u : K) : (∑ w : K, hit (-(u*v)*w+u^2*(u-a*v))) =
      if u = 0 then 0 else if v = 0 then q else q-1 := by
    by_cases hu : u = 0
    · simp [hu,hit]
    by_cases hv : v = 0
    · simp [hv,hu,hit,q]
    rw [sumAffine _ _ (neg_ne_zero.mpr (mul_ne_zero hu hv)), if_neg hu, if_neg hv]
  have hu (v : K) : (∑ u : K, ∑ w : K, hit (-(u*v)*w+u^2*(u-a*v))) =
      if v = 0 then (q-1)*q else (q-1)*(q-1) := by
    simp only [hw,sumAway]
    by_cases hv : v = 0 <;> simp [hv,q]
  simp only [hu,sumAway]
  dsimp [q]
  ring


private theorem fiveInner (a d : K) :
    (∑ b : K, ∑ c : K, ∑ v : K, ∑ u : K, ∑ w : K, ∑ i : K, ∑ j : K,
        hit (smallDet a b c d u v w i j)) =
      let q : ℚ := Fintype.card K
      q^7 - q^6 - q^5 + 3*q^3 - 2*q^2 := by
  let q : ℚ := Fintype.card K
  let E := q^2*(q-1)*(q+(q-1)^2)
  let R := q*((q^2-1)*(q*(q-1)))
  have f (b c : K) :
      (∑ v : K, ∑ u : K, ∑ w : K, ∑ i : K, ∑ j : K, hit (smallDet a b c d u v w i j)) =
        if b = 0 ∧ c = 0 then E else R := by
    split
    · next h => rw [h.1,h.2]; exact specialFive a d
    · next h => exact regularFive a d b c (by tauto)
  have g (b : K) : (∑ c : K, if b = 0 ∧ c = 0 then E else R) =
      if b = 0 then E+(q-1)*R else q*R := by
    by_cases h : b = 0 <;> simp [h,sumAway,q]
  simp only [f,g,sumAway]
  unfold E R q
  ring

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
/-- The full count, including the exceptional branch with both lag coefficients zero. -/
theorem five_count (K : Type*) [Field K] [Fintype K] :
    (Nat.card {x : Fin 10 → K // (windows 5 2 x).det ≠ 0} : ℚ) =
      let q : ℚ := Fintype.card K
      q^10 - q^9 - q^8 + 3*q^6 - 2*q^5 := by
  have f (x : Fin 10 → K) :
      (if (windows 5 2 x).det ≠ 0 then (1 : ℚ) else 0) = hit (windows 5 2 x).det := by
    simp [hit,ite_not]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← sum_boole]
  simp only [f]
  rw [← Equiv.sum_comp (fiveChart K) (fun x => hit (windows 5 2 x).det)]
  have e (a d h b c v u w i j : K) :
      (windows 5 2 (fiveChart K (a,d,h,b,c,v,u,w,i,j))).det =
        smallDet a b c d u v w i j := detFive ..
  simp only [Digits, Fintype.sum_prod_type]
  simp only [e, fiveInner, sum_const, card_univ, nsmul_eq_mul]
  ring

end Anzis.Joint
