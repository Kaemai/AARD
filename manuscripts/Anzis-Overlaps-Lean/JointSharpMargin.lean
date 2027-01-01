import JointMargins
import Mathlib.FieldTheory.Finite.Basic

/-!
# Sharp uniform excess over B₃ for the eight repeated-pair tests through width six
-/

noncomputable section
namespace Anzis.Joint
variable (K : Type*) [Field K] [Fintype K]

/-- The proposed common lower endpoint, as a function of the field order. -/
def sharpFloor (q : ℚ) := B q 3 + 11/9 * (q⁻¹^4 * (1-q⁻¹))

theorem six_ternary (h : Fintype.card K = 3) :
    prob K 6 2 11 = sharpFloor (Fintype.card K) := by
  have h3 := Nat.cast_card_eq_zero K
  rw [h,Nat.cast_ofNat] at h3
  have h2 : (2:K) ≠ 0 := by
    intro e
    exact one_ne_zero (α := K) (calc
      1 = (3:K) - 2 := by ring
      _ = 0 := by rw [h3,e,sub_zero])
  have hr : minusOneRoots K = 0 := by
    apply Nat.card_eq_zero.mpr
    left
    refine ⟨fun ⟨x,hx⟩ => ?_⟩
    have hx0 : x ≠ 0 := by
      intro e
      rw [e] at hx
      norm_num at hx
    have hx1 := FiniteField.pow_card_sub_one_eq_one x hx0
    rw [h,show 3-1 = (2:ℕ) by decide] at hx1
    rw [hx1,one_add_one_eq_two] at hx
    exact h2 hx
  rw [six_exact]
  dsimp only
  rw [if_neg h2,hr,h]
  norm_num [sharpFloor,B]

private theorem inverse_half :
    (Fintype.card K : ℚ)⁻¹ ≤ 1/2 := by
  have h : (2:ℚ) ≤ Fintype.card K :=
    by exact_mod_cast (show 2 ≤ Fintype.card K from Fintype.one_lt_card)
  rw [← one_div]
  exact one_div_le_one_div_of_le (by norm_num) h

/-- The arithmetic term in odd characteristic cannot reduce the margin.
The no-root case in order three attains it. -/
theorem six_nonternary (h : Fintype.card K ≠ 3) :
    sharpFloor (Fintype.card K) < prob K 6 2 11 := by
  let t := (Fintype.card K : ℚ)⁻¹
  have ht : t ≤ 1/2 := inverse_half K
  have ht0 : 0 < t := by unfold t; positivity
  have hm : 0 < t^4*(1-t) := mul_pos (by positivity) (by linarith)
  rw [six_exact]
  dsimp only
  apply sub_pos.mp
  split
  · have hg : 0 < 3-2*t-11/9 := by linarith
    convert mul_pos hm hg using 1
    simp only [sharpFloor,B,one_div,inv_pow,t]
    ring
  · rename_i hc
    have hq : 4 ≤ Fintype.card K := by
      have h1 : 1 < Fintype.card K := Fintype.one_lt_card
      have h2 : Fintype.card K ≠ 2 := by
        intro e
        have h' := Nat.cast_card_eq_zero K
        rw [e,Nat.cast_ofNat] at h'
        exact hc h'
      omega
    have ht4 : t ≤ 1/4 := by
      unfold t
      rw [← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hq)
    have hh : (3:ℚ)/4*(1/2) ≤ (1-t)*(1-2*t) :=
      mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
    have hg : 0 < 1+(1-t)*(1-2*t)+(minusOneRoots K:ℚ)*t^2-11/9 := by
      have he : 0 ≤ (minusOneRoots K:ℚ)*t^2 := by positivity
      linarith
    convert mul_pos hm hg using 1
    simp only [sharpFloor,B,one_div,inv_pow,t]
    ring

/-- Strict in seven cases. The eighth has equality exactly in order three. -/
theorem sharp_through_six :
    let c := sharpFloor (Fintype.card K)
    c < prob K 2 2 3 ∧ c < prob K 2 1 2 ∧ c < prob K 3 2 6 ∧
    c < prob K 4 2 7 ∧ c < prob K 4 1 6 ∧ c < prob K 5 2 10 ∧
    c < prob K 6 1 10 ∧ c ≤ prob K 6 2 11 ∧
    (prob K 6 2 11 = c ↔ Fintype.card K = 3) := by
  intro c
  let t := (Fintype.card K : ℚ)⁻¹
  have ht : t ≤ 1/2 := inverse_half K
  have ht0 : 0 < t := by unfold t; positivity
  have ht1 : 0 < 1-t := by linarith
  have hb : c < B (Fintype.card K) 2 := by
    have hg : 0 < 1-t^2-11/9*t := by nlinarith
    apply sub_pos.mp
    convert mul_pos (mul_pos (pow_pos ht0 3) ht1) hg using 1
    simp only [c,sharpFloor,B,one_div,inv_pow,t]
    ring
  have hq : (1:ℚ) < Fintype.card K := by exact_mod_cast Fintype.one_lt_card (α := K)
  have ha := lt_trans hb (B_step _ hq 1)
  have hf : c < prob K 5 2 10 := by
    unfold c sharpFloor
    rw [add_comm,← lt_sub_iff_add_lt,five_over_three]
    dsimp only
    rw [mul_comm (11/9:ℚ)]
    exact mul_lt_mul_of_pos_left (show 11/9 < 2-t by linarith) (mul_pos (pow_pos ht0 4) ht1)
  refine ⟨ha.trans_eq (two_exact K).1.symm,ha.trans_eq (two_exact K).2.symm,
    hb.trans_eq (three_exact K).symm,hb.trans_le (four_two_bound K),
    hb.trans_eq (four_exact K).symm,hf,hf.trans_eq (prob_complementary K 2).symm,?_⟩
  by_cases h : Fintype.card K = 3
  · exact ⟨(six_ternary K h).symm.le,iff_of_true (six_ternary K h) h⟩
  · exact ⟨(six_nonternary K h).le,iff_of_false (six_nonternary K h).ne' h⟩

end Anzis.Joint
