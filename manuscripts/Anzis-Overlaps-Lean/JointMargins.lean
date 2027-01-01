import JointSixBounds
import JointFiveBounds

/-!
# A common margin over the three-factor benchmark

These comparisons are restricted to the stated repeated-pair
prescriptions. They impose no bound on the order or characteristic.
-/
noncomputable section
namespace Anzis.Joint

variable (K : Type*) [Field K] [Fintype K]

/-- At five rows the entire excess factors into three positive terms. -/
theorem five_over_three :
    prob K 5 2 10 - B (Fintype.card K) 3 =
      let t := (Fintype.card K : ℚ)⁻¹
      t^4*(1-t)*(2-t) := by
  rw [five_exact]
  simp only [B,one_div,inv_pow]
  ring

/-- The six-row count has a uniform margin, including fields of order two. -/
theorem six_over_three :
    let t := (Fintype.card K : ℚ)⁻¹
    t^4*(1-t) ≤ prob K 6 2 11 - B (Fintype.card K) 3 := by
  dsimp only
  apply le_trans _ (sub_le_sub (six_uniform K) (le_refl (B (Fintype.card K) 3)))
  simp only [B,one_div,inv_pow]
  exact le_of_eq (by ring)

/-- Common positive margin for both widths, including the complementary
one-free-digit prescription at width six. -/
theorem common_three_margin :
    let t := (Fintype.card K : ℚ)⁻¹
    let B₃ := B (Fintype.card K) 3
    let m := t^4*(1-t)
    0 < m ∧ B₃+m < prob K 5 2 10 ∧ B₃+m < prob K 6 1 10 ∧ B₃+m ≤ prob K 6 2 11 := by
  intro t B₃ m
  have hq : (1:ℚ) < Fintype.card K := by exact_mod_cast Fintype.one_lt_card (α := K)
  have ht : t < 1 := inv_lt_one_of_one_lt₀ hq
  have ht0 : 0 < t := by unfold t; positivity
  have hm : 0 < m := mul_pos (by positivity) (by linarith)
  have h5 : B₃+m < prob K 5 2 10 := by
    rw [add_comm,← lt_sub_iff_add_lt,show prob K 5 2 10 - B₃ = m*(2-t) from five_over_three K]
    exact lt_mul_of_one_lt_right hm (by linarith)
  refine ⟨hm,h5,?_,?_⟩
  · exact h5.trans_eq (prob_complementary K 2).symm
  · rw [add_comm,← le_sub_iff_add_le]
    exact six_over_three K

end Anzis.Joint
