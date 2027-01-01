import JointFive
import JointBounds

/-! Consequences of the five-row count for Sections 9 and 10. -/
noncomputable section
namespace Anzis.Joint
variable (K : Type*) [Field K] [Fintype K]

/-- Two complete pairs and a final singleton. -/
theorem five_exact :
    prob K 5 2 10 = let t := (Fintype.card K : ℚ)⁻¹
      1-t-t^2+3*t^4-2*t^5 := by
  have hq : (Fintype.card K : ℚ) ≠ 0 := by positivity
  rw [prob, five_count]
  dsimp only
  field_simp
  ring

/-- Complementation gives the same answer for three pairs with one free digit. -/
theorem six_one_exact :
    prob K 6 1 10 = let t := (Fintype.card K : ℚ)⁻¹
      1-t-t^2+3*t^4-2*t^5 := by
  exact (prob_complementary K 2).trans (five_exact K)

/-- The polynomial estimate has slack q^(-4). The binary estimate is exact. -/
theorem five_slack :
    prob K 5 2 10 - oddBound (Fintype.card K) 2 =
      if Fintype.card K = 2 then 0 else (Fintype.card K : ℚ)⁻¹^4 := by
  rw [five_exact]
  have hq : (Fintype.card K : ℚ) ≠ 0 := by positivity
  by_cases h : Fintype.card K = 2
  · norm_num [h,oddBound]
  · simp only [oddBound, h, if_false, odd2]
    field_simp
    ring

theorem five_control :
    oddBound (Fintype.card K) 2 ≤ prob K 5 2 10 := by
  rw [← sub_nonneg, five_slack]
  split <;> positivity

theorem five_six_strict :
    B (Fintype.card K) 5 < prob K 5 2 10 ∧ B (Fintype.card K) 5 < prob K 6 1 10 := by
  have h := lt_of_lt_of_le (oddBound_gt _ 2 Fintype.one_lt_card (by decide)) (five_control K)
  exact ⟨h,(prob_complementary K 2).symm ▸ h⟩

/-- No estimate at widths three or five has to be supplied. -/
theorem odd_control_iff_from_three :
    OddControl K ↔ ∀ u : ℕ, 3 ≤ u →
      oddBound (Fintype.card K) u ≤ prob K (2*u+1) 2 (4*u+2) := by
  refine ⟨fun H u hu => H u (by omega), fun H u hu => ?_⟩
  rcases eq_or_lt_of_le hu with e | h
  · subst u
    exact five_control K
  exact H u h

end Anzis.Joint
