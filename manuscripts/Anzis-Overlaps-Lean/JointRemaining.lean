import JointFiveBounds
import JointSixBounds
import JointExtremeControls

/-! All prescriptions of Theorem 1 through width six, and a
fixed-horizon sufficient condition for every remaining width. -/
namespace Anzis.Joint

variable (K : Type*) [Field K] [Fintype K]

/-- The repeated-pair theorem through six rows. -/
theorem through_six :
    B (Fintype.card K) 2 < prob K 2 2 3 ∧
    prob K 2 1 2 = B (Fintype.card K) 1 ∧
    B (Fintype.card K) 3 < prob K 3 2 6 ∧
    B (Fintype.card K) 4 < prob K 4 2 7 ∧
    B (Fintype.card K) 3 < prob K 4 1 6 ∧
    B (Fintype.card K) 5 < prob K 5 2 10 ∧
    B (Fintype.card K) 6 < prob K 6 2 11 ∧
    B (Fintype.card K) 5 < prob K 6 1 10 := by
  obtain ⟨h2,_,h3,h4⟩ := initial_strict K
  exact ⟨h2,(two_exact K).2,h3,four_two_strict K,h4,(five_six_strict K).1,
    six_strict K,(five_six_strict K).2⟩

/-- Remaining even short comparisons, 4 through 9 or 4 through 11 pairs. -/
def EvenRemaining : Prop :=
  ∀ r : ℕ, 4 ≤ r → r < (if Fintype.card K = 2 then 10 else 12) →
    evenBound (Fintype.card K) r ≤ prob K (2*r) 2 (4*r-1)

/-- Remaining odd short comparisons, 3 through 7 pairs followed by one row. -/
def OddRemaining : Prop :=
  ∀ u : ℕ, 3 ≤ u → u ≤ 7 →
    oddBound (Fintype.card K) u ≤ prob K (2*u+1) 2 (4*u+2)

theorem remaining_even_iff : EvenShort K ↔ EvenRemaining K := by
  refine ⟨fun h r hr => h r (by omega), fun h r hr hu => ?_⟩
  rcases eq_or_lt_of_le hr with e | h'
  · subst r; exact six_control K
  exact h r h' hu

theorem remaining_odd_iff : OddShort K ↔ OddRemaining K := by
  refine ⟨fun h u hu => h u (by omega), fun h u hu hr => ?_⟩
  rcases eq_or_lt_of_le hu with e | h'
  · subst u; exact five_control K
  exact h u h' hr

theorem controls_of_remaining (he : EvenRemaining K) (ho : OddRemaining K)
    (hE : EvenContinuation K) (hO : OddContinuation K) :
    EvenControl K ∧ OddControl K :=
  ⟨even_control_of_prefixes K ((remaining_even_iff K).mpr he) hE,
    odd_control_of_prefixes K ((remaining_odd_iff K).mpr ho) hO⟩

end Anzis.Joint
