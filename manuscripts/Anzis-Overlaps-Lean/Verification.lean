import JointCoeffEvent
import JointOddLastPayoff
import JointPivot2121
import JointRemaining
import JointTerminalScales
import JointSharpMargin
import Statement

/-!
# Proofs and explicit dependencies

The weighted comparisons and small-group theorem below are unconditional.
The all-width result accepts two controls or the four remaining estimates. The last theorem
is an equivalence, with neither universal statement assumed as an axiom.
-/

namespace Anzis.Overlaps
variable (K : Type) [Field K] [Fintype K]

theorem endpoint : Endpoint K :=
  fun S k p y δ => Weighted.theorem1 K S k p y δ

theorem cutoffs : AllCutoffs K :=
  fun _ k p y h u => Weighted.shifted_cutoff K k p y h u

theorem small_groups : SmallGroups K := by
  intro n L p d gs hs hn hp he
  exact Relations.independent_groups_two K n L p d gs hs hn hp he

/-- Conditional on the stochastic estimates, not on the desired comparisons. -/
theorem paired_of_controls (he : Joint.EvenControl K) (ho : Joint.OddControl K) :
    Paired K := by
  obtain ⟨a,b,c⟩ := Joint.paired_reduction K he ho
  exact ⟨a,b,c,(Joint.two_exact K).2⟩

/-- Short comparisons and conditional continuations on retained prefixes
suffice. Widths five and six need no additional hypotheses. -/
theorem paired_of_remaining (he : Joint.EvenRemaining K) (ho : Joint.OddRemaining K)
    (hE : Joint.EvenContinuation K) (hO : Joint.OddContinuation K) :
    Paired K := by
  obtain ⟨a,b⟩ := Joint.controls_of_remaining K he ho hE hO
  exact paired_of_controls K a b

theorem general_iff_compensation : GeneralBound K ↔ Compensation K := by
  constructor
  · intro h S k p y hz hs hm hp
    exact (Weighted.theorem1 K S k p y 1 (by decide) hs hm hp).2.2.mp (h S k p y hz hs hm hp)
  · intro h S k p y hz hs hm hp
    exact (Weighted.theorem1 K S k p y 1 (by decide) hs hm hp).2.2.mpr (h S k p y hz hs hm hp)

end Anzis.Overlaps

-- The build audits every named result together. Print a few separately here.
#print axioms Anzis.Joint.sharp_through_six
#print axioms Anzis.Overlaps.paired_of_remaining
#print axioms Anzis.Overlaps.general_iff_compensation
