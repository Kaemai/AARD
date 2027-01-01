import Statement

/-!
# Proofs and explicit dependencies

The weighted comparisons and small-group theorem below are unconditional.
The repeated-pair theorem has two additional hypotheses. The last theorem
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

theorem general_iff_compensation : GeneralBound K ↔ Compensation K := by
  constructor
  · intro h S k p y hz hs hm hp
    exact (Weighted.theorem1 K S k p y 1 (by decide) hs hm hp).2.2.mp (h S k p y hz hs hm hp)
  · intro h S k p y hz hs hm hp
    exact (Weighted.theorem1 K S k p y 1 (by decide) hs hm hp).2.2.mpr (h S k p y hz hs hm hp)

end Anzis.Overlaps

#print axioms Anzis.Overlaps.endpoint
#print axioms Anzis.Weighted.insertion_loss
#print axioms Anzis.Overlaps.cutoffs
#print axioms Anzis.Weighted.theorem6
#print axioms Anzis.Weighted.positive_iff
#print axioms Anzis.Weighted.run_square
#print axioms Anzis.Weighted.square_iff_sum
#print axioms Anzis.Weighted.combined_sufficient
#print axioms Anzis.Weighted.prescribed_wide
#print axioms Anzis.Weighted.completed_wide
#print axioms Anzis.Overlaps.small_groups
#print axioms Anzis.Relations.prescribed_by_rank
#print axioms Anzis.Relations.independent_groups_two
#print axioms Anzis.Relations.matrix_gain
#print axioms Anzis.Joint.joint_rank_formula
#print axioms Anzis.Joint.prob_rank_formula
#print axioms Anzis.Joint.mismatch_bound
#print axioms Anzis.Joint.odd_iff_oneFree
#print axioms Anzis.Joint.initial_strict
#print axioms Anzis.Joint.four_two_bound
#print axioms Anzis.Joint.evenBound_gt
#print axioms Anzis.Joint.oddBound_gt
#print axioms Anzis.Overlaps.paired_of_controls
#print axioms Anzis.Overlaps.general_iff_compensation
