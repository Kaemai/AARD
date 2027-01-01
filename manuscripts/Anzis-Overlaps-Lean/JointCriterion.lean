import JointBounds
import JointDistribution

/-!
# The full-rank cell of the joint distribution

The incidence count can replace the experiment in the remaining even-width
estimate. This result neither computes a tape histogram nor assumes its
entries factor into products of marginal counts.
-/
noncomputable section
open Matrix
namespace Anzis.Joint

variable {K : Type*} [Field K]

theorem success_cell (r : ℕ) (x : Fin (4*r-1) → K) :
    (windows (2*r) 2 x).det ≠ 0 ↔ (fun j => (tests r x j).rank) = rows r := by
  have all (j : Fin 4) : (tests r x j).rank = rows r j ↔
      LinearIndependent K (tests r x j).row := by
    rw [rank_eq_finrank_span_row, linearIndependent_iff_card_eq_finrank_span,
      Fintype.card_fin,eq_comm, Set.finrank]
  rw [← isUnit_iff_ne_zero, ← isUnit_iff_isUnit_det, ← linearIndependent_rows_iff_isUnit]
  constructor
  · intro h
    funext j
    apply (all j).mpr
    apply h.comp (pick r j)
    intro a b he
    have he' := congrArg Fin.val he
    simp only [pick] at he'
    apply Fin.ext
    split at he' <;> omega
  · intro h
    have hstack := (all 2).mp (congrFun h 2)
    exact hstack

/-- Exact finite-field probability as a single entry of the four-rank formula. -/
theorem prob_rank_formula (K : Type*) [Field K] [Fintype K] (r : ℕ) :
    prob K (2*r) 2 (4*r-1) = (rankFormula K r (rows r) : ℚ) / (Fintype.card K : ℚ)^(4*r-1) := by
  rw [← joint_rank_formula, Int.cast_natCast]
  unfold prob
  rw [Nat.card_congr (Equiv.subtypeEquivRight (success_cell (K := K) r))]

theorem even_control_iff (K : Type*) [Field K] [Fintype K] :
    EvenControl K ↔ ∀ r : ℕ, 3 ≤ r →
      evenBound (Fintype.card K) r * (Fintype.card K : ℚ)^(4*r-1) ≤ rankFormula K r (rows r) := by
  unfold EvenControl
  apply forall_congr'
  intro r
  rw [prob_rank_formula, le_div_iff₀ (by positivity)]

end Anzis.Joint
