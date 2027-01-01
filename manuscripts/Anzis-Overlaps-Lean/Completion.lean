import WideCore
import RelationsGroups

/-!
# Completing a core by independent singletons and pairs

This connects Section 6 of Weighted Extensions to the group calculation
in Polynomial Relations. The count of incoming groups is unrestricted.
-/

noncomputable section
namespace Anzis.Weighted

/-- All three papers use the same independent-square probability. -/
theorem bench_eq (K : Type) [Fintype K] (k : ℕ) :
    Relations.bench (Fintype.card K) k = Joint.B (order K) k := by
  rw [← benchmark_eq]
  simp only [Relations.bench,B,order,inv_pow,one_div]

/-- Sample the core on one prescribed tape. Conditional on full row rank,
continue with fresh tapes, one per group. A zero represents a singleton,
a positive d represents two windows whose starts differ by d. -/
def completed (K : Type) [Field K] [Fintype K] (S : Finset ℕ)
    (k p n : ℕ) (ds : List ℕ) : ℚ :=
  avg (fun x : Tape K n =>
    let C := rows S k p x
    bit (full C) * Relations.completion ds (Submodule.span K (Set.range C.row)))

/-- Any strict core comparison passes to the completed square. -/
theorem core_transfer (K : Type) [Field K] [Fintype K] (S : Finset ℕ)
    (k p n : ℕ) (ds : List ℕ) (hd : S.card + Relations.rows ds = k) :
    Joint.B (order K) (k-S.card) * success K S k p n ≤ completed K S k p n ds := by
  rw [show k-S.card = Relations.rows ds by omega, ← bench_eq]
  unfold success completed
  rw [← avg_smul]
  apply avg_mono
  intro x
  by_cases h : full (rows S k p x)
  · simp only [bit_true h, one_mul, mul_one]
    apply Relations.completion_lower
    rw [← Matrix.rank_eq_finrank_span_row, (full_rank _).mp h, Fintype.card_coe, hd]
  · simp [h]

/-- Positive-prescription branch of the completion corollary. The width
may equal twice the height of the overlapping core. -/
theorem completed_wide (K : Type) [Field K] [Fintype K] (S : Finset ℕ)
    (k p n : ℕ) (ds : List ℕ) (hd : S.card + Relations.rows ds = k)
    (hw : 2*S.card ≤ k) (hp : 0 < p) (hp' : p < k)
    (hz : 0 ∈ S) (hn : ∀ i ∈ S, i+k ≤ n) :
    B K k < completed K S k p n ds := by
  rw [benchmark_eq]
  apply lt_of_lt_of_le _ (core_transfer K S k p n ds hd)
  rw [mul_comm]
  exact (div_lt_iff₀ (Joint.B_pos _ (one_lt_order K) _)).mp
    (prescribed_wide K S k p n hw hp hp' hz hn)

end Anzis.Weighted
