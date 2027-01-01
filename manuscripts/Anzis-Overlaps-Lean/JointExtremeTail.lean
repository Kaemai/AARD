import JointExtremeProfile

/-!
# Extremes on every finite field

The four degrees add up to 8s+6 and have distinct residues. Summing
signed ceilings recovers n-2s. Summing their positive parts recovers
the exact nullity. The discrepancy of the two sums detects the upper
tail and the lower tail is detected by a positive nullity.
-/

namespace Anzis.Joint

open Finset
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] (s : ℕ) (x : Fin (4*s-1) → K)

private theorem degree_arith (a b c d s : ℕ)
    (ha : a%4 = 0) (hb : b%4 = 1) (hc : c%4 = 2) (hd : d%4 = 3)
    (ua : a ≤ 4*s) (ub : b ≤ 4*s+1) (uc : c ≤ 4*s+2) (ud : d ≤ 4*s+3)
    (h : 4*s-2*s = (4*s+3-a)/4 + (4*s+3-b)/4 + (4*s+3-c)/4 + (4*s+3-d)/4) :
    a+b+c+d = 8*s+6 := by
  have h₀ : (4*s+3-a)/4 = s-a/4 := by omega
  have h₁ : (4*s+3-b)/4 = s-b/4 := by omega
  have h₂ : (4*s+3-c)/4 = s-c/4 := by omega
  have h₃ : (4*s+3-d)/4 = s-d/4 := by omega
  rw [h₀,h₁,h₂,h₃] at h
  omega

theorem leastDegree_sum : ∑ a : Fin 4, leastDegree s x a = 8*s + 6 := by
  have h := prefix_nullity s x (4*s)
  rw [prefix_full,Fin.sum_univ_four] at h
  rw [Fin.sum_univ_four]
  exact degree_arith _ _ _ _ _ (leastDegree_mod s x 0) (leastDegree_mod s x 1)
    (leastDegree_mod s x 2) (leastDegree_mod s x 3)
    (leastDegree_le s x 0) (leastDegree_le s x 1)
    (leastDegree_le s x 2) (leastDegree_le s x 3) h

private theorem signed_arith (a b c d s n : ℕ)
    (ha : a%4 = 0) (hb : b%4 = 1) (hc : c%4 = 2) (hd : d%4 = 3)
    (h : a+b+c+d = 8*s+6) :
    ((n:ℤ)+3-a)/4 + ((n:ℤ)+3-b)/4 + ((n:ℤ)+3-c)/4 + ((n:ℤ)+3-d)/4 = n-2*(s:ℤ) := by
  have hm : n%4=0 ∨ n%4=1 ∨ n%4=2 ∨ n%4=3 := by omega
  rcases hm with hm|hm|hm|hm <;> omega

/-- The signed ceiling at a cutoff n for a particular residue. -/
def signedCeiling (n : ℕ) (a : Fin 4) : ℤ := ((n:ℤ)+3-leastDegree s x a)/4

theorem signedCeiling_sum (n : ℕ) : ∑ a, signedCeiling s x n a = (n:ℤ)-2*s := by
  have h := leastDegree_sum s x
  rw [Fin.sum_univ_four] at h ⊢
  exact signed_arith _ _ _ _ s n (leastDegree_mod s x 0) (leastDegree_mod s x 1)
    (leastDegree_mod s x 2) (leastDegree_mod s x 3) h

omit [Fintype K] in
theorem prefix_nullity_signed (n : ℕ) :
    (n:ℤ) - prefixRank s n x = ∑ a, max 0 (signedCeiling s x n a) := by
  have hu : prefixRank s n x ≤ n := Matrix.rank_le_width _
  rw [← Int.natCast_sub hu, prefix_nullity, Nat.cast_sum]
  refine sum_congr rfl fun a _ => ?_
  unfold signedCeiling
  omega

theorem upper_degree_iff (n : ℕ) :
    prefixRank s n x < 2*s ↔ ∃ a, n+3 < leastDegree s x a := by
  have h := prefix_nullity_signed s x n
  have h' := signedCeiling_sum s x n
  constructor
  · intro hr
    by_contra! no
    have nn (a : Fin 4) : 0 ≤ signedCeiling s x n a := by
      unfold signedCeiling
      have := no a
      omega
    simp_rw [max_eq_right (nn _)] at h
    omega
  · rintro ⟨a,ha⟩
    have strict : ∑ i, signedCeiling s x n i < ∑ i, max 0 (signedCeiling s x n i) := by
      apply sum_lt_sum (fun _ _ => le_max_right _ _)
      refine ⟨a,mem_univ a,?_⟩
      unfold signedCeiling
      omega
    omega

omit [Fintype K] in
theorem lower_degree_iff (n : ℕ) :
    prefixRank s n x < n ↔ ∃ a, leastDegree s x a < n := by
  have h := prefix_nullity s x n
  constructor
  · intro hr
    by_contra! no
    have hz (a : Fin 4) : (n+3-leastDegree s x a)/4 = 0 := by
      have := no a
      omega
    simp only [hz,sum_const_zero] at h
    omega
  · rintro ⟨a,ha⟩
    have low := single_le_sum (f := fun i => (n+3-leastDegree s x i)/4)
      (fun i _ => Nat.zero_le _) (mem_univ a)
    dsimp only at low
    omega

/-- The random degrees centered at the number of tests performed. -/
def centeredDegree (a : Fin 4) : ℤ := (leastDegree s x a:ℤ)-2*s

theorem extreme_degree_iff (b : ℕ) :
    extremeEvent s b x ↔ ∃ a, centeredDegree s x a < -(b:ℤ) ∨
      3 + (b:ℤ) < centeredDegree s x a := by
  rw [extremeEvent,lower_degree_iff,upper_degree_iff,← exists_or]
  apply exists_congr
  intro a
  unfold centeredDegree
  omega

/-- The extreme-degree inequality on the original uniform tape, with
all denominators cleared. No hypothesis on pivots is used. -/
theorem extreme_degree_bound (K : Type*) [Field K] [Fintype K] (s b : ℕ) :
    Nat.card {y : Fin (4*s-1) → K // ∃ a, centeredDegree s y a < -(b:ℤ) ∨
      3 + (b:ℤ) < centeredDegree s y a} *
      (Nat.card K - 1) * Nat.card K ^ b ≤ 2 * Nat.card K ^ (4*s-1) := by
  simp_rw [← extreme_degree_iff]
  exact extreme_rank_bound K s b

end
end Anzis.Joint
