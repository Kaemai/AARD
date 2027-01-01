import JointExtremeDegrees

/-!
# The dimension profile at every cutoff

For the canonical degrees the truncated ceilings count all redundant
columns before the cutoff. Column rank at width 4s is known exactly.
This fixes the degree sum and yields the extreme-degree tail bound.
-/

namespace Anzis.Joint

open Finset
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] (s : ℕ) (x : Fin (4*s-1) → K)

private theorem one_step_count (d n : ℕ) :
    (n+1+3-d)/4 = (n+3-d)/4 + if n%4 = d%4 ∧ d ≤ n then 1 else 0 := by
  split <;> omega

/-- The nullity at every input width, including widths bigger than 4s.
Natural subtraction implements the positive part of each ceiling. -/
theorem prefix_nullity (n : ℕ) :
    n - prefixRank s n x = ∑ a : Fin 4, (n+3-leastDegree s x a)/4 := by
  induction n with
  | zero =>
    have hz (a : Fin 4) : (0+3-leastDegree s x a)/4 = 0 := by omega
    simp only [hz, Nat.zero_sub, sum_const_zero]
  | succ n ih =>
    let i : Fin 4 := ⟨n%4, by omega⟩
    have hu (a : Fin 4) :
        (n+1+3-leastDegree s x a)/4 = (n+3-leastDegree s x a)/4 +
          if i = a then (if leastDegree s x i ≤ n then 1 else 0) else 0 := by
      rw [one_step_count, leastDegree_mod]
      by_cases h : i = a
      · rw [← h, if_pos rfl]
        simp [i]
      · have ne : n%4 ≠ a.val := fun e => h (Fin.ext e)
        simp [ne,h]
    have hi : prefixRank s n x ≤ n := Matrix.rank_le_width _
    rw [prefixRank_step, redundant_iff]
    simp_rw [hu]
    rw [sum_add_distrib, ← ih, sum_ite_eq, if_pos (mem_univ i)]
    dsimp only [i]
    split_ifs <;> omega

theorem prefix_full [Fintype K] :
    prefixRank s (4*s) x = 2*s := by
  have hs : StrictMono (pairedTests s) := by
    intro i j hij
    unfold pairedTests pairStart
    omega
  have hb : ∀ i, pairedTests s i ≤ 4*s-1 := by
    intro i
    unfold pairedTests pairStart
    omega
  have cut : ∀ i, pairedTests s i < 4*s ↔ i.val < 2*s := by
    intro i
    unfold pairedTests pairStart
    omega
  have tot := sampled_moment K _ hs hb le_rfl cut
  rw [Nat.sub_self,zero_mul,add_zero] at tot
  have hq : 1 < Nat.card K := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  have sum_one : ∑ _x : Fin (4*s-1) → K, (1 : ℕ) = Nat.card K ^ (4*s-1) := by
    simp [Fintype.card_fun]
  by_contra ne
  have strict : ∑ _x : Fin (4*s-1) → K, (1 : ℕ) <
      ∑ y : Fin (4*s-1) → K, Nat.card K ^ (2*s-(sampled (4*s) (pairedTests s) y).rank) := by
    apply sum_lt_sum
    · intro _ _
      exact Nat.one_le_pow _ _ (by omega)
    · refine ⟨x,mem_univ x,?_⟩
      unfold prefixRank at ne
      have ub := (sampled (4*s) (pairedTests s) x).rank_le_height
      exact one_lt_pow₀ hq (by omega)
  rw [sum_one,tot] at strict
  exact (lt_irrefl _) strict

end
end Anzis.Joint
