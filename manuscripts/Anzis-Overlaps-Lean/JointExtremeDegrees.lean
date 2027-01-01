import JointExtreme
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Four canonical degree thresholds on the original tape

The first redundant column of each residue class is the lowest possible
leading degree in that class for a nonzero solution. Multiplication by
z^4 carries every such solution to another one. Consequently these four
thresholds determine the dimension at every cutoff, without assumptions
on random pivots or on the choice of a basis.
-/

namespace Anzis.Joint

open Finset Module Submodule
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] (s : ℕ) (x : Fin (4*s-1) → K)

/-- Output on the monomial of degree j. -/
def monomialColumn (j : ℕ) : Fin (2*s) → K :=
  fun i => if j ≤ pairedTests s i then tape x (pairedTests s i - j) else 0

private def earlierCols (n : ℕ) : Set (Fin (2*s) → K) :=
  {v | ∃ j < n, monomialColumn s x j = v}

/-- A solution with leading coefficient one and degree n exists exactly
when the column at n lies in the span of its predecessors. -/
def redundant (n : ℕ) : Prop :=
  monomialColumn s x n ∈ span K (earlierCols s x n)

private theorem rank_span (n : ℕ) :
    prefixRank s n x = finrank K (span K (earlierCols s x n)) := by
  unfold prefixRank
  rw [Matrix.rank_eq_finrank_span_cols]
  have eq : Set.range (sampled n (pairedTests s) x).col = earlierCols s x n := by
    ext v
    exact ⟨fun ⟨i,h⟩ => ⟨i.val,i.isLt,h⟩, fun ⟨j,h,hj⟩ => ⟨⟨j,h⟩,hj⟩⟩
  rw [eq]

theorem prefixRank_step (n : ℕ) :
    prefixRank s (n+1) x = prefixRank s n x + if redundant s x n then 0 else 1 := by
  have eq : earlierCols s x (n+1) = insert (monomialColumn s x n) (earlierCols s x n) := by
    ext v
    constructor
    · rintro ⟨j,h,rfl⟩
      rcases (Nat.lt_succ_iff.mp h).eq_or_lt with rfl | hj
      · exact Or.inl rfl
      · exact Or.inr ⟨j,hj,rfl⟩
    · rintro (rfl | ⟨j,hj,rfl⟩)
      · exact ⟨n,by omega,rfl⟩
      · exact ⟨j,by omega,rfl⟩
  rw [rank_span, rank_span, eq]
  unfold redundant
  split
  · rename_i h
    rw [span_insert_eq_span h, add_zero]
  · rename_i h
    rw [span_insert]
    let v := monomialColumn s x n
    let T := span K (earlierCols s x n)
    let U := span K ({v} : Set (Fin (2*s) → K))
    have hv : v ≠ 0 := by
      intro e
      exact h (show v ∈ T by rw [e]; exact zero_mem T)
    have hlt : T < U ⊔ T := lt_of_le_of_ne le_sup_right (by
      intro e
      exact h ((span_singleton_le_iff_mem v T).mp (show U ≤ T from e.symm ▸ le_sup_left)))
    have h₁ := finrank_lt_finrank_of_lt hlt
    have h₂ := finrank_sup_add_finrank_inf_eq U T
    have one : finrank K U = 1 := finrank_span_singleton hv
    change finrank K (U ⊔ T : Submodule K _) = finrank K T + 1
    omega

private def delay : (Fin (2*s) → K) →ₗ[K] (Fin (2*s) → K) where
  toFun v := fun i => if h : 2 ≤ i.val then v ⟨i.val-2,by omega⟩ else 0
  map_add' v w := by funext i; by_cases h : 2 ≤ i.val <;> simp [h]
  map_smul' c v := by funext i; by_cases h : 2 ≤ i.val <;> simp [h]

private theorem delay_col (n : ℕ) :
    delay s (monomialColumn s x n) = monomialColumn s x (n+4) := by
  funext i
  simp only [delay, LinearMap.coe_mk, AddHom.coe_mk]
  split
  · rename_i hi
    have eq : pairedTests s i = pairedTests s ⟨i.val-2, by omega⟩ + 4 := by
      simp only [pairedTests,pairStart]
      omega
    unfold monomialColumn
    simp only [eq, Nat.add_le_add_iff_right, Nat.add_sub_add_right]
  · unfold monomialColumn
    rw [if_neg]
    unfold pairedTests pairStart
    omega

theorem redundant_shift (n : ℕ) (h : redundant s x n) :
    redundant s x (n+4) := by
  unfold redundant
  rw [← delay_col]
  let V := span K (earlierCols s x (n+4))
  have inc : span K (earlierCols s x n) ≤ V.comap (delay s) := by
    apply span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    change delay s (monomialColumn s x j) ∈ V
    rw [delay_col]
    exact subset_span ⟨j+4, by omega, rfl⟩
  exact inc h

private theorem redundant_large (n : ℕ) (hn : 4*s ≤ n) : redundant s x n := by
  have h : monomialColumn s x n = 0 := by
    funext i
    apply if_neg
    unfold pairedTests pairStart
    omega
  unfold redundant
  rw [h]
  exact zero_mem _

private theorem hasDegree (a : Fin 4) : ∃ n, n % 4 = a.val ∧ redundant s x n :=
  ⟨4*s+a.val,by omega,redundant_large s x _ (by omega)⟩

/-- Minimum leading degree in residue class a of a nonzero solution of
the first 2s tests. -/
def leastDegree (a : Fin 4) : ℕ := Nat.find (hasDegree s x a)

theorem leastDegree_mod (a : Fin 4) : leastDegree s x a % 4 = a.val :=
  (Nat.find_spec (hasDegree s x a)).1

theorem leastDegree_le (a : Fin 4) : leastDegree s x a ≤ 4*s+a.val :=
  Nat.find_min' (hasDegree s x a) ⟨by omega, redundant_large s x _ (by omega)⟩

theorem redundant_iff (n : ℕ) :
    redundant s x n ↔ leastDegree s x ⟨n%4,by omega⟩ ≤ n := by
  let a : Fin 4 := ⟨n%4,by omega⟩
  refine ⟨fun h => Nat.find_min' (hasDegree s x a) ⟨rfl,h⟩, ?_⟩
  change leastDegree s x a ≤ n → _
  intro h
  have rep (k : ℕ) : redundant s x (leastDegree s x a + 4*k) := by
    induction k with
    | zero => exact (Nat.find_spec (hasDegree s x a)).2
    | succ k ih => rw [Nat.mul_succ, ← add_assoc]; exact redundant_shift s x _ ih
  have hm : leastDegree s x a % 4 = n%4 := leastDegree_mod s x a
  convert rep ((n-leastDegree s x a)/4) using 1
  omega

end
end Anzis.Joint
