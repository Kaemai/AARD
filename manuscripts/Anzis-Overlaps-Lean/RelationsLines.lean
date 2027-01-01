import RelationsRank

/-!
# Single polynomial relations

A nonzero row relation either misses the free part and is ruled out by the
impulse, or costs exactly one independent equation per column.
-/

open Polynomial Finset
noncomputable section
namespace Anzis.Relations

variable {K : Type*} [Field K] {m n L : ℕ}

theorem rowPoly_at (s : Fin m → ℕ) (hs : Function.Injective s)
    (u : Fin m → K) (i : Fin m) : (rowPoly s u).coeff (s i) = u i := by
  simp [rowPoly, finset_sum_coeff, coeff_C_mul_X_pow, hs.eq_iff]

theorem colPoly_at (v : Fin n → K) (j : Fin n) : (colPoly v).coeff j = v j := by
  simp [colPoly, finset_sum_coeff, coeff_C_mul_X_pow, Fin.val_inj]

/-- A rank-one tensor with nonzero factors and an admissible row factor
cannot survive the projected multiplication test. -/
theorem rank_one_excluded (s : Fin m → ℕ) (hs : Function.Injective s)
    (u : Fin m → K) (v : Fin n → K) (p : ℕ)
    (hi : ∃ i, p ≤ s i ∧ u i ≠ 0)
    (h : ∀ k : ℕ, p ≤ k → (rowPoly s u * colPoly v).coeff k = 0) :
    v = 0 := by
  obtain ⟨i,hi,hu⟩ := hi
  have hat : (rowPoly s u).coeff (s i) ≠ 0 := (rowPoly_at s hs u i).symm ▸ hu
  have hrow : rowPoly s u ≠ 0 := fun e => hat (by rw [e, coeff_zero])
  have hcol : colPoly v = 0 := by
    by_contra hn
    have hdeg : p ≤ (rowPoly s u * colPoly v).natDegree := by
      rw [natDegree_mul hrow hn]
      exact le_trans (le_trans hi (le_natDegree_of_ne_zero hat)) (Nat.le_add_right _ _)
    exact (leadingCoeff_ne_zero.mpr (mul_ne_zero hrow hn)) (h _ hdeg)
  funext j
  rw [← colPoly_at v j, hcol, coeff_zero, Pi.zero_apply]

/-- One test row, viewed as a family of length one. -/
def line (u : Fin m → K) : Fin 1 → Fin m → K := fun _ => u

theorem line_output (s : Fin m → ℕ) (u : Fin m → K)
    (v : Fin 1 × Fin n → K) :
    output s (line u) v = rowPoly s u * colPoly (fun j => v (0,j)) := by
  simp [output, line, Fin.sum_univ_one]

theorem line_injective (s : Fin m → ℕ) (hs : Function.Injective s)
    (hL : ∀ i, s i + n ≤ L) (u : Fin m → K) (p : ℕ)
    (hi : ∃ i, p ≤ s i ∧ u i ≠ 0) :
    Function.Injective (projectedMap s (line u) p n L) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  have ho := (high_eq_zero_iff s hL (line u) v p).mp hv
  rw [line_output] at ho
  have hz := rank_one_excluded s hs u (fun j => v (0,j)) p hi ho
  funext ⟨a,j⟩
  rw [Subsingleton.elim a 0]
  exact congrFun hz j

variable [Fintype K] [DecidableEq K]

/-- The success probability of this left kernel test is exactly q^(-n).
This includes arbitrary orders of the starts and overlapping intervals. -/
theorem line_count (s : Fin m → ℕ) (hs : Function.Injective s)
    (hL : ∀ i, s i + n ≤ L) (u : Fin m → K) (p : ℕ) (hp : p ≤ L)
    (hi : ∃ i, p ≤ s i ∧ u i ≠ 0) :
    countTests s hL (line u) p * Fintype.card K ^ n = Fintype.card K ^ L := by
  have hinj := line_injective s hs hL u p hi
  have hc : Compatible s (line u) n p := by
    intro v hv
    have hz := (high_eq_zero_iff s hL (line u) v p).mpr hv
    have h0 : v = 0 := hinj (show projectedMap s (line u) p n L v =
        projectedMap s (line u) p n L 0 by rw [map_zero]; exact hz)
    simp [h0, output, colPoly, impulse]
  have h := prescribed_by_rank s hL (line u) p hp hc
  rwa [LinearMap.finrank_range_of_inj hinj, Module.finrank_pi, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin, one_mul] at h

omit [Fintype K] [DecidableEq K] in
/-- A relation supported at starts below the end of the prefix is impossible.
The impulse column of its last active term detects that term. -/
theorem low_line_impossible (s : Fin m → ℕ) (hs : Function.Injective s)
    (hL : ∀ i, s i + n ≤ L) (u : Fin m → K) (p : ℕ) (hp : p ≤ n)
    (hu : u ≠ 0) (hlow : ∀ i, u i ≠ 0 → s i < p) (x : Fin L → K) :
    test s hL (line u) p x ≠ 0 := by
  classical
  let S := univ.filter fun i => u i ≠ 0
  have hne : S.Nonempty := by
    by_contra h
    apply hu
    funext i
    by_contra hn
    exact h ⟨i, mem_filter.mpr ⟨mem_univ _,hn⟩⟩
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image S s hne
  have hui := (mem_filter.mp hi).2
  have hsi := hlow i hui
  let j : Fin n := ⟨p-1-s i, by omega⟩
  have hj : s i + (j : ℕ) + 1 = p := by dsimp [j]; omega
  have hval : test s hL (line u) p x (0,j) = u i := by
    simp only [test, line]
    rw [Finset.sum_eq_single i]
    · simp [tape, pos, hj]
    · intro k _ hki
      by_cases hk : u k = 0
      · simp [hk]
      have hlt := lt_of_le_of_ne (hmax k (mem_filter.mpr ⟨mem_univ _,hk⟩)) (hs.ne hki)
      simp only [tape, pos, if_neg (show s k + (j : ℕ) + 1 ≠ p by omega),
        if_neg (show ¬p ≤ s k + (j : ℕ) by omega), mul_zero]
    · simp
  intro h
  exact hui (hval.symm.trans (congrFun h (0,j)))

end Anzis.Relations
