/-
The exact number of seeds for which a sketch is injective on a subspace (Proposition 10).

The count is an alternating sum over the subspaces `U` of `W`, with the Möbius function
`(-1)^dim U * q^(dim U choose 2)` of the lattice of subspaces.  The identity for that function is
taken from the TauCeti library (`TauCeti.sum_submodule_le_neg_pow_mul_pow_choose`).
-/
import OrbitSketch.Sketch
import TauCeti.LinearAlgebra.Submodule.QPochhammer

open Matrix Module Finset

namespace OrbitSketch

variable {K : Type*} [Field K] {n : ℕ}

/-- The kernel of the sketch with `m` rows: the inputs `w` with `s Z^j w = 0` for every
`j < m`. -/
def sketchKer (Z : Matrix (Fin n) (Fin n) K) (s : Fin n → K) (m : ℕ) :
    Submodule K (Fin n → K) where
  carrier := {w | ∀ j : Fin m, (s ᵥ* Z ^ (j : ℕ)) ⬝ᵥ w = 0}
  add_mem' := by
    intro a b ha hb j
    rw [dotProduct_add, ha j, hb j, add_zero]
  zero_mem' := by
    intro j
    rw [dotProduct_zero]
  smul_mem' := by
    intro c a ha j
    rw [dotProduct_smul, ha j, smul_zero]

/-- The span of the vectors `Z^j u` with `u` in `U` and `j < m`.  Its dimension is the number
`D_m(U)` of the written statement. -/
def orbitSpan (Z : Matrix (Fin n) (Fin n) K) (U : Submodule K (Fin n → K)) (m : ℕ) :
    Submodule K (Fin n → K) :=
  Submodule.span K {v | ∃ j : Fin m, ∃ u ∈ U, v = (Z ^ (j : ℕ)) *ᵥ u}

/-- The sketch vanishes on `U` exactly when the seed is orthogonal to the orbit of `U`. -/
theorem le_sketchKer_iff (Z : Matrix (Fin n) (Fin n) K) (s : Fin n → K) (m : ℕ)
    (U : Submodule K (Fin n → K)) :
    U ≤ sketchKer Z s m ↔ ∀ t ∈ orbitSpan Z U m, t ⬝ᵥ s = 0 := by
  constructor
  · intro h t ht
    induction ht using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨j, u, hu, rfl⟩ := hv
      rw [dotProduct_comm, Matrix.dotProduct_mulVec]
      exact h hu j
    | zero => rw [zero_dotProduct]
    | add a b _ _ ha hb => rw [add_dotProduct, ha, hb, add_zero]
    | smul c a _ ha => rw [smul_dotProduct, ha, smul_zero]
  · intro h u hu j
    have h1 := h ((Z ^ (j : ℕ)) *ᵥ u) (Submodule.subset_span ⟨j, u, hu, rfl⟩)
    rw [dotProduct_comm, Matrix.dotProduct_mulVec] at h1
    exact h1

/-- The seeds orthogonal to a subspace `T` number `q^(n - dim T)`. -/
theorem card_orthogonal_submodule [Finite K] (T : Submodule K (Fin n → K)) :
    Nat.card {s : Fin n → K // ∀ t ∈ T, t ⬝ᵥ s = 0} = Nat.card K ^ (n - finrank K T) := by
  have hspan : Submodule.span K (Set.range fun j : Fin (finrank K T) =>
      ((Module.finBasis K T j : T) : Fin n → K)) = T := by
    have h1 : (Set.range fun j : Fin (finrank K T) => ((Module.finBasis K T j : T) : Fin n → K))
        = T.subtype '' Set.range (Module.finBasis K T) := by
      rw [← Set.range_comp]
      rfl
    rw [h1, Submodule.span_image, (Module.finBasis K T).span_eq, Submodule.map_subtype_top]
  have h := card_orthogonal_seeds (fun j : Fin (finrank K T) =>
    ((Module.finBasis K T j : T) : Fin n → K))
  rw [hspan] at h
  rw [← h]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun s => ?_)
  constructor
  · intro hs j
    exact hs _ (Module.finBasis K T j).2
  · intro hs t ht
    rw [← hspan] at ht
    induction ht using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨j, rfl⟩ := hv
      exact hs j
    | zero => rw [zero_dotProduct]
    | add a b _ _ ha hb => rw [add_dotProduct, ha, hb, add_zero]
    | smul c a _ ha => rw [smul_dotProduct, ha, smul_zero]

/-- The seeds whose sketch vanishes on `U` number `q^(n - D_m(U))`. -/
theorem card_le_sketchKer [Finite K] (Z : Matrix (Fin n) (Fin n) K) (m : ℕ)
    (U : Submodule K (Fin n → K)) :
    Nat.card {s : Fin n → K // U ≤ sketchKer Z s m}
      = Nat.card K ^ (n - finrank K (orbitSpan Z U m)) := by
  rw [← card_orthogonal_submodule (orbitSpan Z U m)]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun s => le_sketchKer_iff Z s m U)

open scoped Classical in
/-- The alternating sum of the Möbius function over the subspaces of `W'` is `1` when `W'` is
zero and `0` otherwise. -/
theorem sum_mobius_le [Finite K] [Fintype (Submodule K (Fin n → K))]
    (W' : Submodule K (Fin n → K)) :
    (∑ U : Submodule K (Fin n → K), if U ≤ W' then
        (-1 : ℤ) ^ finrank K U * (Nat.card K : ℤ) ^ (finrank K U).choose 2 else 0)
      = if W' = ⊥ then 1 else 0 := by
  rw [← Finset.sum_filter, Finset.sum_subtype (p := fun U : Submodule K (Fin n → K) => U ≤ W')
    (Finset.univ.filter fun U => U ≤ W') (fun U => by simp)
    (fun U => (-1 : ℤ) ^ finrank K U * (Nat.card K : ℤ) ^ (finrank K U).choose 2)]
  have h := TauCeti.sum_submodule_le_neg_pow_mul_pow_choose (K := K) (W := W') (1 : ℤ)
  rw [h]
  by_cases hW : W' = ⊥
  · subst hW
    simp only [↓reduceIte]
    rw [finrank_bot, TauCeti.qPochhammer_zero]
  · simp only [hW, ↓reduceIte]
    have hpos : finrank K W' ≠ 0 := fun h0 => hW (Submodule.finrank_eq_zero.mp h0)
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hpos
    rw [hd, TauCeti.qPochhammer_one_left]

open scoped Classical in
/-- **Exact injectivity (Proposition 10).**  The number of seeds for which the sketch with `m` rows is
injective on the subspace `W` is the sum, over the subspaces `U` of `W`, of
`(-1)^dim U * q^(dim U choose 2) * q^(n - D_m(U))`, where `D_m(U)` is the dimension of the span of
the vectors `Z^j u` with `u` in `U` and `j < m`. -/
theorem card_injective_eq_sum [Fintype K] [Fintype (Submodule K (Fin n → K))]
    (Z : Matrix (Fin n) (Fin n) K) (W : Submodule K (Fin n → K)) (m : ℕ) :
    (Nat.card {s : Fin n → K // sketchKer Z s m ⊓ W = ⊥} : ℤ)
      = ∑ U : Submodule K (Fin n → K), if U ≤ W then
          (-1 : ℤ) ^ finrank K U * (Nat.card K : ℤ) ^ (finrank K U).choose 2
            * (Nat.card K : ℤ) ^ (n - finrank K (orbitSpan Z U m)) else 0 := by
  -- the count as a sum of indicators, each expanded by the Möbius identity
  have hL : (Nat.card {s : Fin n → K // sketchKer Z s m ⊓ W = ⊥} : ℤ)
      = ∑ s : Fin n → K, ∑ U : Submodule K (Fin n → K),
          if U ≤ sketchKer Z s m ⊓ W then
            (-1 : ℤ) ^ finrank K U * (Nat.card K : ℤ) ^ (finrank K U).choose 2 else 0 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [sum_mobius_le]
  rw [hL, Finset.sum_comm]
  refine Finset.sum_congr rfl fun U _ => ?_
  by_cases hU : U ≤ W
  · simp only [hU, ↓reduceIte, le_inf_iff, and_true]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 1
    have hc := card_le_sketchKer Z m U
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hc
    exact_mod_cast hc
  · simp only [hU, ↓reduceIte, le_inf_iff, and_false, Finset.sum_const_zero]

end OrbitSketch
