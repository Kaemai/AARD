/-
The separation law in full (Proposition 1 (i)), the failure of rank preservation for derogatory
matrices (Theorem 5 (ii)), and the link between a cyclic row vector and the degree of the minimal
polynomial.
-/
import OrbitSketch.Sketch
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.FieldTheory.Minpoly.Field

open Matrix Module Polynomial

namespace OrbitSketch

variable {F : Type*} [Field F] {n : ℕ}

/-! ### The dimension of the span of `x, Zx, ..., Z^(m-1) x` -/

/-- The span of `x, Zx, ..., Z^(m-1) x`. -/
def krylov (Z : Matrix (Fin n) (Fin n) F) (x : Fin n → F) (m : ℕ) : Submodule F (Fin n → F) :=
  Submodule.span F (Set.range fun j : Fin m => (Z ^ (j : ℕ)) *ᵥ x)

/-- The span of all `Z^i x`. -/
def krylovAll (Z : Matrix (Fin n) (Fin n) F) (x : Fin n → F) : Submodule F (Fin n → F) :=
  Submodule.span F (Set.range fun i : ℕ => (Z ^ i) *ᵥ x)

/-- The number `d_x`: the dimension of the span of all `Z^i x`.  It is the degree of the minimal
polynomial of `x` under `Z`. -/
noncomputable def krylovDim (Z : Matrix (Fin n) (Fin n) F) (x : Fin n → F) : ℕ :=
  Module.finrank F (krylovAll Z x)

theorem pow_mulVec_mem_krylov (Z : Matrix (Fin n) (Fin n) F) (x : Fin n → F) {j m : ℕ}
    (h : j < m) : (Z ^ j) *ᵥ x ∈ krylov Z x m :=
  Submodule.subset_span ⟨⟨j, h⟩, rfl⟩

theorem krylov_le_succ (Z : Matrix (Fin n) (Fin n) F) (x : Fin n → F) (m : ℕ) :
    krylov Z x m ≤ krylov Z x (m + 1) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨j, rfl⟩
  exact pow_mulVec_mem_krylov Z x (Nat.lt_succ_of_lt j.2)

theorem krylov_le_all (Z : Matrix (Fin n) (Fin n) F) (x : Fin n → F) (m : ℕ) :
    krylov Z x m ≤ krylovAll Z x := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨j, rfl⟩
  exact Submodule.subset_span ⟨(j : ℕ), rfl⟩

theorem krylov_succ_le_sup (Z : Matrix (Fin n) (Fin n) F) (x : Fin n → F) (m : ℕ) :
    krylov Z x (m + 1) ≤ krylov Z x m ⊔ Submodule.span F {(Z ^ m) *ᵥ x} := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨j, rfl⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp j.2 with h | h
  · exact Submodule.mem_sup_left (pow_mulVec_mem_krylov Z x h)
  · change (Z ^ (j : ℕ)) *ᵥ x ∈ _
    rw [h]
    exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)

theorem finrank_krylov_le (Z : Matrix (Fin n) (Fin n) F) (x : Fin n → F) (m : ℕ) :
    finrank F (krylov Z x m) ≤ m := by
  have h := finrank_range_le_card (R := F) (fun j : Fin m => (Z ^ (j : ℕ)) *ᵥ x)
  rw [Fintype.card_fin] at h
  exact h

theorem finrank_krylov_succ_le (Z : Matrix (Fin n) (Fin n) F) (x : Fin n → F) (m : ℕ) :
    finrank F (krylov Z x (m + 1)) ≤ finrank F (krylov Z x m) + 1 := by
  calc finrank F (krylov Z x (m + 1))
      ≤ finrank F ↥(krylov Z x m ⊔ Submodule.span F {(Z ^ m) *ᵥ x}) :=
        Submodule.finrank_mono (krylov_succ_le_sup Z x m)
    _ ≤ finrank F (krylov Z x m) + finrank F (Submodule.span F {(Z ^ m) *ᵥ x}) :=
        Submodule.finrank_add_le_finrank_add_finrank _ _
    _ ≤ finrank F (krylov Z x m) + 1 := by
        have h1 : finrank F (Submodule.span F {(Z ^ m) *ᵥ x}) ≤ 1 := by
          have h := finrank_span_le_card (R := F) ({(Z ^ m) *ᵥ x} : Set (Fin n → F))
          simpa using h
        omega

/-- Once `Z^m x` lies in the span of the earlier vectors, that span contains every `Z^i x`. -/
theorem krylovAll_le_of_mem (Z : Matrix (Fin n) (Fin n) F) (x : Fin n → F) (m : ℕ)
    (h : (Z ^ m) *ᵥ x ∈ krylov Z x m) : krylovAll Z x ≤ krylov Z x m := by
  -- the span is invariant under `Z`
  have hinv : ∀ v ∈ krylov Z x m, Z *ᵥ v ∈ krylov Z x m := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨j, rfl⟩ := hv
      rw [Matrix.mulVec_mulVec, ← pow_succ']
      rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.succ_lt_succ j.2) with h1 | h1
      · exact pow_mulVec_mem_krylov Z x h1
      · have h2 : (j : ℕ) + 1 = m := h1
        rw [h2]
        exact h
    | zero => simp
    | add u w _ _ hu hw =>
      rw [Matrix.mulVec_add]
      exact Submodule.add_mem _ hu hw
    | smul a u _ hu =>
      rw [Matrix.mulVec_smul]
      exact Submodule.smul_mem _ a hu
  have hall : ∀ i : ℕ, (Z ^ i) *ᵥ x ∈ krylov Z x m := by
    intro i
    induction i with
    | zero =>
      rcases Nat.eq_zero_or_pos m with hm | hm
      · subst hm
        exact h
      · exact pow_mulVec_mem_krylov Z x hm
    | succ i ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      exact hinv _ ih
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i, rfl⟩
  exact hall i

/-- **The dimension of the truncated orbit.**  The vectors `x, Zx, ..., Z^(m-1) x` span a space of
dimension `min m d_x`. -/
theorem finrank_krylov (Z : Matrix (Fin n) (Fin n) F) (x : Fin n → F) (m : ℕ) :
    finrank F (krylov Z x m) = min m (krylovDim Z x) := by
  induction m with
  | zero =>
    have h := finrank_krylov_le Z x 0
    omega
  | succ m ih =>
    have hle : finrank F (krylov Z x (m + 1)) ≤ m + 1 := finrank_krylov_le Z x (m + 1)
    have hd : finrank F (krylov Z x (m + 1)) ≤ krylovDim Z x :=
      Submodule.finrank_mono (krylov_le_all Z x (m + 1))
    have hmono : finrank F (krylov Z x m) ≤ finrank F (krylov Z x (m + 1)) :=
      Submodule.finrank_mono (krylov_le_succ Z x m)
    rcases Nat.lt_or_ge m (krylovDim Z x) with hlt | hge
    · -- the dimension must grow, otherwise the orbit would already be exhausted
      have hm : finrank F (krylov Z x m) = m := by omega
      by_contra hne
      have heq : finrank F (krylov Z x m) = finrank F (krylov Z x (m + 1)) := by omega
      have hsub : krylov Z x m = krylov Z x (m + 1) :=
        Submodule.eq_of_le_of_finrank_eq (krylov_le_succ Z x m) heq
      have hmem : (Z ^ m) *ᵥ x ∈ krylov Z x m := by
        rw [hsub]
        exact pow_mulVec_mem_krylov Z x (Nat.lt_succ_self m)
      have hall : krylovDim Z x ≤ finrank F (krylov Z x m) :=
        Submodule.finrank_mono (krylovAll_le_of_mem Z x m hmem)
      omega
    · omega

/-- **The separation law (Proposition 1 (i)).**  For a fixed input `x`, the seeds whose first `m` outputs
`s x, s Z x, ..., s Z^(m-1) x` all vanish number `q^(n - min m d_x)` among the `q^n`. -/
theorem separation_law [Finite F] (Z : Matrix (Fin n) (Fin n) F) (x : Fin n → F) (m : ℕ) :
    Nat.card {s : Fin n → F // ∀ j : Fin m, ((Z ^ (j : ℕ)) *ᵥ x) ⬝ᵥ s = 0}
      = Nat.card F ^ (n - min m (krylovDim Z x)) := by
  rw [card_orthogonal_seeds, ← finrank_krylov]
  rfl

/-! ### Derogatory matrices, and cyclic vectors -/

/-- **Derogatory matrices fail (Theorem 5 (ii)).**  Let `d` be the degree of the minimal polynomial
of `Z`.  Every sketch of order `d + 1` is singular: `det (O_(d+1)(Z, s) B) = 0` for every seed and
every `B`.  When `Z` is derogatory, `d + 1 ≤ n`, so rank preservation fails at an order within
the dimension. -/
theorem det_sketchMatrix_eq_zero_of_minpoly (Z : Matrix (Fin n) (Fin n) F)
    (B : Matrix (Fin n) (Fin ((minpoly F Z).natDegree + 1)) F) (s : Fin n → F) :
    (sketchMatrix Z B s).det = 0 := by
  have hint : IsIntegral F Z := Algebra.IsIntegral.isIntegral Z
  have hmonic : (minpoly F Z).Monic := minpoly.monic hint
  refine det_sketchMatrix_eq_zero_of_relation Z (fun j => (minpoly F Z).coeff j) ?_ ?_ B s
  · intro h
    have h1 := congrFun h (Fin.last _)
    simp only [Fin.val_last, Pi.zero_apply] at h1
    rw [Polynomial.coeff_natDegree, hmonic.leadingCoeff] at h1
    exact one_ne_zero h1
  · have h := minpoly.aeval F Z
    rw [Polynomial.aeval_eq_sum_range] at h
    rw [← h]
    exact Fin.sum_univ_eq_sum_range (fun i => (minpoly F Z).coeff i • Z ^ i) _

/-- A matrix with a cyclic row vector is nonderogatory: its minimal polynomial has degree
`n`. -/
theorem natDegree_minpoly_eq_of_cyclic (Z : Matrix (Fin n) (Fin n) F) (e : Fin n → F)
    (he : LinearIndependent F fun j : Fin n => e ᵥ* Z ^ (j : ℕ)) :
    (minpoly F Z).natDegree = n := by
  have hint : IsIntegral F Z := Algebra.IsIntegral.isIntegral Z
  have hmonic : (minpoly F Z).Monic := minpoly.monic hint
  have hle : (minpoly F Z).natDegree ≤ n := by
    have h := Polynomial.natDegree_le_of_dvd (Matrix.minpoly_dvd_charpoly Z)
      (Matrix.charpoly_monic Z).ne_zero
    rwa [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at h
  by_contra hne
  have hlt : (minpoly F Z).natDegree + 1 ≤ n := by omega
  -- the relation given by the minimal polynomial, applied to `e`
  have hrel : ∑ j : Fin ((minpoly F Z).natDegree + 1),
      (minpoly F Z).coeff j • (e ᵥ* Z ^ (j : ℕ)) = 0 := by
    have h := minpoly.aeval F Z
    rw [Polynomial.aeval_eq_sum_range] at h
    have h2 : ∑ j : Fin ((minpoly F Z).natDegree + 1), (minpoly F Z).coeff j • Z ^ (j : ℕ) = 0 := by
      rw [← h]
      exact Fin.sum_univ_eq_sum_range (fun i => (minpoly F Z).coeff i • Z ^ i) _
    have h3 := congrArg (fun M => e ᵥ* M) h2
    simp only [Matrix.vecMul_sum, Matrix.vecMul_smul, Matrix.vecMul_zero] at h3
    exact h3
  have hli : LinearIndependent F fun j : Fin ((minpoly F Z).natDegree + 1) =>
      e ᵥ* Z ^ ((Fin.castLE hlt j : Fin n) : ℕ) :=
    he.comp (Fin.castLE hlt) (Fin.castLE_injective hlt)
  have hzero := Fintype.linearIndependent_iff.mp hli
    (fun j => (minpoly F Z).coeff j) (by simpa using hrel) (Fin.last _)
  simp only [Fin.val_last] at hzero
  rw [Polynomial.coeff_natDegree, hmonic.leadingCoeff] at hzero
  exact one_ne_zero hzero

end OrbitSketch
