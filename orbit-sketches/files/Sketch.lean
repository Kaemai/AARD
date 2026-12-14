/-
Orbit sketches. Part 3: the laws for matrices.

Seeds `s : Fin n → F` are row vectors, the matrix is `Z : Matrix (Fin n) (Fin n) F`,
inputs `x : Fin n → F` are column vectors. The output of the sketch on `x` is
`a_j = s · Z^j · x = (Z^j *ᵥ x) ⬝ᵥ s`.

* `card_orthogonal_seeds`        K2, the separation law in counting form.
* `krylov_linearIndependent`     no factor of degree below `m`: `x, Zx, ..., Z^(m-1) x` independent.
* `exact_separation`             companion matrices, item 1: exactly `q^(n-m)` colliding seeds.
* `one_sided_bound`              K12 lemma, no-small-factor case: few seeds make `O_k(Z,s) B` singular.
* `det_sketchMatrix_eq_zero_of_relation`   K15: a relation of degree below `k` kills every `k × k` sketch.
-/
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.FieldTheory.Finiteness
import OrbitSketch.Counting
import OrbitSketch.Poly

open Matrix Module Polynomial

namespace OrbitSketch

/-! ### K2: the separation law -/

/-- **Separation law (K2), counting form.** The seeds orthogonal to `v_0, ..., v_(m-1)` number
`q^(n - d)`, where `d` is the dimension of the span of the `v_j`. With `v_j = Z^j x` this is
`Pr[O_m(Z,s) x = 0] = q^(-min(m, d_x))`. -/
theorem card_orthogonal_seeds {F : Type*} [Field F] [Finite F] {n m : ℕ} (v : Fin m → Fin n → F) :
    Nat.card {s : Fin n → F // ∀ j, v j ⬝ᵥ s = 0}
      = Nat.card F ^ (n - finrank F (Submodule.span F (Set.range v))) := by
  classical
  cases nonempty_fintype F
  let K : Matrix (Fin m) (Fin n) F := Matrix.of v
  have key : ∀ s : Fin n → F, (∀ j, v j ⬝ᵥ s = 0) ↔ s ∈ LinearMap.ker K.mulVecLin := by
    intro s
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    constructor
    · intro h
      funext j
      exact h j
    · intro h j
      exact congrFun h j
  have hrank : finrank F (LinearMap.range K.mulVecLin)
      = finrank F (Submodule.span F (Set.range v)) := by
    rw [Matrix.finrank_range_mulVecLin, ← Matrix.finrank_span_range_row]
    rfl
  have hrn := LinearMap.finrank_range_add_finrank_ker K.mulVecLin
  rw [Module.finrank_fin_fun, hrank] at hrn
  have : Fintype (LinearMap.ker K.mulVecLin) := Fintype.ofFinite _
  have hc : Nat.card (LinearMap.ker K.mulVecLin)
      = Nat.card F ^ finrank F (LinearMap.ker K.mulVecLin) := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Module.card_eq_pow_finrank
  rw [Nat.card_congr (Equiv.subtypeEquivRight key), hc]
  congr 1
  omega

/-! ### Exact separation when the matrix has no small factors -/

/-- If every nonzero combination of `1, Z, ..., Z^(m-1)` is invertible, the first `m` Krylov
vectors of a nonzero `x` are linearly independent. -/
theorem krylov_linearIndependent {F : Type*} [Field F] {n m : ℕ} (Z : Matrix (Fin n) (Fin n) F)
    (hZ : ∀ c : Fin m → F, c ≠ 0 → IsUnit (∑ j : Fin m, c j • Z ^ (j : ℕ)))
    (x : Fin n → F) (hx : x ≠ 0) :
    LinearIndependent F (fun j : Fin m => (Z ^ (j : ℕ)) *ᵥ x) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hne
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hne (fun i => rfl)
  obtain ⟨u, hu⟩ := hZ c hc0
  have h0 : (∑ j : Fin m, c j • Z ^ (j : ℕ)) *ᵥ x = 0 := by
    rw [Matrix.sum_mulVec]
    simp only [Matrix.smul_mulVec]
    exact hc
  have h1 : (u : Matrix (Fin n) (Fin n) F) *ᵥ x = 0 := by
    rw [hu]
    exact h0
  apply hx
  calc x = ((↑u⁻¹ : Matrix (Fin n) (Fin n) F) * ↑u) *ᵥ x := by
        rw [Units.inv_mul, Matrix.one_mulVec]
    _ = (↑u⁻¹ : Matrix (Fin n) (Fin n) F) *ᵥ ((u : Matrix (Fin n) (Fin n) F) *ᵥ x) :=
        (Matrix.mulVec_mulVec _ _ _).symm
    _ = 0 := by rw [h1, Matrix.mulVec_zero]

/-- **Exact separation (companion matrices, item 1).** Under the same hypothesis, a nonzero input is
sent to zero by exactly `q^(n-m)` of the `q^n` seeds: collision probability exactly `q^(-m)`. -/
theorem exact_separation {F : Type*} [Field F] [Finite F] {n m : ℕ} (Z : Matrix (Fin n) (Fin n) F)
    (hZ : ∀ c : Fin m → F, c ≠ 0 → IsUnit (∑ j : Fin m, c j • Z ^ (j : ℕ)))
    (x : Fin n → F) (hx : x ≠ 0) :
    Nat.card {s : Fin n → F // ∀ j : Fin m, ((Z ^ (j : ℕ)) *ᵥ x) ⬝ᵥ s = 0}
      = Nat.card F ^ (n - m) := by
  rw [card_orthogonal_seeds, finrank_span_eq_card (krylov_linearIndependent Z hZ x hx),
    Fintype.card_fin]

/-- Exact separation, stated with the characteristic polynomial: if every irreducible factor of
the characteristic polynomial of `Z` has degree at least `m`, every nonzero input collides with
probability exactly `q^(-m)`. -/
theorem exact_separation_charpoly {F : Type*} [Field F] [Finite F] {n m : ℕ}
    (Z : Matrix (Fin n) (Fin n) F)
    (hfac : ∀ z : F[X], Irreducible z → z ∣ Z.charpoly → m ≤ z.natDegree)
    (x : Fin n → F) (hx : x ≠ 0) :
    Nat.card {s : Fin n → F // ∀ j : Fin m, ((Z ^ (j : ℕ)) *ᵥ x) ⬝ᵥ s = 0}
      = Nat.card F ^ (n - m) :=
  exact_separation Z
    (fun c hc => isUnit_sum_smul_pow Z Z.charpoly (Matrix.aeval_self_charpoly Z) hfac c hc) x hx

/-! ### The sketch restricted to a subspace -/

/-- The `k × k` matrix `O_k(Z, s) · B`: row `j` is `s · Z^j · B`. Here `B` is the basis matrix
of the input subspace `W`. -/
def sketchMatrix {F : Type*} [Semiring F] {n k : ℕ} (Z : Matrix (Fin n) (Fin n) F)
    (B : Matrix (Fin n) (Fin k) F) (s : Fin n → F) : Matrix (Fin k) (Fin k) F :=
  Matrix.of fun j => s ᵥ* (Z ^ (j : ℕ) * B)

/-- A combination of the rows of the sketch is the seed pushed through a polynomial in `Z`. -/
theorem vecMul_sketchMatrix {F : Type*} [CommRing F] {n k : ℕ} (Z : Matrix (Fin n) (Fin n) F)
    (B : Matrix (Fin n) (Fin k) F) (s : Fin n → F) (c : Fin k → F) :
    c ᵥ* sketchMatrix Z B s = (s ᵥ* (∑ j : Fin k, c j • Z ^ (j : ℕ))) ᵥ* B := by
  rw [Matrix.vecMul_vecMul, Matrix.sum_mul, Matrix.vecMul_sum]
  funext l
  rw [Finset.sum_apply]
  show ∑ j : Fin k, c j * sketchMatrix Z B s j l
    = ∑ j : Fin k, (s ᵥ* ((c j • Z ^ (j : ℕ)) * B)) l
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.smul_mul, Matrix.vecMul_smul]
  rfl

/-- If the sketch matrix is singular, some nonzero polynomial in `Z` of degree below `k` sends
the seed into the left kernel of `B`. -/
theorem exists_coeff_of_det_eq_zero {F : Type*} [Field F] {n k : ℕ} (Z : Matrix (Fin n) (Fin n) F)
    (B : Matrix (Fin n) (Fin k) F) (s : Fin n → F) (h : (sketchMatrix Z B s).det = 0) :
    ∃ c : Fin k → F, c ≠ 0 ∧ (s ᵥ* (∑ j : Fin k, c j • Z ^ (j : ℕ))) ᵥ* B = 0 := by
  obtain ⟨c, hc, hcM⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h
  exact ⟨c, hc, by rw [← vecMul_sketchMatrix]; exact hcM⟩

/-- **K15, failure of rank preservation.** If `Z` satisfies a nontrivial relation of degree below
`k`, every `k × k` sketch matrix is singular, for every seed and every `B`. -/
theorem det_sketchMatrix_eq_zero_of_relation {F : Type*} [Field F] {n k : ℕ}
    (Z : Matrix (Fin n) (Fin n) F) (c : Fin k → F) (hc : c ≠ 0)
    (hrel : ∑ j : Fin k, c j • Z ^ (j : ℕ) = 0)
    (B : Matrix (Fin n) (Fin k) F) (s : Fin n → F) : (sketchMatrix Z B s).det = 0 := by
  refine Matrix.exists_vecMul_eq_zero_iff.mp ⟨c, hc, ?_⟩
  rw [vecMul_sketchMatrix, hrel, Matrix.vecMul_zero, Matrix.zero_vecMul]

/-! ### K12: the one-sided bound -/

/-- **Counting lemma for the sketch (K12, no-small-factor case).** If every nonzero combination
of `1, Z, ..., Z^(k-1)` is invertible, then the seeds for which `O_k(Z, s) · B` is singular
satisfy `(q - 1) * #bad ≤ (q^k - 1) * #(left kernel of B)`. -/
theorem one_sided_bound {F : Type*} [Field F] [Finite F] {n k : ℕ}
    (Z : Matrix (Fin n) (Fin n) F) (B : Matrix (Fin n) (Fin k) F)
    (hZ : ∀ c : Fin k → F, c ≠ 0 → IsUnit (∑ j : Fin k, c j • Z ^ (j : ℕ))) :
    (Nat.card F - 1) * Nat.card {s : Fin n → F // (sketchMatrix Z B s).det = 0}
      ≤ (Nat.card F ^ k - 1) * Nat.card (LinearMap.ker Bᵀ.mulVecLin) := by
  classical
  let A : (Fin k → F) → (Fin n → F) → (Fin n → F) :=
    fun c h => h ᵥ* (∑ j : Fin k, c j • Z ^ (j : ℕ))
  have hA : ∀ (u : F) (c : Fin k → F) (h : Fin n → F), A (u • c) h = u • A c h := by
    intro u c h
    show h ᵥ* (∑ j : Fin k, (u • c) j • Z ^ (j : ℕ))
      = u • (h ᵥ* (∑ j : Fin k, c j • Z ^ (j : ℕ)))
    have hsum : (∑ j : Fin k, (u • c) j • Z ^ (j : ℕ)) = u • ∑ j : Fin k, c j • Z ^ (j : ℕ) := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [Pi.smul_apply, smul_eq_mul, mul_smul]
    rw [hsum, Matrix.vecMul_smul]
  have hbij : ∀ c : Fin k → F, c ≠ 0 → Function.Bijective (A c) := by
    intro c hc
    obtain ⟨u, hu⟩ := hZ c hc
    refine Function.bijective_iff_has_inverse.mpr
      ⟨fun h => h ᵥ* (↑u⁻¹ : Matrix (Fin n) (Fin n) F), fun h => ?_, fun h => ?_⟩
    · show (h ᵥ* (∑ j : Fin k, c j • Z ^ (j : ℕ))) ᵥ* (↑u⁻¹ : Matrix (Fin n) (Fin n) F) = h
      rw [← hu, Matrix.vecMul_vecMul, Units.mul_inv, Matrix.vecMul_one]
    · show (h ᵥ* (↑u⁻¹ : Matrix (Fin n) (Fin n) F)) ᵥ* (∑ j : Fin k, c j • Z ^ (j : ℕ)) = h
      rw [← hu, Matrix.vecMul_vecMul, Units.inv_mul, Matrix.vecMul_one]
  have h1 := card_bad_le A hA hbij (LinearMap.ker Bᵀ.mulVecLin)
  rw [Nat.card_fin] at h1
  have h2 : Nat.card {s : Fin n → F // (sketchMatrix Z B s).det = 0}
      ≤ Nat.card {h : Fin n → F //
          ∃ c : Fin k → F, c ≠ 0 ∧ A c h ∈ LinearMap.ker Bᵀ.mulVecLin} := by
    refine Nat.card_le_card_of_injective (fun s => ⟨s.1, ?_⟩) ?_
    · obtain ⟨c, hc, h⟩ := exists_coeff_of_det_eq_zero Z B s.1 s.2
      refine ⟨c, hc, ?_⟩
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_transpose]
      exact h
    · intro s t hst
      exact Subtype.ext (congrArg (fun y => (y.1 : Fin n → F)) hst)
  exact le_trans (Nat.mul_le_mul_left _ h2) h1

/-- The left kernel of a basis matrix with `k` independent columns has `q^(n-k)` elements. -/
theorem card_left_kernel {F : Type*} [Field F] [Finite F] {n k : ℕ}
    (B : Matrix (Fin n) (Fin k) F)
    (hB : Function.Surjective (fun v : Fin n → F => v ᵥ* B)) :
    Nat.card (LinearMap.ker Bᵀ.mulVecLin) = Nat.card F ^ (n - k) := by
  classical
  cases nonempty_fintype F
  have hsurj : LinearMap.range Bᵀ.mulVecLin = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro w
    obtain ⟨v, hv⟩ := hB w
    exact ⟨v, by rw [Matrix.mulVecLin_apply, Matrix.mulVec_transpose]; exact hv⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker Bᵀ.mulVecLin
  rw [hsurj, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at hrn
  have : Fintype (LinearMap.ker Bᵀ.mulVecLin) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Module.card_eq_pow_finrank (K := F) (V := LinearMap.ker Bᵀ.mulVecLin)]
  congr 1
  omega

/-- **One-sided bound (K12 lemma, no-small-factor case).** Let `B` be the basis matrix of a
`k`-dimensional input subspace. If every irreducible factor of the characteristic polynomial of
`Z` has degree at least `k`, then

  `(q - 1) * #{s : O_k(Z, s) · B singular} ≤ (q^k - 1) * q^(n-k)`,

that is, the failure probability is at most `(1 - q^(-k)) / (q - 1)`. -/
theorem one_sided_bound_charpoly {F : Type*} [Field F] [Finite F] {n k : ℕ}
    (Z : Matrix (Fin n) (Fin n) F)
    (hfac : ∀ z : F[X], Irreducible z → z ∣ Z.charpoly → k ≤ z.natDegree)
    (B : Matrix (Fin n) (Fin k) F)
    (hB : Function.Surjective (fun v : Fin n → F => v ᵥ* B)) :
    (Nat.card F - 1) * Nat.card {s : Fin n → F // (sketchMatrix Z B s).det = 0}
      ≤ (Nat.card F ^ k - 1) * Nat.card F ^ (n - k) := by
  have h := one_sided_bound Z B
    (fun c hc => isUnit_sum_smul_pow Z Z.charpoly (Matrix.aeval_self_charpoly Z) hfac c hc)
  rwa [card_left_kernel B hB] at h

end OrbitSketch
