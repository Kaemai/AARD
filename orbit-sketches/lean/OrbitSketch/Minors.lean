/-
Independence of the maximal minors of an orbit sketch (Theorem 4, N4(d)).

For a matrix `Z` with a cyclic row vector `e` (the rows `e, eZ, ..., eZ^(n-1)` are linearly
independent), the `k × k` minors of the generic sketch with rows `s, sZ, ..., sZ^(k-1)` are
linearly independent polynomials in the seed `s`.

The proof follows the written one.  A linear relation among the minors is turned into a linear
functional `L` on polynomials in `k` variables, with `L (alternant u)` equal to the same
combination of the minors of the rows `eZ^(u 0), ..., eZ^(u (k-1))`.  Specialising the seed to
`∑ c_i • eZ^i` shows that `L (V * g) = 0` for the Schur polynomial `g` of any diagram, where `V` is
the Vandermonde alternant.  Jacobi's bialternant formula, taken from the TauCeti library
(`TauCeti.diagramSchurPoly_mul_alternant`), identifies `V * g` with an arbitrary alternant.
-/
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Symmetric
import TauCeti.LinearAlgebra.Matrix.Determinant.Rectangular
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Sort

open MvPolynomial Finset

namespace OrbitSketch

variable {F : Type*} [CommRing F] {k : ℕ}

/-! ### A linear functional given by its values on monomials -/

/-- The linear functional on `F[t_0, ..., t_(k-1)]` whose value on the monomial `t^u` is `T u`. -/
noncomputable def expFunctional (T : (Fin k → ℕ) → F) : MvPolynomial (Fin k) F →ₗ[F] F :=
  (basisMonomials (Fin k) F).constr F fun u => T u

theorem expFunctional_monomial_one (T : (Fin k → ℕ) → F) (u : Fin k →₀ ℕ) :
    expFunctional T (monomial u 1) = T u := by
  have h := (basisMonomials (Fin k) F).constr_basis F (fun u : Fin k →₀ ℕ => T u) u
  rwa [coe_basisMonomials] at h

theorem prod_X_perm_pow (τ : Equiv.Perm (Fin k)) (u : Fin k → ℕ) :
    ∏ i, (X (τ i) : MvPolynomial (Fin k) F) ^ u i
      = monomial (Finsupp.equivFunOnFinite.symm (u ∘ ⇑τ⁻¹)) 1 := by
  rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  have h := Equiv.prod_comp τ (fun j => (X j : MvPolynomial (Fin k) F) ^ u (τ⁻¹ j))
  simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply] at h
  rw [h]
  simp

/-- On an alternant the functional is the alternating sum of `T` over the rearrangements. -/
theorem expFunctional_alternant (T : (Fin k → ℕ) → F) (u : Fin k → ℕ) :
    expFunctional T (TauCeti.alternant (Fin k) F u)
      = ∑ σ : Equiv.Perm (Fin k), Equiv.Perm.sign σ • T (u ∘ σ) := by
  rw [TauCeti.alternant_eq_sum, map_sum, ← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin k)))]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [prod_X_perm_pow, Units.smul_def, map_zsmul, expFunctional_monomial_one, Equiv.inv_apply,
    Equiv.Perm.sign_inv, Units.smul_def]
  simp

/-- If `T` is a combination of products of entries, the functional sends an alternant to the same
combination of determinants. -/
theorem expFunctional_alternant_eq_det {ι : Type*} [Fintype ι] {n : ℕ} (lam : ι → F)
    (col : ι → Fin k → Fin n) (w : ℕ → Fin n → F) (u : Fin k → ℕ) :
    expFunctional (fun u => ∑ I, lam I * ∏ b, w (u b) (col I b)) (TauCeti.alternant (Fin k) F u)
      = ∑ I, lam I * (Matrix.of fun a b => w (u a) (col I b)).det := by
  rw [expFunctional_alternant]
  simp only [Matrix.det_apply, Matrix.of_apply, Function.comp_apply, Finset.smul_sum,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun σ _ => ?_
  rw [mul_smul_comm]

/-! ### Expanding a determinant whose rows are linear combinations -/

theorem det_sum_smul_rows {B : Type*} [CommRing B] {n' : ℕ} (c : Fin n' → B)
    (v : Fin k → Fin n' → Fin k → B) :
    (Matrix.of fun a : Fin k => ∑ i, c i • v a i).det
      = ∑ m : Fin k → Fin n', (∏ a, c (m a)) * (Matrix.of fun a : Fin k => v a (m a)).det := by
  have h := (Matrix.detRowAlternating (n := Fin k) (R := B)).toMultilinearMap.map_sum
    (fun a i => c i • v a i)
  have h2 : ∀ m : Fin k → Fin n',
      (Matrix.detRowAlternating (n := Fin k) (R := B)).toMultilinearMap
          (fun a => c (m a) • v a (m a))
        = (∏ a, c (m a)) * (Matrix.of fun a : Fin k => v a (m a)).det := by
    intro m
    have := (Matrix.detRowAlternating (n := Fin k) (R := B)).toMultilinearMap.map_smul_univ
      (fun a => c (m a)) (fun a => v a (m a))
    simp only [smul_eq_mul, RingHom.id_apply] at this
    exact this
  calc (Matrix.of fun a : Fin k => ∑ i, c i • v a i).det
      = (Matrix.detRowAlternating (n := Fin k) (R := B)).toMultilinearMap
          (fun a => ∑ i, c i • v a i) := rfl
    _ = ∑ m : Fin k → Fin n', (Matrix.detRowAlternating (n := Fin k) (R := B)).toMultilinearMap
          (fun a => c (m a) • v a (m a)) := h
    _ = _ := Finset.sum_congr rfl fun m _ => h2 m

/-! ### The sketch, its minors, and specialisation of the seed -/

open Matrix

variable {n : ℕ}

/-- The `k × k` minor, on the columns `I 0, ..., I (k-1)`, of the orbit sketch with rows
`s, sZ, ..., sZ^(k-1)`. -/
noncomputable def sketchMinor {A : Type*} [CommRing A] (Z : Matrix (Fin n) (Fin n) A)
    (s : Fin n → A) (I : Fin k → Fin n) : A :=
  (Matrix.of fun a b : Fin k => (s ᵥ* Z ^ (a : ℕ)) (I b)).det

theorem map_sketchMinor {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (Z : Matrix (Fin n) (Fin n) A) (s : Fin n → A) (I : Fin k → Fin n) :
    φ (sketchMinor Z s I) = sketchMinor (Z.map φ) (φ ∘ s) I := by
  unfold sketchMinor
  rw [RingHom.map_det]
  congr 1
  ext a b
  have hpow : (Z.map φ) ^ (a : ℕ) = (Z ^ (a : ℕ)).map φ := by
    rw [← RingHom.mapMatrix_apply, ← map_pow, RingHom.mapMatrix_apply]
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
  rw [hpow, RingHom.map_vecMul]

/-- Rows of the sketch for the seed `∑ X_i • (e Z^i)`. -/
theorem vecMul_seed_pow (Z : Matrix (Fin n) (Fin n) F) (e : Fin n → F) (n' a : ℕ) (l : Fin n) :
    ((fun l => ∑ i : Fin n', (X i : MvPolynomial (Fin n') F) * C ((e ᵥ* Z ^ (i : ℕ)) l)) ᵥ*
        (Z.map C) ^ a) l
      = ∑ i : Fin n', X i * C ((e ᵥ* Z ^ ((i : ℕ) + a)) l) := by
  have hpow : (Z.map (C : F →+* MvPolynomial (Fin n') F)) ^ a = (Z ^ a).map C := by
    rw [← RingHom.mapMatrix_apply, ← map_pow, RingHom.mapMatrix_apply]
  have hw : ∀ i : Fin n', (e ᵥ* Z ^ ((i : ℕ) + a)) l
      = ∑ l' : Fin n, (e ᵥ* Z ^ (i : ℕ)) l' * (Z ^ a) l' l := by
    intro i
    rw [pow_add, ← Matrix.vecMul_vecMul]
    rfl
  rw [hpow]
  change ∑ l' : Fin n, (∑ i : Fin n', (X i : MvPolynomial (Fin n') F) * C ((e ᵥ* Z ^ (i : ℕ)) l'))
      * C ((Z ^ a) l' l) = _
  simp only [hw, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l' _ => ?_
  ring

/-- Specialising the seed in a linear relation among the minors of the generic sketch. -/
theorem specialized_relation {ι : Type*} [Fintype ι] (Z : Matrix (Fin n) (Fin n) F)
    (e : Fin n → F) (lam : ι → F) (col : ι → Fin k → Fin n)
    (hrel : ∑ I, lam I •
      sketchMinor (Z.map C) (fun i => (X i : MvPolynomial (Fin n) F)) (col I) = 0)
    (n' : ℕ) :
    ∑ m : Fin k → Fin n', (∏ a, (X (m a) : MvPolynomial (Fin n') F)) *
        C (∑ I, lam I *
          (Matrix.of fun a b : Fin k => (e ᵥ* Z ^ ((m a : ℕ) + (a : ℕ))) (col I b)).det) = 0 := by
  classical
  set sc : Fin n → MvPolynomial (Fin n') F :=
    fun l => ∑ i : Fin n', (X i : MvPolynomial (Fin n') F) * C ((e ᵥ* Z ^ (i : ℕ)) l) with hsc
  let φ : MvPolynomial (Fin n) F →+* MvPolynomial (Fin n') F := (aeval sc).toRingHom
  have hφX : (φ ∘ fun i => (X i : MvPolynomial (Fin n) F)) = sc := by
    funext i
    simp [φ]
  have hφZ : (Z.map (C : F →+* MvPolynomial (Fin n) F)).map φ = Z.map C := by
    ext i j
    simp [φ]
  have hminor : ∀ I : Fin k → Fin n,
      φ (sketchMinor (Z.map C) (fun i => (X i : MvPolynomial (Fin n) F)) I)
        = ∑ m : Fin k → Fin n', (∏ a, (X (m a) : MvPolynomial (Fin n') F)) *
            C (Matrix.of fun a b : Fin k => (e ᵥ* Z ^ ((m a : ℕ) + (a : ℕ))) (I b)).det := by
    intro I
    rw [map_sketchMinor, hφX, hφZ]
    unfold sketchMinor
    have hrows : (Matrix.of fun a b : Fin k => (sc ᵥ* (Z.map C) ^ (a : ℕ)) (I b))
        = Matrix.of fun a : Fin k => ∑ i : Fin n', (X i : MvPolynomial (Fin n') F) •
            (fun b : Fin k => (C ((e ᵥ* Z ^ ((i : ℕ) + (a : ℕ))) (I b)) : MvPolynomial (Fin n') F)) := by
      ext a b
      simp only [Matrix.of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [hsc, vecMul_seed_pow]
    rw [hrows, det_sum_smul_rows]
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 1
    rw [RingHom.map_det]
    rfl
  have h0 := congrArg φ hrel
  rw [map_sum, map_zero] at h0
  rw [← h0]
  simp only [map_mul, map_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun I _ => ?_
  have hsmul : φ (lam I • sketchMinor (Z.map C) (fun i => (X i : MvPolynomial (Fin n) F)) (col I))
      = C (lam I) * φ (sketchMinor (Z.map C) (fun i => (X i : MvPolynomial (Fin n) F)) (col I)) := by
    rw [smul_eq_C_mul, map_mul]
    congr 1
    simp [φ]
  rw [hsmul, hminor, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  ring

/-! ### Symmetric polynomials and the coefficients of the specialised relation -/

/-- Two tuples in which every value occurs equally often differ by a permutation. -/
theorem exists_perm_of_card_fiber_eq {ι : Type*} [DecidableEq ι] (m m' : Fin k → ι)
    (h : ∀ i, (univ.filter fun a => m a = i).card = (univ.filter fun a => m' a = i).card) :
    ∃ σ : Equiv.Perm (Fin k), m' = m ∘ σ := by
  have hcard : ∀ i, Fintype.card {a // m' a = i} = Fintype.card {a // m a = i} := by
    intro i
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact (h i).symm
  let ee : ∀ i, {a // m' a = i} ≃ {a // m a = i} := fun i => Fintype.equivOfCardEq (hcard i)
  refine ⟨(Equiv.sigmaFiberEquiv m').symm.trans
    ((Equiv.sigmaCongrRight ee).trans (Equiv.sigmaFiberEquiv m)), ?_⟩
  funext a
  exact ((ee (m' a) ⟨a, rfl⟩).2).symm

theorem coeff_comp_perm_of_isSymmetric {g : MvPolynomial (Fin k) F} (hg : g.IsSymmetric)
    (σ : Equiv.Perm (Fin k)) (f : Fin k → ℕ) :
    g.coeff (Finsupp.equivFunOnFinite.symm (f ∘ σ)) = g.coeff (Finsupp.equivFunOnFinite.symm f) := by
  have h := coeff_rename_mapDomain (σ : Fin k → Fin k) σ.injective g
    (Finsupp.equivFunOnFinite.symm (f ∘ σ))
  rw [hg σ] at h
  rw [← h]
  congr 1
  ext j
  simp [Finsupp.mapDomain_equiv_apply]

/-- If `∑ (∏ X (m a)) * f m = 0` then `f` is orthogonal to the coefficients of every symmetric
polynomial. -/
theorem sum_coeff_mul_eq_zero_of_isSymmetric {n' : ℕ} (f : (Fin k → Fin n') → F)
    (hP : ∑ m : Fin k → Fin n', (∏ a, (X (m a) : MvPolynomial (Fin n') F)) * C (f m) = 0)
    {g : MvPolynomial (Fin k) F} (hg : g.IsSymmetric) :
    ∑ m : Fin k → Fin n', g.coeff (Finsupp.equivFunOnFinite.symm fun a => (m a : ℕ)) * f m = 0 := by
  classical
  let ty : (Fin k → Fin n') → (Fin n' →₀ ℕ) := fun m => ∑ a, Finsupp.single (m a) 1
  have hty : ∀ (m : Fin k → Fin n') (i : Fin n'), ty m i = (univ.filter fun a => m a = i).card := by
    intro m i
    change Finsupp.applyAddHom i (∑ a, Finsupp.single (m a) 1) = _
    rw [map_sum, Finset.card_filter]
    simp only [Finsupp.applyAddHom_apply, Finsupp.single_apply]
  have hmon : ∀ m : Fin k → Fin n',
      (∏ a, (X (m a) : MvPolynomial (Fin n') F)) * C (f m) = monomial (ty m) (f m) := by
    intro m
    have h1 : (∏ a, (X (m a) : MvPolynomial (Fin n') F)) = monomial (ty m) 1 :=
      (monomial_sum_one (R := F) univ fun a => Finsupp.single (m a) 1).symm
    rw [h1, mul_comm, C_mul_monomial, mul_one]
  have hcoeff : ∀ ν : Fin n' →₀ ℕ, ∑ m : Fin k → Fin n', (if ty m = ν then f m else 0) = 0 := by
    intro ν
    have h := congrArg (fun p : MvPolynomial (Fin n') F => p.coeff ν) hP
    simpa [hmon, coeff_sum, coeff_monomial] using h
  have hc : ∀ m m' : Fin k → Fin n', ty m = ty m' →
      g.coeff (Finsupp.equivFunOnFinite.symm fun a => (m' a : ℕ))
        = g.coeff (Finsupp.equivFunOnFinite.symm fun a => (m a : ℕ)) := by
    intro m m' h
    obtain ⟨σ, rfl⟩ := exists_perm_of_card_fiber_eq m m' (fun i => by rw [← hty, ← hty, h])
    exact coeff_comp_perm_of_isSymmetric hg σ fun a => (m a : ℕ)
  rw [← Finset.sum_fiberwise_of_maps_to (g := ty) (t := univ.image ty)
    (fun m _ => Finset.mem_image_of_mem ty (Finset.mem_univ m))]
  refine Finset.sum_eq_zero fun ν hν => ?_
  obtain ⟨m₀, -, rfl⟩ := Finset.mem_image.mp hν
  have h1 : ∑ m ∈ univ.filter (fun m => ty m = ty m₀),
        g.coeff (Finsupp.equivFunOnFinite.symm fun a => (m a : ℕ)) * f m
      = g.coeff (Finsupp.equivFunOnFinite.symm fun a => (m₀ a : ℕ))
        * ∑ m ∈ univ.filter (fun m => ty m = ty m₀), f m := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [hc m₀ m (Finset.mem_filter.mp hm).2.symm]
  rw [h1, Finset.sum_filter, hcoeff, mul_zero]

/-! ### The bialternant formula applied to the functional -/

/-- A functional that satisfies the specialised relation vanishes on every alternant with
strictly decreasing exponents.  This is where Jacobi's bialternant formula enters. -/
theorem expFunctional_alternant_eq_zero_of_strictAnti (T : (Fin k → ℕ) → F)
    (hP : ∀ n' : ℕ, ∑ m : Fin k → Fin n', (∏ a, (X (m a) : MvPolynomial (Fin n') F)) *
        C (expFunctional T (TauCeti.alternant (Fin k) F fun a => (m a : ℕ) + (a : ℕ))) = 0)
    {η : Fin k → ℕ} (hη : StrictAnti η) :
    expFunctional T (TauCeti.alternant (Fin k) F η) = 0 := by
  obtain ⟨μ, hμ, hβ⟩ := YoungDiagram.exists_eq_betaNumber_of_strictAnti hη
  have hsym : (TauCeti.diagramSchurPoly k F μ).IsSymmetric :=
    TauCeti.isSymmetric_diagramSchurPoly k F μ
  -- Jacobi's bialternant formula
  have hbi : TauCeti.diagramSchurPoly k F μ * TauCeti.alternant (Fin k) F (fun j => k - 1 - (j : ℕ))
      = TauCeti.alternant (Fin k) F η := by
    rw [TauCeti.diagramSchurPoly_mul_alternant k μ hμ]
    congr 1
    funext j
    exact hβ j
  -- the increasing staircase is the decreasing one up to a sign
  have hstair : TauCeti.alternant (Fin k) F (fun j : Fin k => (j : ℕ))
      = Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin k)) •
          TauCeti.alternant (Fin k) F (fun j => k - 1 - (j : ℕ)) := by
    rw [← TauCeti.alternant_comp_perm]
    congr 1
    funext j
    simp only [Function.comp_apply, Fin.revPerm_apply, Fin.val_rev]
    omega
  -- the product with the staircase alternant, as a sum over tableaux
  have hsum : TauCeti.diagramSchurPoly k F μ * TauCeti.alternant (Fin k) F (fun j : Fin k => (j : ℕ))
      = ∑ Tb : TauCeti.BoundedSSYT k μ,
          TauCeti.alternant (Fin k) F (fun j => (j : ℕ) + Tb.weight j) := by
    have h := TauCeti.sum_monomial_mul_alternant (R := F)
      (Finset.univ : Finset (TauCeti.BoundedSSYT k μ)) (fun Tb => Tb.weight) (fun _ => (1 : F))
      (by rw [← TauCeti.diagramSchurPoly_eq_sum]; exact hsym) (fun j : Fin k => (j : ℕ))
    rw [← TauCeti.diagramSchurPoly_eq_sum] at h
    simpa using h
  have hmain : ∑ Tb : TauCeti.BoundedSSYT k μ,
        expFunctional T (TauCeti.alternant (Fin k) F (fun j => (j : ℕ) + Tb.weight j))
      = Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin k)) •
          expFunctional T (TauCeti.alternant (Fin k) F η) := by
    rw [← map_sum, ← hsum, hstair, mul_smul_comm, hbi, Units.smul_def, map_zsmul, ← Units.smul_def]
  -- the left side vanishes, by the relation and the symmetry of the Schur polynomial
  have hzero : ∑ Tb : TauCeti.BoundedSSYT k μ,
      expFunctional T (TauCeti.alternant (Fin k) F (fun j => (j : ℕ) + Tb.weight j)) = 0 := by
    classical
    have hlt : ∀ (Tb : TauCeti.BoundedSSYT k μ) (a : Fin k), Tb.weight a < μ.card + 1 := by
      intro Tb a
      have h1 : Tb.weight a ≤ ∑ i, Tb.weight i :=
        Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_univ a)
      rw [TauCeti.BoundedSSYT.sum_weight] at h1
      omega
    have hcoeff : ∀ d : Fin k →₀ ℕ, (TauCeti.diagramSchurPoly k F μ).coeff d
        = ∑ Tb : TauCeti.BoundedSSYT k μ, if Tb.weight = d then (1 : F) else 0 := by
      intro d
      rw [TauCeti.diagramSchurPoly_eq_sum, coeff_sum]
      refine Finset.sum_congr rfl fun Tb _ => ?_
      rw [coeff_monomial]
    have h0 := sum_coeff_mul_eq_zero_of_isSymmetric
      (fun m : Fin k → Fin (μ.card + 1) =>
        expFunctional T (TauCeti.alternant (Fin k) F fun a => (m a : ℕ) + (a : ℕ)))
      (hP (μ.card + 1)) hsym
    rw [← h0]
    simp only [hcoeff, Finset.sum_mul, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun Tb _ => ?_
    rw [Finset.sum_eq_single (fun a => (⟨Tb.weight a, hlt Tb a⟩ : Fin (μ.card + 1)))]
    · have hw : Tb.weight = Finsupp.equivFunOnFinite.symm
          fun a => ((⟨Tb.weight a, hlt Tb a⟩ : Fin (μ.card + 1)) : ℕ) := by
        ext a
        simp
      simp only [← hw, ↓reduceIte]
      congr 2
      funext a
      exact add_comm _ _
    · intro m _ hm
      have hne : ¬ Tb.weight = Finsupp.equivFunOnFinite.symm fun a => (m a : ℕ) := by
        intro h
        apply hm
        funext a
        apply Fin.ext
        have := congrArg (fun d : Fin k →₀ ℕ => d a) h
        simpa using this.symm
      simp only [hne, ↓reduceIte]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [hzero] at hmain
  exact (smul_eq_zero_iff_eq _).mp hmain.symm

/-- The functional vanishes on every alternant. -/
theorem expFunctional_alternant_eq_zero (T : (Fin k → ℕ) → F)
    (hP : ∀ n' : ℕ, ∑ m : Fin k → Fin n', (∏ a, (X (m a) : MvPolynomial (Fin n') F)) *
        C (expFunctional T (TauCeti.alternant (Fin k) F fun a => (m a : ℕ) + (a : ℕ))) = 0)
    (u : Fin k → ℕ) :
    expFunctional T (TauCeti.alternant (Fin k) F u) = 0 := by
  by_cases hu : Function.Injective u
  · have hmono : StrictMono (u ∘ ⇑(Tuple.sort u)) :=
      (Tuple.monotone_sort u).strictMono_of_injective (hu.comp (Tuple.sort u).injective)
    have hanti : StrictAnti (u ∘ ⇑((Fin.revPerm : Equiv.Perm (Fin k)).trans (Tuple.sort u))) := by
      intro a b hab
      simp only [Function.comp_apply, Equiv.trans_apply, Fin.revPerm_apply]
      exact hmono (Fin.rev_lt_rev.mpr hab)
    have h0 := expFunctional_alternant_eq_zero_of_strictAnti T hP hanti
    rw [TauCeti.alternant_comp_perm, Units.smul_def, map_zsmul, ← Units.smul_def] at h0
    exact (smul_eq_zero_iff_eq _).mp h0
  · rw [TauCeti.alternant_eq_zero_of_not_injective hu, map_zero]

/-! ### Independence of the minors -/

/-- **The transfer step.**  A linear relation among minors of the generic sketch, over any family
of column selections, also holds for the minors of the rows `e Z^(u 0), ..., e Z^(u (k-1))`, for
every choice of exponents `u`. -/
theorem sum_mul_det_eq_zero_of_relation {ι : Type*} [Fintype ι] (Z : Matrix (Fin n) (Fin n) F)
    (e : Fin n → F) (lam : ι → F) (col : ι → Fin k → Fin n)
    (hrel : ∑ I, lam I •
      sketchMinor (Z.map C) (fun i => (X i : MvPolynomial (Fin n) F)) (col I) = 0)
    (u : Fin k → ℕ) :
    ∑ I, lam I * (Matrix.of fun a b : Fin k => (e ᵥ* Z ^ (u a)) (col I b)).det = 0 := by
  have hP : ∀ n' : ℕ, ∑ m : Fin k → Fin n', (∏ a, (X (m a) : MvPolynomial (Fin n') F)) *
      C (expFunctional (fun u => ∑ I, lam I * ∏ b, (e ᵥ* Z ^ (u b)) (col I b))
          (TauCeti.alternant (Fin k) F fun a => (m a : ℕ) + (a : ℕ))) = 0 := by
    intro n'
    have h := specialized_relation Z e lam col hrel n'
    refine Eq.trans (Finset.sum_congr rfl fun m _ => ?_) h
    rw [expFunctional_alternant_eq_det lam col (fun j => e ᵥ* Z ^ j)]
  rw [← expFunctional_alternant_eq_det lam col (fun j => e ᵥ* Z ^ j)]
  exact expFunctional_alternant_eq_zero _ hP u

/-- Cauchy–Binet in ungrouped form, expanded along the second factor. -/
theorem det_mul_eq_sum_prod_mul_det_submatrix_right {A : Type*} [CommRing A]
    (O : Matrix (Fin k) (Fin n) A) (B : Matrix (Fin n) (Fin k) A) :
    (O * B).det = ∑ f : Fin k → Fin n, (∏ a, B (f a) a) * (O.submatrix id f).det := by
  rw [← Matrix.det_transpose, Matrix.transpose_mul, Matrix.det_mul_eq_sum_prod_mul_det_submatrix]
  refine Finset.sum_congr rfl fun f _ => ?_
  congr 1
  rw [← Matrix.det_transpose]
  rfl

/-- The sketch matrix with rows `s, sZ, ..., sZ^(k-1)`. -/
def sketchRows {A : Type*} [CommRing A] (Z : Matrix (Fin n) (Fin n) A) (s : Fin n → A) (k : ℕ) :
    Matrix (Fin k) (Fin n) A :=
  Matrix.of fun a : Fin k => s ᵥ* Z ^ (a : ℕ)

/-- The one-sided statement over a commutative ring: if the matrix of rows `e, eZ, ..., eZ^(n-1)`
is invertible and `det (O_k(Z, s) * B)` vanishes as a polynomial in the seed, then
`det (D * B) = 0` for every `k × n` matrix `D`. -/
theorem det_mul_eq_zero_of_det_sketchRows_mul_eq_zero (Z : Matrix (Fin n) (Fin n) F)
    (e : Fin n → F) (hE : IsUnit (Matrix.of fun j : Fin n => e ᵥ* Z ^ (j : ℕ)).det)
    (B : Matrix (Fin n) (Fin k) F)
    (hzero : (sketchRows (Z.map C) (fun i => (X i : MvPolynomial (Fin n) F)) k * B.map C).det = 0)
    (D : Matrix (Fin k) (Fin n) F) : (D * B).det = 0 := by
  -- the vanishing determinant is a relation among the minors, over all column selections
  have hrel : ∑ f : Fin k → Fin n, (∏ a, B (f a) a) •
      sketchMinor (Z.map C) (fun i => (X i : MvPolynomial (Fin n) F)) f = 0 := by
    rw [← hzero, det_mul_eq_sum_prod_mul_det_submatrix_right]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [smul_eq_C_mul, map_prod]
    rfl
  have hG := sum_mul_det_eq_zero_of_relation Z e (fun f : Fin k → Fin n => ∏ a, B (f a) a)
    (fun f => f) hrel
  -- so `det (W * B) = 0` whenever the rows of `W` are among the `e Z^j`
  have hW : ∀ u : Fin k → ℕ, ((Matrix.of fun a : Fin k => e ᵥ* Z ^ (u a)) * B).det = 0 := by
    intro u
    rw [det_mul_eq_sum_prod_mul_det_submatrix_right]
    exact hG u
  -- every `D` is a combination of such rows, because the `e Z^j` form a basis
  have hinv := Matrix.nonsing_inv_mul (Matrix.of fun j : Fin n => e ᵥ* Z ^ (j : ℕ)) hE
  have hfac : D * B = (D * (Matrix.of fun j : Fin n => e ᵥ* Z ^ (j : ℕ))⁻¹) *
      ((Matrix.of fun j : Fin n => e ᵥ* Z ^ (j : ℕ)) * B) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ (Matrix.of fun j : Fin n => e ᵥ* Z ^ (j : ℕ)) B,
      hinv, Matrix.one_mul]
  rw [hfac, Matrix.det_mul_eq_sum_prod_mul_det_submatrix]
  refine Finset.sum_eq_zero fun f _ => ?_
  have h := hW (fun a => (f a : ℕ))
  have hsubm : (((Matrix.of fun j : Fin n => e ᵥ* Z ^ (j : ℕ)) * B).submatrix f id)
      = (Matrix.of fun a : Fin k => e ᵥ* Z ^ (f a : ℕ)) * B := rfl
  rw [hsubm, h, mul_zero]

section Field

variable {K : Type*} [Field K]

/-- The determinant of a square block of the identity matrix cut out by two strictly increasing
selections is `1` when the selections agree and `0` otherwise. -/
theorem det_one_submatrix_strictMono {I₀ I : Fin k → Fin n} (h₀ : StrictMono I₀) (h : StrictMono I) :
    ((1 : Matrix (Fin n) (Fin n) K).submatrix I₀ I).det = if I = I₀ then 1 else 0 := by
  classical
  by_cases hI : I = I₀
  · subst hI
    simp only [↓reduceIte]
    rw [Matrix.submatrix_one _ h.injective, Matrix.det_one]
  · simp only [hI, ↓reduceIte]
    have hex : ∃ b, ∀ a, I₀ a ≠ I b := by
      by_contra hcon
      apply hI
      have hmem : ∀ b, I b ∈ Finset.univ.image I₀ := by
        intro b
        by_contra hb
        exact hcon ⟨b, fun a ha => hb (ha ▸ Finset.mem_image_of_mem I₀ (Finset.mem_univ a))⟩
      have hcard : (Finset.univ.image I₀).card = k := by
        rw [Finset.card_image_of_injective _ h₀.injective, Finset.card_fin]
      have h1 : I = (Finset.univ.image I₀).orderEmbOfFin hcard :=
        Finset.orderEmbOfFin_unique hcard hmem h
      have h2 : I₀ = (Finset.univ.image I₀).orderEmbOfFin hcard :=
        Finset.orderEmbOfFin_unique hcard
          (fun a => Finset.mem_image_of_mem I₀ (Finset.mem_univ a)) h₀
      rw [h1, ← h2]
    obtain ⟨b, hb⟩ := hex
    refine Matrix.det_eq_zero_of_column_eq_zero b fun a => ?_
    simp [hb a]

/-- The matrix with rows `e, eZ, ..., eZ^(n-1)` is invertible when these rows are independent. -/
theorem isUnit_det_cyclic (Z : Matrix (Fin n) (Fin n) K) (e : Fin n → K)
    (he : LinearIndependent K fun j : Fin n => e ᵥ* Z ^ (j : ℕ)) :
    IsUnit (Matrix.of fun j : Fin n => e ᵥ* Z ^ (j : ℕ)).det := by
  have hrow : LinearIndependent K (Matrix.of fun j : Fin n => e ᵥ* Z ^ (j : ℕ)).row := he
  exact (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_row_iff_isUnit.mp hrow)

/-- **Independence of the minors (Theorem 4, N4(d)).**
Let `Z` be an `n × n` matrix over a field with a cyclic row vector `e`: the rows
`e, eZ, ..., eZ^(n-1)` are linearly independent.  Let the seed entries be indeterminates.  Then the
`k × k` minors of the sketch with rows `s, sZ, ..., sZ^(k-1)`, one for each increasing choice of
`k` columns, are linearly independent polynomials. -/
theorem linearIndependent_sketchMinor (Z : Matrix (Fin n) (Fin n) K) (e : Fin n → K)
    (he : LinearIndependent K fun j : Fin n => e ᵥ* Z ^ (j : ℕ)) (k : ℕ) :
    LinearIndependent K fun I : {I : Fin k → Fin n // StrictMono I} =>
      sketchMinor (Z.map C) (fun i => (X i : MvPolynomial (Fin n) K)) I.1 := by
  classical
  have : Fintype {I : Fin k → Fin n // StrictMono I} := Fintype.ofFinite _
  rw [Fintype.linearIndependent_iff]
  intro lam hrel I₀
  -- the same combination of minors of any rows `e Z^(u a)` vanishes
  have hG := sum_mul_det_eq_zero_of_relation Z e lam (fun I => I.1) hrel
  have hinv := Matrix.nonsing_inv_mul (Matrix.of fun j : Fin n => e ᵥ* Z ^ (j : ℕ))
    (isUnit_det_cyclic Z e he)
  -- expand the block of `E⁻¹ * E = 1` on rows `I₀` and columns `I`
  have hsub : ∀ I : {I : Fin k → Fin n // StrictMono I},
      ((1 : Matrix (Fin n) (Fin n) K).submatrix I₀.1 I.1).det
        = ∑ f : Fin k → Fin n,
            (∏ a, (Matrix.of fun j : Fin n => e ᵥ* Z ^ (j : ℕ))⁻¹ (I₀.1 a) (f a)) *
              (Matrix.of fun a b : Fin k => (e ᵥ* Z ^ (f a : ℕ)) (I.1 b)).det := by
    intro I
    rw [← hinv, Matrix.submatrix_mul _ _ I₀.1 id I.1 Function.bijective_id,
      Matrix.det_mul_eq_sum_prod_mul_det_submatrix]
    rfl
  have hsum0 : ∑ I : {I : Fin k → Fin n // StrictMono I},
      lam I * ((1 : Matrix (Fin n) (Fin n) K).submatrix I₀.1 I.1).det = 0 := by
    simp only [hsub, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun f _ => ?_
    have h := hG (fun a => (f a : ℕ))
    calc ∑ I : {I : Fin k → Fin n // StrictMono I},
          lam I * ((∏ a, (Matrix.of fun j : Fin n => e ᵥ* Z ^ (j : ℕ))⁻¹ (I₀.1 a) (f a)) *
            (Matrix.of fun a b : Fin k => (e ᵥ* Z ^ (f a : ℕ)) (I.1 b)).det)
        = (∏ a, (Matrix.of fun j : Fin n => e ᵥ* Z ^ (j : ℕ))⁻¹ (I₀.1 a) (f a)) *
            ∑ I : {I : Fin k → Fin n // StrictMono I},
              lam I * (Matrix.of fun a b : Fin k => (e ᵥ* Z ^ (f a : ℕ)) (I.1 b)).det := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun I _ => ?_
          ring
      _ = 0 := by rw [h, mul_zero]
  simp only [det_one_submatrix_strictMono I₀.2 (Subtype.property _), Subtype.val_inj, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum0
  exact hsum0

/-- **One-sided rank preservation as a polynomial statement (Theorem 5 (i), N4(a)).**
Let `Z` have a cyclic row vector and let `B` be an `n × k` matrix of rank `k`, in the form: some
`k × n` matrix `D` has `det (D * B) ≠ 0`.  Then `det (O_k(Z, s) * B)` is a nonzero polynomial in
the seed `s`. -/
theorem det_sketchRows_mul_ne_zero (Z : Matrix (Fin n) (Fin n) K) (e : Fin n → K)
    (he : LinearIndependent K fun j : Fin n => e ᵥ* Z ^ (j : ℕ)) {k : ℕ}
    (B : Matrix (Fin n) (Fin k) K) (hB : ∃ D : Matrix (Fin k) (Fin n) K, (D * B).det ≠ 0) :
    (sketchRows (Z.map C) (fun i => (X i : MvPolynomial (Fin n) K)) k * B.map C).det ≠ 0 := by
  intro hzero
  obtain ⟨D, hD⟩ := hB
  exact hD (det_mul_eq_zero_of_det_sketchRows_mul_eq_zero Z e (isUnit_det_cyclic Z e he) B hzero D)

/-- **Two-sided rank preservation as a polynomial statement (Theorem 6, N4(c)).**
Let `Z` and `Z'` have cyclic row vectors and let `A` have rank at least `k`, in the form: some
`P` and `Q` have `det (P * A * Q) ≠ 0`.  Then `det (O_k(Z, s) * A * O_k(Z', s')ᵀ)` is a nonzero
polynomial in the two seeds.  The inner polynomial ring holds the second seed `s'`, the outer one
the first seed `s`. -/
theorem det_two_sided_ne_zero (Z Z' : Matrix (Fin n) (Fin n) K) (e e' : Fin n → K)
    (he : LinearIndependent K fun j : Fin n => e ᵥ* Z ^ (j : ℕ))
    (he' : LinearIndependent K fun j : Fin n => e' ᵥ* Z' ^ (j : ℕ)) {k : ℕ}
    (A : Matrix (Fin n) (Fin n) K)
    (hA : ∃ (P : Matrix (Fin k) (Fin n) K) (Q : Matrix (Fin n) (Fin k) K), (P * A * Q).det ≠ 0) :
    (sketchRows ((Z.map C).map C)
        (fun i => (X i : MvPolynomial (Fin n) (MvPolynomial (Fin n) K))) k *
      ((A.map C * (sketchRows (Z'.map C)
        (fun i => (X i : MvPolynomial (Fin n) K)) k)ᵀ).map C)).det ≠ 0 := by
  intro hzero
  obtain ⟨P, Q, hPQ⟩ := hA
  -- the cyclic basis of `Z` stays invertible over the ring of the second seed
  have hmapE : (Matrix.of fun j : Fin n =>
        (fun i => (C (e i) : MvPolynomial (Fin n) K)) ᵥ* (Z.map C) ^ (j : ℕ))
      = (Matrix.of fun j : Fin n => e ᵥ* Z ^ (j : ℕ)).map C := by
    refine Matrix.ext fun j l => ?_
    have hpow : (Z.map (C : K →+* MvPolynomial (Fin n) K)) ^ (j : ℕ) = (Z ^ (j : ℕ)).map C := by
      rw [← RingHom.mapMatrix_apply, ← map_pow, RingHom.mapMatrix_apply]
    simp only [Matrix.of_apply, Matrix.map_apply]
    rw [hpow]
    exact (RingHom.map_vecMul C (Z ^ (j : ℕ)) e l).symm
  have hE₁ : IsUnit (Matrix.of fun j : Fin n =>
      (fun i => (C (e i) : MvPolynomial (Fin n) K)) ᵥ* (Z.map C) ^ (j : ℕ)).det := by
    rw [hmapE, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (isUnit_det_cyclic Z e he).map C
  have h1 := det_mul_eq_zero_of_det_sketchRows_mul_eq_zero (Z.map C)
    (fun i => (C (e i) : MvPolynomial (Fin n) K)) hE₁ _ hzero (P.map C)
  -- transpose to a one-sided statement for `Z'`
  have h2 : (sketchRows (Z'.map C) (fun i => (X i : MvPolynomial (Fin n) K)) k *
      ((P * A)ᵀ).map C).det = 0 := by
    rw [← Matrix.det_transpose, Matrix.transpose_mul, Matrix.transpose_map, Matrix.transpose_transpose,
      Matrix.map_mul, Matrix.mul_assoc]
    exact h1
  refine det_sketchRows_mul_ne_zero Z' e' he' ((P * A)ᵀ) ⟨Qᵀ, ?_⟩ h2
  rw [← Matrix.transpose_mul, Matrix.det_transpose]
  exact hPQ

end Field

end OrbitSketch
