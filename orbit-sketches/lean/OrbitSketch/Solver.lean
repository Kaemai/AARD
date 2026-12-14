/-
The algebra behind the solver of Section 13 and its evaluation in Section 16.

* `solution_of_annihilator`, `mem_range_pow_of_annihilator`, `exists_annihilator_of_mem_range_pow`,
  `mem_range_pow_finrank_iff`: the algebraic core of Proposition 33.  A vector `b` is annihilated
  by a polynomial in `B` with nonzero constant term exactly when `b` lies in the range of `B ^ n`,
  `n = dim V`; and then Wiedemann's formula gives a solution of `B x = b`.  (The probabilistic
  statements of Proposition 33 about the rounds of the algorithm are not formalized.)
* `not_disjoint_of_invariant_le_ker`, `not_disjoint_of_invariant_le_range`: Proposition 35 (i).
  A multiplier that carries a subspace `W` to itself fails on every matrix placed against `W`.
* `samplerFiberEquiv`, `card_sampler_fiber`: Theorem 26 (b).  For any way `S` of solving
  consistent systems, the map `v ↦ v - S (A v)` takes every value in the null space of `A` equally
  often, so it carries a uniform `v` to a uniform null vector.
* `no_solution_of_certificate`, `card_ker_functional`, `card_missing_certificates`:
  Proposition 36 (i).  A left null vector `w` with `w · b ≠ 0` proves that `A x = b` has no
  solution, and exactly one left null vector in `q` has `w · b = 0`.
-/
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Data.Matrix.Mul
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Quotient.Card
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

open Polynomial Module

namespace OrbitSketch

section Wiedemann

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- A polynomial in `B` is `B` times the polynomial with the constant term removed and the
variable divided out, plus the constant term. -/
theorem aeval_eq_mul_divX_add (B : Module.End F V) (f : F[X]) :
    aeval B f = B * aeval B f.divX + algebraMap F (Module.End F V) (f.coeff 0) := by
  conv_lhs => rw [← X_mul_divX_add f]
  rw [map_add, map_mul, aeval_X, aeval_C]

/-- **Wiedemann's formula.**  If `f(B) b = 0` and `f(0) ≠ 0`, then
`x = -f(0)⁻¹ · ((f - f(0))/X)(B) b` solves `B x = b`. -/
theorem solution_of_annihilator (B : Module.End F V) (f : F[X]) (b : V)
    (hf : f.coeff 0 ≠ 0) (h : aeval B f b = 0) :
    B (-(f.coeff 0)⁻¹ • aeval B f.divX b) = b := by
  rw [aeval_eq_mul_divX_add] at h
  have h1 : B (aeval B f.divX b) + f.coeff 0 • b = 0 := by
    simpa [Module.algebraMap_end_apply] using h
  have h2 : B (aeval B f.divX b) = -(f.coeff 0 • b) := eq_neg_of_add_eq_zero_left h1
  rw [map_smul, h2, smul_neg, neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ hf, one_smul]

/-- Polynomials in `B` commute with powers of `B`. -/
theorem aeval_apply_pow_apply (B : Module.End F V) (p : F[X]) (k : ℕ) (y : V) :
    aeval B p ((B ^ k) y) = (B ^ k) (aeval B p y) := by
  have h : aeval B p * B ^ k = B ^ k * aeval B p := by
    have h1 : B ^ k = aeval B (X ^ k : F[X]) := by rw [map_pow, aeval_X]
    rw [h1, ← map_mul, ← map_mul, mul_comm]
  have h2 := congrArg (fun T : Module.End F V => T y) h
  simpa using h2

/-- If `f(B) b = 0` and `f(0) ≠ 0`, then `b` lies in the range of every power of `B`. -/
theorem mem_range_pow_of_annihilator (B : Module.End F V) (f : F[X]) (b : V)
    (hf : f.coeff 0 ≠ 0) (h : aeval B f b = 0) (k : ℕ) :
    b ∈ LinearMap.range (B ^ k) := by
  induction k with
  | zero => exact ⟨b, by simp⟩
  | succ k ih =>
    obtain ⟨y, hy⟩ := ih
    refine ⟨-(f.coeff 0)⁻¹ • aeval B f.divX y, ?_⟩
    have h1 := solution_of_annihilator B f b hf h
    rw [← hy, aeval_apply_pow_apply] at h1
    rw [pow_succ', mul_apply_eq_comp, map_smul, ← map_smul]
    rw [← map_smul] at h1
    rw [hy] at h1
    exact h1

variable [FiniteDimensional F V]

/-- If `b` lies in the range of `B ^ n`, `n = dim V`, then a polynomial with nonzero constant term
annihilates `b`: the part of the minimal polynomial of `B` that is prime to `X`. -/
theorem exists_annihilator_of_mem_range_pow (B : Module.End F V) (b : V)
    (hb : b ∈ LinearMap.range (B ^ finrank F V)) :
    ∃ f : F[X], f.coeff 0 ≠ 0 ∧ aeval B f b = 0 := by
  have hint : IsIntegral F B := IsIntegral.of_finite F B
  have hμ : minpoly F B ≠ 0 := minpoly.ne_zero hint
  obtain ⟨g, hg, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd (minpoly F B) hμ 0
  rw [C_0, sub_zero] at hg hnd
  set m := rootMultiplicity 0 (minpoly F B) with hm
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact hμ (by rw [hg, mul_zero])
  refine ⟨g, fun h0 => hnd (X_dvd_iff.mpr h0), ?_⟩
  -- the multiplicity of the root 0 is at most the dimension
  have hdeg : m ≤ finrank F V := by
    have h1 : (minpoly F B).natDegree ≤ (LinearMap.charpoly B).natDegree :=
      natDegree_le_of_dvd (LinearMap.minpoly_dvd_charpoly B) (LinearMap.charpoly_monic B).ne_zero
    rw [LinearMap.charpoly_natDegree] at h1
    have h2 : (minpoly F B).natDegree = m + g.natDegree := by
      conv_lhs => rw [hg]
      rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hg0, natDegree_X_pow]
    omega
  obtain ⟨y, rfl⟩ := hb
  rw [aeval_apply_pow_apply]
  have h3 : (B ^ finrank F V) (aeval B g y) = aeval B (X ^ (finrank F V - m) * minpoly F B) y := by
    have h4 : (X ^ (finrank F V - m) * minpoly F B : F[X]) = X ^ finrank F V * g := by
      conv_lhs => rw [hg]
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hdeg]
    rw [h4, map_mul, map_pow, aeval_X, mul_apply_eq_comp]
  rw [h3, map_mul, minpoly.aeval, mul_zero]
  rfl

/-- **The algebraic core of Proposition 33.**  For an endomorphism `B` of a space of dimension `n`:
a polynomial in `B` with nonzero constant term annihilates `b` exactly when `b` lies in the range
of `B ^ n`.  With `B = A P` this is the criterion for the solver to answer. -/
theorem mem_range_pow_finrank_iff (B : Module.End F V) (b : V) :
    b ∈ LinearMap.range (B ^ finrank F V) ↔ ∃ f : F[X], f.coeff 0 ≠ 0 ∧ aeval B f b = 0 :=
  ⟨exists_annihilator_of_mem_range_pow B b,
    fun ⟨f, hf, h⟩ => mem_range_pow_of_annihilator B f b hf h _⟩

end Wiedemann

section Invariant

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- **Proposition 35 (i), first case.**  Let the invertible map `P` carry the subspace `W` to
itself.  If the null space of `A` contains `W` and the range of `A` meets `W`, then the kernel of
`A P` meets its range: the multiplier `P` fails on `A`. -/
theorem not_disjoint_of_invariant_le_ker (A : V →ₗ[F] V) (P : V ≃ₗ[F] V) (W : Submodule F V)
    (hP : W.map (P : V →ₗ[F] V) = W) (hW : W ≤ LinearMap.ker A)
    (h : ¬ Disjoint (LinearMap.range A) W) :
    ¬ Disjoint (LinearMap.ker (A ∘ₗ (P : V →ₗ[F] V)))
      (LinearMap.range (A ∘ₗ (P : V →ₗ[F] V))) := by
  have hrange : LinearMap.range (A ∘ₗ (P : V →ₗ[F] V)) = LinearMap.range A :=
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr P.surjective)
  rw [hrange]
  intro hdis
  apply h
  rw [Submodule.disjoint_def] at hdis ⊢
  intro x hxr hxW
  refine hdis x ?_ hxr
  have hPx : (P : V →ₗ[F] V) x ∈ W := by
    rw [← hP]
    exact Submodule.mem_map_of_mem hxW
  have := hW hPx
  simpa using this

/-- **Proposition 35 (i), second case.**  Let the invertible map `P` carry the subspace `W` to
itself.  If the range of `A` contains `W` and the null space of `A` meets `W`, then the kernel of
`A P` meets its range. -/
theorem not_disjoint_of_invariant_le_range (A : V →ₗ[F] V) (P : V ≃ₗ[F] V) (W : Submodule F V)
    (hP : W.map (P : V →ₗ[F] V) = W) (hW : W ≤ LinearMap.range A)
    (h : ¬ Disjoint (LinearMap.ker A) W) :
    ¬ Disjoint (LinearMap.ker (A ∘ₗ (P : V →ₗ[F] V)))
      (LinearMap.range (A ∘ₗ (P : V →ₗ[F] V))) := by
  have hrange : LinearMap.range (A ∘ₗ (P : V →ₗ[F] V)) = LinearMap.range A :=
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr P.surjective)
  rw [hrange]
  intro hdis
  apply h
  rw [Submodule.disjoint_def] at hdis ⊢
  intro x hxk hxW
  -- `x = P w` with `w ∈ W`
  have hx' : x ∈ W.map (P : V →ₗ[F] V) := by rw [hP]; exact hxW
  obtain ⟨w, hwW, rfl⟩ := hx'
  have hw0 : w = 0 := by
    refine hdis w ?_ (hW hwW)
    have : A ((P : V →ₗ[F] V) w) = 0 := by simpa using hxk
    simpa using this
  rw [hw0, map_zero]

end Invariant

section Sampler

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- Let `S` solve consistent systems: `A (S b) = b` for `b` in the range of `A`.  For `k` in the
null space, the vectors `v` with `v - S (A v) = k` correspond to the range of `A`, by `v ↦ A v`. -/
def samplerFiberEquiv (A : V →ₗ[F] V) (S : V → V)
    (hS : ∀ b ∈ LinearMap.range A, A (S b) = b) {k : V} (hk : k ∈ LinearMap.ker A) :
    {v : V // v - S (A v) = k} ≃ LinearMap.range A where
  toFun v := ⟨A v.1, ⟨v.1, rfl⟩⟩
  invFun b := ⟨S b.1 + k, by
    have hk0 : A k = 0 := by simpa using hk
    rw [map_add, hS b.1 b.2, hk0, add_zero, add_sub_cancel_left]⟩
  left_inv v := by
    apply Subtype.ext
    obtain ⟨v, h⟩ := v
    simp only
    exact (eq_sub_iff_add_eq'.mp h.symm)
  right_inv b := by
    apply Subtype.ext
    have hk0 : A k = 0 := by simpa using hk
    simp only
    rw [map_add, hS b.1 b.2, hk0, add_zero]

/-- **Theorem 26 (b), as a count.**  Every null vector `k` is the value of `v - S (A v)` for exactly
`|range A|` vectors `v`: the same number for every `k`, so a uniform `v` gives a uniform null
vector.  (For a randomized `S` the statement holds for each outcome of its choices.) -/
theorem card_sampler_fiber (A : V →ₗ[F] V) (S : V → V)
    (hS : ∀ b ∈ LinearMap.range A, A (S b) = b) {k : V} (hk : k ∈ LinearMap.ker A) :
    Nat.card {v : V // v - S (A v) = k} = Nat.card (LinearMap.range A) :=
  Nat.card_congr (samplerFiberEquiv A S hS hk)

/-- The value `v - S (A v)` always lies in the null space. -/
theorem sampler_mem_ker (A : V →ₗ[F] V) (S : V → V)
    (hS : ∀ b ∈ LinearMap.range A, A (S b) = b) (v : V) :
    v - S (A v) ∈ LinearMap.ker A := by
  rw [LinearMap.mem_ker, map_sub, hS (A v) ⟨v, rfl⟩, sub_self]

end Sampler

section Certificate

variable {F : Type*} [Field F]

/-- **Proposition 36 (i), the certificate.**  If `w A = 0` and `w · b ≠ 0`, the system `A x = b` has
no solution. -/
theorem no_solution_of_certificate {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n F) (b : m → F) (w : m → F)
    (hw : Matrix.vecMul w A = 0) (hb : dotProduct w b ≠ 0) (x : n → F) :
    Matrix.mulVec A x ≠ b := by
  intro h
  apply hb
  rw [← h, Matrix.dotProduct_mulVec, hw, zero_dotProduct]

/-- A nonzero linear functional on a finite space vanishes on exactly one vector in `q`. -/
theorem card_ker_functional {M : Type*} [AddCommGroup M] [Module F M]
    (φ : M →ₗ[F] F) (hφ : φ ≠ 0) :
    Nat.card F * Nat.card (LinearMap.ker φ) = Nat.card M := by
  have hsurj : Function.Surjective φ := by
    have hex : ∃ v, φ v ≠ 0 := by
      by_contra hne
      apply hφ
      ext v
      by_contra hv
      exact hne ⟨v, hv⟩
    obtain ⟨v, hv⟩ := hex
    intro c
    exact ⟨(c * (φ v)⁻¹) • v, by rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hv, mul_one]⟩
  rw [Submodule.card_eq_card_quotient_mul_card (LinearMap.ker φ),
    Nat.card_congr (φ.quotKerEquivOfSurjective hsurj).toEquiv, mul_comm]

/-- **Proposition 36 (i), the probability.**  Let `N'` be the left null space and suppose that some
`w ∈ N'` has `w · b ≠ 0` (that is, `b` is not in the column space).  Then the `w ∈ N'` with
`w · b = 0` are exactly one in `q`: a uniform left null vector fails to certify with probability
`1/q`. -/
theorem card_missing_certificates {ι : Type*} [Fintype ι] (N' : Submodule F (ι → F))
    (b : ι → F) (h : ∃ w ∈ N', dotProduct w b ≠ 0) :
    Nat.card F * Nat.card {w : N' // dotProduct (w : ι → F) b = 0} = Nat.card N' := by
  let φ : N' →ₗ[F] F :=
    { toFun := fun w => dotProduct (w : ι → F) b
      map_add' := fun v w => by simp [add_dotProduct]
      map_smul' := fun c w => by simp [smul_dotProduct] }
  have hφ : φ ≠ 0 := by
    obtain ⟨w, hwN, hw⟩ := h
    intro h0
    apply hw
    have := congrArg (fun ψ : N' →ₗ[F] F => ψ ⟨w, hwN⟩) h0
    simpa [φ] using this
  have he : {w : N' // dotProduct (w : ι → F) b = 0} ≃ LinearMap.ker φ :=
    Equiv.subtypeEquivRight fun w => by simp [φ]
  rw [Nat.card_congr he]
  exact card_ker_functional φ hφ

end Certificate

end OrbitSketch
