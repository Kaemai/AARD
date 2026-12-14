import Mathlib.FieldTheory.Finite.Polynomial
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.LinearAlgebra.Vandermonde

/-
AARD mechanisms, addendum: reduced forms, the carry principle and class sums (R51 and R52).
Produced using Claude to execute and run the generator architecture built by Kareem Ibrahem.

R51.  In Jordan coordinates the minors of a Krylov sketch are forms whose exponents are bounded by the multiplicities of
the characteristic polynomial.  `reduced_eval_ne_zero`: a nonzero polynomial with all exponents at most `q - 1` has a
nonzero value on `F_q ^ σ`; this is the case in which no coordinate can overflow.  `carry_free_eval_ne_zero`: a form
with at least one monomial whose exponents are all below `q` has a nonzero value (the carry principle for coordinates
in the field; it is an instance of the Combinatorial Nullstellensatz).

R52.  `class_sums_vanish`: a sum of `e` exponential terms with distinct bases that vanishes at `e` consecutive shifts
has all coefficients zero.  Applied to the classes of equal products it says that a subspace fails at every window
exactly when the coefficients cancel inside every class.
-/

open MvPolynomial

namespace Aard

universe u

/-- A nonzero polynomial over a finite field with `q` elements in which every exponent is at most `q - 1` takes a
nonzero value. The variables and the field live in one universe, as in the library lemma used. -/
theorem reduced_eval_ne_zero {K σ : Type u} [Field K] [Fintype K] [Finite σ] (p : MvPolynomial σ K) (hp : p ≠ 0)
    (hdeg : ∀ m ∈ p.support, ∀ i, m i ≤ Fintype.card K - 1) : ∃ v : σ → K, eval v p ≠ 0 := by
  by_contra h
  push Not at h
  apply hp
  apply eq_zero_of_eval_eq_zero σ K p h
  rw [mem_restrictDegree]
  exact hdeg

/-- The carry principle for coordinates in the field: a form with one monomial whose exponents are all below `q`
takes a nonzero value on `K ^ σ`, whatever its other monomials are. -/
theorem carry_free_eval_ne_zero {K σ : Type*} [Field K] [Fintype K] [Finite σ] {k : ℕ} (P : MvPolynomial σ K)
    (hP : P.IsHomogeneous k) (t : σ →₀ ℕ) (ht : P.coeff t ≠ 0) (hq : ∀ i, t i < Fintype.card K) :
    ∃ v : σ → K, eval v P ≠ 0 := by
  have hne : P ≠ 0 := by
    rintro rfl
    simp at ht
  have hdeg : P.totalDegree = t.degree := by
    rw [hP.totalDegree hne, Finsupp.degree_apply]
    exact hP.degree_eq_sum_deg_support (mem_support_iff.mpr ht)
  obtain ⟨s, -, hs⟩ := combinatorial_nullstellensatz_exists_eval_ne_zero P t ht hdeg (fun _ => Finset.univ)
    (by intro i; simpa [Finset.card_univ] using hq i)
  exact ⟨s, hs⟩

/-- The identity test in coefficient form: a sum of `e` exponential terms with distinct bases that vanishes at the
shifts `0, …, e - 1` has all coefficients zero. -/
theorem class_sums_vanish {K : Type*} [Field K] {e : ℕ} (x : Fin e → K) (hx : Function.Injective x) (g : Fin e → K)
    (h : ∀ m : Fin e, ∑ r, g r * x r ^ (m : ℕ) = 0) : g = 0 := by
  have hdet : (Matrix.vandermonde x).det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hx
  apply Matrix.eq_zero_of_vecMul_eq_zero hdet
  funext m
  simp only [Matrix.vecMul, dotProduct, Matrix.vandermonde_apply, Pi.zero_apply]
  exact h m

end Aard
