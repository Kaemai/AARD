/-
Orbit sketches. Part 2: from factor degrees to invertible operators.

If `χ` annihilates `a` and every irreducible factor of `χ` has degree at least `k`, then
`Σ_{j<k} c_j a^j` is a unit for every nonzero coefficient vector `c`.
-/
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.OfFn

open Polynomial

namespace OrbitSketch

/-- If `p` is coprime to a polynomial that annihilates `a`, then `p(a)` is a unit. -/
theorem isUnit_aeval_of_isCoprime {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (a : A) {p χ : R[X]} (hχ : aeval a χ = 0) (h : IsCoprime p χ) : IsUnit (aeval a p) := by
  obtain ⟨u, v, huv⟩ := h
  have h1 : aeval a u * aeval a p = 1 := by
    have h0 := congrArg (aeval a) huv
    simpa [hχ] using h0
  have h2 : aeval a p * aeval a u = 1 := by
    rw [← map_mul, mul_comm, map_mul]
    exact h1
  exact ⟨⟨aeval a p, aeval a u, h2, h1⟩, rfl⟩

/-- Evaluating the polynomial with coefficient vector `c`. -/
theorem aeval_ofFn {F A : Type*} [CommRing F] [DecidableEq F] [Ring A] [Algebra F A] {k : ℕ}
    (a : A) (c : Fin k → F) :
    aeval a (Polynomial.ofFn k c) = ∑ j : Fin k, c j • a ^ (j : ℕ) := by
  rw [Polynomial.ofFn_eq_sum_monomial, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.aeval_monomial, Algebra.smul_def]

/-- No irreducible factor of degree below `k`: every nonzero combination of
`1, a, ..., a^(k-1)` is a unit. -/
theorem isUnit_sum_smul_pow {F A : Type*} [Field F] [Ring A] [Algebra F A] (a : A) (χ : F[X])
    (hχ : aeval a χ = 0) {k : ℕ}
    (hfac : ∀ z : F[X], Irreducible z → z ∣ χ → k ≤ z.natDegree)
    (c : Fin k → F) (hc : c ≠ 0) : IsUnit (∑ j : Fin k, c j • a ^ (j : ℕ)) := by
  classical
  have hk : 1 ≤ k := by
    obtain ⟨i, -⟩ := Function.ne_iff.mp hc
    exact i.pos
  have hp0 : Polynomial.ofFn k c ≠ 0 := by
    intro h
    exact hc (Polynomial.injective_ofFn k (h.trans (map_zero (Polynomial.ofFn k)).symm))
  have hdeg : (Polynomial.ofFn k c).natDegree < k := Polynomial.ofFn_natDegree_lt hk c
  have hcop : IsCoprime (Polynomial.ofFn k c) χ := by
    refine isCoprime_of_irreducible_dvd (fun h => hp0 h.1) ?_
    intro z hz hzp hzχ
    have h1 := hfac z hz hzχ
    have h2 := Polynomial.natDegree_le_of_dvd hzp hp0
    omega
  have h3 := isUnit_aeval_of_isCoprime a hχ hcop
  rwa [aeval_ofFn] at h3

end OrbitSketch
