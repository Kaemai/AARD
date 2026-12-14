/-
Homogeneity of the generic determinant (the last clause of Theorem 5 (i)), and the bounds for rank
preservation assembled for the matrices of the companion-matrix corollary (Corollary 13, item 3): transposes of
companion matrices.
-/
import OrbitSketch.Probability
import OrbitSketch.Linear
import OrbitSketch.Companion
import Mathlib.RingTheory.MvPolynomial.Homogeneous

open Matrix Finset

namespace OrbitSketch

section Homogeneous

open MvPolynomial

variable {K : Type*} [Field K] {n k : ℕ}

/-- A determinant of order `k` whose entries are homogeneous of degree one is homogeneous of
degree `k`. -/
theorem isHomogeneous_det_of_entries {σ : Type*} (M : Matrix (Fin k) (Fin k) (MvPolynomial σ K))
    (h : ∀ a b, (M a b).IsHomogeneous 1) : M.det.IsHomogeneous k := by
  rw [Matrix.det_apply']
  refine IsHomogeneous.sum _ _ _ fun τ _ => ?_
  have h1 : (((Equiv.Perm.sign τ : ℤ) : MvPolynomial σ K)).IsHomogeneous 0 := by
    rw [← map_intCast (C : K →+* MvPolynomial σ K)]
    exact isHomogeneous_C _ _
  have h2 : (∏ i, M (τ i) i).IsHomogeneous (∑ _i : Fin k, 1) :=
    IsHomogeneous.prod _ _ _ fun i _ => h (τ i) i
  have h3 : (0 + ∑ _i : Fin k, 1) = k := by simp
  have h4 := h1.mul h2
  rw [h3] at h4
  exact h4

/-- **Theorem 5 (i), homogeneity.**  The determinant of the generic sketch times `B` is homogeneous of
degree `k` in the seed variables. -/
theorem isHomogeneous_det_sketchRows_mul (Z : Matrix (Fin n) (Fin n) K)
    (B : Matrix (Fin n) (Fin k) K) :
    (sketchRows (Z.map C) (fun i => (X i : MvPolynomial (Fin n) K)) k * B.map C).det.IsHomogeneous
      k := by
  refine isHomogeneous_det_of_entries _ fun a b => ?_
  have hpow : (Z.map (C : K →+* MvPolynomial (Fin n) K)) ^ (a : ℕ) = (Z ^ (a : ℕ)).map C := by
    rw [← RingHom.mapMatrix_apply, ← map_pow, RingHom.mapMatrix_apply]
  rw [Matrix.mul_apply]
  refine IsHomogeneous.sum _ _ _ fun l _ => ?_
  have h1 : (sketchRows (Z.map C) (fun i => (X i : MvPolynomial (Fin n) K)) k a l).IsHomogeneous
      1 := by
    change (∑ i, (X i : MvPolynomial (Fin n) K) * ((Z.map C) ^ (a : ℕ)) i l).IsHomogeneous 1
    rw [hpow]
    refine IsHomogeneous.sum _ _ _ fun i _ => ?_
    rw [Matrix.map_apply]
    exact (isHomogeneous_X K i).mul (isHomogeneous_C _ _)
  have h2 : ((B.map (C : K →+* MvPolynomial (Fin n) K)) l b).IsHomogeneous 0 := by
    rw [Matrix.map_apply]
    exact isHomogeneous_C _ _
  exact h1.mul h2

end Homogeneous

section Design

open Polynomial

variable {K : Type*} [Field K]

/-- **The companion matrices, rank preservation with seeds from a sample set (Corollary 13, item 3).**
Let `g` have positive degree `n` and let `Z` be the transpose of its companion matrix, used on both
sides.  If `A` has rank at least `r` and the `2n` seed entries are drawn from a finite set `S`,
then some leading minor of order `1, ..., r` of `O_n(Z, s) A O_n(Z, s')ᵀ` vanishes for at most
`r (r + 1) |S|^(2n - 1)` of the `|S|^(2n)` pairs of seeds. -/
theorem leading_minors_schwartz_zippel_companion [DecidableEq K] (g : K[X])
    (h0 : 0 < g.natDegree) (A : Matrix (Fin g.natDegree) (Fin g.natDegree) K) {r : ℕ}
    (hA : ∃ (P : Matrix (Fin r) (Fin g.natDegree) K) (Q : Matrix (Fin g.natDegree) (Fin r) K),
      (P * A * Q).det ≠ 0)
    (S : Finset K) :
    #{p ∈ (Fintype.piFinset fun _ : Fin g.natDegree => S) ×ˢ
          (Fintype.piFinset fun _ : Fin g.natDegree => S) |
        ∃ i : Fin r,
          (twoSided (k := (i : ℕ) + 1) (g.companionᵀ) A (g.companionᵀ) p.1 p.2).det = 0} * #S
      ≤ r * (r + 1) * (#S ^ g.natDegree * #S ^ g.natDegree) :=
  leading_minors_schwartz_zippel (g.companionᵀ) (g.companionᵀ) _ _
    (linearIndependent_vecMul_companion_transpose g h0)
    (linearIndependent_vecMul_companion_transpose g h0) A hA S

/-- **The companion matrices, the linear bound (Corollary 13, item 3).**  Let `g` be monic of degree `n`
over a field with `q` elements, with every irreducible factor of degree at least `r`, and let `Z`
be the transpose of its companion matrix, used on both sides.  If `A` has rank at least `r`, then
some leading minor of order `1, ..., r` of `O_n(Z, s) A O_n(Z, s')ᵀ` vanishes for at most
`2 r q^(2n) / (q - 1)` of the `q^(2n)` pairs of seeds. -/
theorem linear_bound_companion [Finite K] {g : K[X]} (hg : g.Monic) {r : ℕ}
    (hfac : ∀ z : K[X], Irreducible z → z ∣ g → r ≤ z.natDegree)
    (A : Matrix (Fin g.natDegree) (Fin g.natDegree) K) (hA : r ≤ A.rank) :
    (Nat.card K - 1) * Nat.card {p : (Fin g.natDegree → K) × (Fin g.natDegree → K) //
        ∃ k : Fin r,
          (twoSided (k := (k : ℕ) + 1) (g.companionᵀ) A (g.companionᵀ) p.1 p.2).det = 0}
      ≤ 2 * r * (Nat.card K ^ g.natDegree * Nat.card K ^ g.natDegree) := by
  have h : ∀ z : K[X], Irreducible z → z ∣ (g.companionᵀ).charpoly → r ≤ z.natDegree := by
    intro z hz hd
    rw [charpoly_companion_transpose hg] at hd
    exact hfac z hz hd
  exact linear_bound_charpoly (g.companionᵀ) (g.companionᵀ) A h h hA

end Design

end OrbitSketch
