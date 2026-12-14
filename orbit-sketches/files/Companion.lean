/-
The matrices of the companion-matrix corollary (Corollary 13): transposes of companion matrices.

For a monic polynomial `g`, the transpose of its companion matrix has the first basis vector as a
cyclic row vector, and its characteristic polynomial is `g`.  So the results on rank preservation
(which need a cyclic row vector) and the results on separation and counting (which need a
condition on the factors of the characteristic polynomial) all apply to it.  The companion matrix
and its characteristic polynomial are taken from the TauCeti library.
-/
import OrbitSketch.Minors
import OrbitSketch.Sketch
import TauCeti.LinearAlgebra.Matrix.Charpoly.Companion

open Matrix Polynomial

namespace OrbitSketch

variable {K : Type*} [Field K]

/-- The powers of a companion matrix move the first basis vector along the standard basis. -/
theorem companion_pow_mulVec_single (p : K[X]) (h0 : 0 < p.natDegree) :
    ∀ (i : ℕ) (hi : i < p.natDegree),
      (p.companion ^ i) *ᵥ (Pi.single ⟨0, h0⟩ 1 : Fin p.natDegree → K) = Pi.single ⟨i, hi⟩ 1 := by
  intro i
  induction i with
  | zero =>
    intro hi
    rw [pow_zero, Matrix.one_mulVec]
  | succ i ih =>
    intro hi
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih (Nat.lt_of_succ_lt hi)]
    funext l
    rw [Matrix.mulVec_single_one]
    simp only [Matrix.col_apply, Polynomial.companion_apply, Pi.single_apply, Fin.ext_iff]
    have hne : ¬ (i + 1 = p.natDegree) := Nat.ne_of_lt hi
    simp [hne]

/-- **A cyclic row vector for the companion-matrix corollary.**  For the transpose of a companion matrix the
rows `e, eZ, ..., eZ^(n-1)`, with `e` the first basis vector, are the standard basis. -/
theorem linearIndependent_vecMul_companion_transpose (p : K[X]) (h0 : 0 < p.natDegree) :
    LinearIndependent K fun j : Fin p.natDegree =>
      (Pi.single ⟨0, h0⟩ 1 : Fin p.natDegree → K) ᵥ* (p.companionᵀ) ^ (j : ℕ) := by
  have h : (fun j : Fin p.natDegree =>
      (Pi.single ⟨0, h0⟩ 1 : Fin p.natDegree → K) ᵥ* (p.companionᵀ) ^ (j : ℕ))
        = fun j => (Pi.basisFun K (Fin p.natDegree)) j := by
    funext j
    rw [← Matrix.transpose_pow, Matrix.vecMul_transpose, companion_pow_mulVec_single p h0 j j.2,
      Pi.basisFun_apply]
  rw [h]
  exact (Pi.basisFun K (Fin p.natDegree)).linearIndependent

/-- The characteristic polynomial of the transpose of the companion matrix of a monic `g` is
`g`. -/
theorem charpoly_companion_transpose {g : K[X]} (hg : g.Monic) : (g.companionᵀ).charpoly = g := by
  rw [Matrix.charpoly_transpose, Polynomial.charpoly_companion hg]

/-- **The companion matrices, rank preservation.**  For the transpose of the companion matrix of any
polynomial of positive degree, the minors of the generic sketch are linearly independent. -/
theorem linearIndependent_sketchMinor_companion (g : K[X]) (h0 : 0 < g.natDegree) (k : ℕ) :
    LinearIndependent K fun I : {I : Fin k → Fin g.natDegree // StrictMono I} =>
      sketchMinor ((g.companionᵀ).map MvPolynomial.C)
        (fun i => (MvPolynomial.X i : MvPolynomial (Fin g.natDegree) K)) I.1 :=
  linearIndependent_sketchMinor (g.companionᵀ) _
    (linearIndependent_vecMul_companion_transpose g h0) k

/-- **The companion matrices, separation (Corollary 13, item 1).**  Let `g` be monic with every irreducible
factor of degree at least `m`, and let `Z` be the transpose of its companion matrix.  With `m`
rows, every nonzero input has exactly `q^(n-m)` colliding seeds among the `q^n`. -/
theorem exact_separation_companion [Finite K] {g : K[X]} (hg : g.Monic) {m : ℕ}
    (hfac : ∀ z : K[X], Irreducible z → z ∣ g → m ≤ z.natDegree)
    (x : Fin g.natDegree → K) (hx : x ≠ 0) :
    Nat.card {s : Fin g.natDegree → K //
        ∀ j : Fin m, (((g.companionᵀ) ^ (j : ℕ)) *ᵥ x) ⬝ᵥ s = 0}
      = Nat.card K ^ (g.natDegree - m) := by
  refine exact_separation_charpoly (g.companionᵀ) (fun z hz hd => ?_) x hx
  rw [charpoly_companion_transpose hg] at hd
  exact hfac z hz hd

end OrbitSketch
