# Random Krylov matrices of a nonderogatory matrix (orbit sketches): Lean 4 formalization

Formal proofs for the results of *Random Krylov matrices of a nonderogatory matrix: independent
minors and rank preservation* (`Orbit_sketch_proof.pdf`, version 9). The numbers of the results are
those of versions 3 to 8; Section 1.4 of that document lists the numbers used in versions 1 and 2. In
the Lean names a Krylov matrix with a random first row is a *sketch*. Fourteen files, 2,991 lines, 116 theorems, no `sorry`.

The proofs were written with the AI model Claude Mythos 5.2 (Anthropic) and then checked by the
Lean kernel. The kernel accepts a proof only if every step follows from the definitions and
axioms, so a checked proof does not depend on how it was written. What a reader still has to judge
is whether the formal definitions and statements say what the written ones do.

## Versions

| Component | Version |
|---|---|
| Lean | 4.37.0-rc1 (`lean-toolchain`) |
| TauCeti | commit `2fb1468cbbede9e142a727e007e07dc2044920b8`, unmodified |
| Mathlib | commit `9a422c5b432b4aff2bbb4f8c6a3dd49f0c778e52`, the one TauCeti pins |

`lake-manifest.json` pins every package.

## Build and check

```
lake exe cache get      # optional: prebuilt Mathlib, if the cache server is reachable
lake build              # builds the 14 files (and their dependencies)
lake env lean Check.lean
```

Without the cache, `lake build` compiles the needed parts of Mathlib and TauCeti from source. In
our run that took about 40 minutes on two cores with 7 GB of memory.

`Check.lean` runs `#print axioms` on each of the 116 theorems and on the five library theorems used
as black boxes. Every line should end in `[propext, Classical.choice, Quot.sound]`, Lean's three
standard axioms. `check_output.txt` is the output of our run (98 lines).

## Definitions

| Lean | Meaning |
|---|---|
| `sketchRows Z s k` | the orbit sketch `O_k(Z, s)`: the `k × n` matrix with rows `s, sZ, ..., sZ^(k-1)` |
| `sketchMatrix Z B s` | `O_k(Z, s) B` for an `n × k` matrix `B` (a basis of the input subspace `W`) |
| `sketchMinor Z s I` | the maximal minor of `O_k(Z, s)` on the columns `I` |
| `twoSided Z A Z' s s'` | `O_k(Z, s) A O_k(Z', s')ᵀ`, the leading block of order `k` of the two-sided product |
| `krylovDim Z x` | `d_x`, the dimension of the span of `x, Zx, Z²x, ...` |
| `rankWeight Z k` | the sum of `q^(dim ker c(Z))` over the nonzero polynomials `c` of degree below `k` |
| `sketchKer Z s m` | the kernel of `O_m(Z, s)` |
| `orbitSpan Z U m` | the span of `Z^j u` for `u` in `U` and `j < m` |

Conventions. "Nonderogatory" appears in its cyclic-vector form: a row vector `e` with
`e, eZ, ..., eZ^(n-1)` linearly independent. Probabilities appear as counts with denominators
cleared: "at most `2r/(q-1)`" reads `(q - 1) * #bad ≤ 2 * r * #all`. A subspace `W` of dimension `k`
appears as an `n × k` matrix `B` of rank `k`. "`B` has rank `k`" is written either as surjectivity of
`v ↦ v ᵥ* B` or as the existence of `D` with `det (D * B) ≠ 0`; "`A` has rank at least `r`" either as
`r ≤ A.rank` or as the existence of `P`, `Q` with `det (P * A * Q) ≠ 0`.

## Results of the proof and their formal names

| Result | Lean name | File |
|---|---|---|
| Proposition 1 (i), separation law | `separation_law` (with `finrank_krylov`, `card_orthogonal_seeds`) | `Krylov`, `Sketch` |
| Proposition 1 (ii), exact separation | `exact_separation_charpoly`, `exact_separation` | `Sketch` |
| Theorem 4, independence of the minors | `linearIndependent_sketchMinor` | `Minors` |
| Theorem 5 (i), one-sided | `det_sketchRows_mul_ne_zero`, `isHomogeneous_det_sketchRows_mul`, `one_sided_schwartz_zippel` | `Minors`, `Design`, `Probability` |
| Theorem 5 (ii), derogatory matrices fail | `det_sketchMatrix_eq_zero_of_minpoly` | `Krylov` |
| Theorem 6, two-sided | `det_two_sided_ne_zero`, `two_sided_schwartz_zippel`, `leading_minors_schwartz_zippel` | `Minors`, `Probability` |
| Theorem 7 (i), (ii), counting bound | `one_sided_bound_rank` (every `Z`), `one_sided_bound_gcd` (cyclic row vector) | `General` |
| Theorem 7 (iii), no small factors | `one_sided_bound_charpoly`, `one_sided_bound` | `Sketch` |
| Theorem 8 (i), two-sided counting bound, first bound | `two_sided_bound_rank` (every `Z`, `Z'`) | `General` |
| Theorem 8 (ii), the bound for one minor, `2(1 - q^-k)/(q - 1)` | `two_sided_bound_charpoly` (operator form: `two_sided_bound`) | `TwoSided` |
| Theorem 8 (ii), the bound `1 - 2r/(q - 1)` for all minors up to order `r` | `linear_bound_charpoly` | `Linear` |
| Proposition 10, exact injectivity | `card_injective_eq_sum` | `Injectivity` |
| Proposition 12 (1), repeated blocks separate | `exact_separation_of_charpoly_eq_pow` | `Linear` |
| Proposition 12 (2), repeated blocks lose rank | `det_sketchMatrix_eq_zero_of_relation` | `Sketch` |
| Corollary 13 (1), companion matrices, separation | `exact_separation_companion` | `Companion` |
| Corollary 13 (3), companion matrices, rank preservation | `linear_bound_companion`, `leading_minors_schwartz_zippel_companion`, `linearIndependent_sketchMinor_companion` | `Design`, `Companion` |

Supporting statements worth reading: `natDegree_minpoly_eq_of_cyclic` (a cyclic row vector forces
the minimal polynomial to have degree `n`), `twoSided_submatrix_castLE` (the leading block of order
`k` of the two-sided matrix of order `r` is the two-sided matrix of order `k`),
`linearIndependent_vecMul_companion_transpose` and `charpoly_companion_transpose` (the transpose of
a companion matrix has the cyclic row vector `e_1` and characteristic polynomial `g`).

## How the statements differ from the written ones

- Proposition 1 (i) is the count: exactly `q^(n - min(m, d_x))` seeds send `x` to zero. Uniformity of the
  output on its image is the standard consequence for a linear map and is not stated separately.
- Theorem 4 follows the second of the two written proofs: alternants, Jacobi's bialternant formula (from TauCeti) and
  the Cauchy-Binet formula.
- Theorems 5 (i) and 6 are stated for a finite set `S` of any field. The three probability theorems
  give the bounds `k/|S|` (one-sided), `2k/|S|` (one leading minor) and `r(r+1)/|S|` (all leading
  minors).
- Theorem 8 (ii): the bound for one minor is a theorem of its own, `two_sided_bound_charpoly`. Versions 3 and 4 of
  the written document listed it as not formalized; that was an error in the document, not a change here.
- Theorem 7 is the form before grouping: the sum runs over the polynomials `c`, not over the
  divisors of the characteristic polynomial. The regrouping by `gcd(c, chi)` is not formalized.
- Proposition 12 (1) is stated for any `Z` whose characteristic polynomial is a power of an
  irreducible polynomial. Proposition 12 (2) is stated for any `Z` satisfying a polynomial relation of
  degree below `k`.
- Corollary 13 is stated for `Z` the transpose of the companion matrix of `g`, used on both sides.

## Added in version 9: Sections 13 and 16

The statements are about a finite field `K` that contains the field `F` (in the document, `K = F[t]/(g)`
with `g` irreducible, and multiplication by `h` is the matrix `M_h`), about `F`-subspaces `C` and `N` of
`K`, and about linear maps. They carry the mathematics of the results named; the passage to matrices
and to dimensions (for instance from `(q - 1) · #{h} ≤ (|C| - 1)(|N| - 1)` to the proportion `1/(q - 1)`) is
not formalized, and neither is anything about the random choices of the algorithm.

| Result | Lean name | File |
|---|---|---|
| Theorem 23, the identity, as a count of pairs | `generalPositionEquiv`, `card_generalPosition_pairs` | `GeneralPosition` |
| Theorem 23, the bound | `generalPosition_bound` | `GeneralPosition` |
| Corollary 24, for a linear map `A` of `K` | `not_disjoint_ker_range_mul_iff`, `nilpotent_blocks_bound`, `disjoint_ker_range_iff_ker_sq` | `GeneralPosition` |
| Proposition 34 (i), lower bound and exact count for a line | `generalPosition_lower`, `generalPosition_lower'`, `card_bad_of_line` | `GeneralPosition` |
| Proposition 34 (ii), the step `λ^q = λ` | `scattered_ratio_fixed` | `GeneralPosition` |
| Proposition 33 (i), (ii), the algebra: `b` in the range of `B^n` iff a polynomial with nonzero constant term annihilates it; Wiedemann's formula | `mem_range_pow_finrank_iff`, `exists_annihilator_of_mem_range_pow`, `mem_range_pow_of_annihilator`, `solution_of_annihilator` | `Solver` |
| Theorem 26 (b), as a count | `samplerFiberEquiv`, `card_sampler_fiber`, `sampler_mem_ker` | `Solver` |
| Proposition 35 (i), both cases | `not_disjoint_of_invariant_le_ker`, `not_disjoint_of_invariant_le_range` | `Solver` |
| Proposition 36 (i), certificate and count | `no_solution_of_certificate`, `card_ker_functional`, `card_missing_certificates` | `Solver` |


## Not formalized

Proposition 2 (generating function and readout law), Corollary 3 (readout bounds), Proposition 9
(exact benchmark), Proposition 11 (the law modulo `N`), the regrouping of Theorem 7 (ii) by divisors,
Corollary 13 (2), the first proof of Theorem 4 (by lowest terms), these results added in versions 4 to 8
(Corollaries 14, 15, 17, 18 and 22, the Lemma of Section 11, Theorems 16, 19 and 20, Propositions 21,
25, 27 and 28, Propositions 29, 30 and 31 and Corollary 32 of Section 15; of Sections 13 and 16 everything that is
not in the table "Added in version 9": Theorem 26 (a) and (c), the counts of rounds in Proposition 33, Proposition 34
(iii) and (iv), Proposition 35 (ii), Proposition 36 (ii)),
and the
existence of a cyclic row vector for a matrix whose minimal polynomial has degree `n`. Nothing formalized depends on
any of these. For the results added in versions 4 to 8 the evidence is the written proofs and the test files; in
particular Theorems 19 and 20 (nonsingular seeds, and the bound `2r/(q - 1)` for unit triangular Toeplitz matrices)
and Propositions 27 and 28 on Jacobi-Trudi determinants are not machine-checked. Versions 6, 7 and 8 changed no Lean
file; version 9 added `GeneralPosition.lean` and `Solver.lean` (23 theorems). The items up to
version 6 are within reach of Lean and Mathlib and were left out for time. Of the items of version 7 (Section 15, a
fixed seed read through a sliding window), Proposition 31 rests on theorems of Diophantine approximation that are not
in Mathlib, and Corollary 32 (a) and (b) assume a hypothesis, an effective solution of the Skolem problem, that the
document does not prove. A Lean statement of that hypothesis with `sorry` in place of its proof was supplied to the
author; it is not part of this project, which contains no `sorry`. The items of version 8 (Section 16) are formalized in part,
as the table "Added in version 9" says, and are tested by the eighth test file, `orbit_sketch_benchmark.py`. Propositions 2, 9 and 11 and Corollary 3 restate
published or elementary results; Section 1.4 of the proof document gives the sources.

## Library theorems used as black boxes

| Theorem | Library | Used for |
|---|---|---|
| `TauCeti.diagramSchurPoly_mul_alternant` (Jacobi's bialternant formula) | TauCeti | Theorem 4 |
| `Matrix.det_mul_eq_sum_prod_mul_det_submatrix` (Cauchy-Binet) | TauCeti | Theorems 4, 5, 6 |
| `TauCeti.sum_submodule_le_neg_pow_mul_pow_choose` (alternating sum over subspaces) | TauCeti | Proposition 10 |
| `Polynomial.charpoly_companion` | TauCeti | Corollary 13 |
| `MvPolynomial.schwartz_zippel_totalDegree` (Schwartz-Zippel lemma) | Mathlib | Theorem 6 |

## What is trusted

The kernel checks every proof again, those of the libraries included, so no library is trusted for
the correctness of a proof. Three things are trusted.

1. The Lean kernel in the version used. It is a release candidate (4.37.0-rc1), because the pinned
   TauCeti requires it.
2. The definitions that occur in the statements. They come from Mathlib and from this project
   (`Sketch.lean`, `Minors.lean`), with one exception: the companion matrix `Polynomial.companion`
   is defined in TauCeti. `Companion.lean` proves the two properties of it that are used (the
   cyclic row vector, and the characteristic polynomial through `Polynomial.charpoly_companion`).
3. That the formal statements say what the written ones mean.

TauCeti is a younger and less reviewed library than Mathlib. Four of the five black boxes above
come from it. `Check.lean` runs `#print axioms` on them as well, and reports only the three
standard axioms.

## Files

| File | Lines | Content |
|---|---|---|
| `Counting.lean` | 83 | a double count used by the counting bounds |
| `Poly.lean` | 59 | `c(Z)` is invertible when `c` is coprime to an annihilating polynomial |
| `Sketch.lean` | 232 | exact separation, the one-sided bound without small factors |
| `TwoSided.lean` | 208 | the two-sided bound without small factors |
| `Minors.lean` | 582 | independence of the minors; the one-sided and two-sided determinants are nonzero polynomials |
| `Linear.lean` | 102 | the linear bound; matrices with repeated blocks |
| `Krylov.lean` | 206 | the separation law in full; derogatory matrices fail |
| `Probability.lean` | 278 | bounds with seeds from a finite set, by the Schwartz-Zippel lemma |
| `General.lean` | 328 | counting bounds for every matrix |
| `Injectivity.lean` | 146 | exact injectivity on a subspace |
| `Companion.lean` | 79 | transposes of companion matrices |
| `Design.lean` | 107 | homogeneity; the companion-matrix corollary assembled |
| `GeneralPosition.lean` | 310 | Theorem 23, Corollary 24 and parts of Proposition 34: subspaces of a field in general position |
| `Solver.lean` | 271 | the algebra of the solver: Proposition 33, Theorem 26 (b), Propositions 35 (i) and 36 (i) |
