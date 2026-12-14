# Lean 4 formalization: reusing one Toeplitz seed

Machine-checked proofs for "Reusing one Toeplitz seed: proof of the exact rule for joint
uniformity" (version 4). Produced using Claude Mythos 5.2 (Anthropic) to execute and run the generator
architecture built by Kareem Ibrahem, within his AARD protocol.

Lean 4.14.0, Mathlib v4.14.0. Six files, 2,303 lines. No `sorry`; every theorem depends only on
Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), as `Check.lean`
prints for 30 of them.

## What is proved

`Toeplitz.lean` (definitions, Theorem 1 (i), (ii), part of (iv))

| Paper | Lean name | Statement |
|---|---|---|
| Lemma 1 (shift identity) | `pairing` | a combination of output symbols is the seed paired with the coefficients of `∑ f_l u_l` |
| Lemma 2 | `card_fiber_linear` | every value of a linear map is taken as often as the kernel is large |
| Theorem 1 (i) | `card_range_out`, `card_fiber` | the joint output takes `q^D` values, each from exactly `q^(n−D)` seeds |
| | `finrank_range_out` | `D` is the rank of the shifted inputs `x^i u_l` |
| Theorem 1 (ii) | `jointly_uniform_iff` | every output value occurs iff no `f_l` of degree `< k`, not all zero, has `∑ f_l u_l = 0` |
| | `out_surjective_iff_shiftRank` | the same condition is `D = kd` |
| Theorem 1 (iv) | `shifted_pair_not_surjective`, `hankel_shift` | an input and its shift fail for `k ≥ 2`; their outputs overlap under every seed |
| Corollary 1 | `one_input_surjective` | one nonzero input gives every output value |
| Corollary 2 | `not_surjective_of_lt` | no jointly uniform tuple if `kd > m + k − 1` |

`ToeplitzExtra.lean` (distance, the hash, Proposition 2, Theorem 5)

| Paper | Lean name | Statement |
|---|---|---|
| Lemma 3; Theorem 9, first half | `tv_linear` | for any linear map from a finite seed space, the distance of the output from uniform is `1 − |range| / |W|` |
| Theorem 1 (i), distance | `tv_out` | the distance from uniform is `1 − q^D / q^(kd)` |
| Theorem 1 (iii) | `card_fiber_hash`, `hash_surjective_iff` | the hash `h(x) = Sx + c` is jointly uniform at `x₀..x_d` iff the differences are |
| | `hash_pairwise`, `tv_hash` | pairwise independence; distance `1 − q^D / q^(kd)` |
| Theorem 1 (iv) | `shifted_pair_independent` | a nonzero input and its shift are linearly independent |
| Proposition 2 | `finrank_relSpace_add_shiftRank`, `relation_iff_forall_seed` | defect + rank = `kd`; relations are the equations among outputs that hold for every seed |
| Theorem 3, criterion | `pair_surjective_iff` | inputs `g·a`, `g·b` with `a`, `b` coprime are jointly uniform iff `k ≤ max(deg a, deg b)` |
| Theorem 5 | `exists_jointly_uniform_iff` | a jointly uniform tuple exists iff `kd ≤ m + k − 1` |

`ToeplitzPairs.lean` (two inputs)

| Paper | Lean name | Statement |
|---|---|---|
| Theorem 3 | `relSpace_pair`, `finrank_relSpace_pair`, `shiftRank_pair` | the relations are `h·(b, −a)` with `deg h < k − e`; defect `max(0, k − e)` |
| Theorem 1 (iv) | `shiftRank_shifted_pair`, `tv_shifted_pair` | `D = k + 1`; distance `1 − q^(k+1) / q^(2k)` |
| Proposition 6 | `card_jointly_uniform_pairs` | for `1 ≤ k ≤ m` the jointly uniform pairs number `(q^m − q^k)(q^m − q^(k−1))` |
| (new lemma) | `good_iff_of_rel` | a nonzero pair and any nonzero relation of it are jointly uniform at the same output lengths |
| (new lemma) | `exactSet_card_mul` | the double count `|E_k(m)|·(q − 1) = |E_k(k+1)|·(q^(m−k) − 1)` |

`ToeplitzSolutions.lean` (Lemma 5), `ToeplitzRandom.lean` (Theorem 7) and `ToeplitzGeneral.lean` (Theorem 9)

| Paper | Lean name | Statement |
|---|---|---|
| Lemma 5 | `combMap_surjective`, `card_solutions` | for `∑ w_l a_l = 1` of height `j ≤ m`, the solutions `u` of degree `< m` number `q^(dm − (m + j))` |
| Theorem 7 | `random_inputs_bound` | for `d ≥ 1`, `k = K + 1`, `K ≤ m`: (tuples not jointly uniform) / `q^(dm)` ≤ `(q^d − 1)/(q − 1) · q^((d−1)K) / q^m` |
| | `bad_count_bound` | the same in whole numbers: `(q − 1)·B·q^(m+K) ≤ q^(dm)·q^(dK)·(q^d − 1)` |
| (replaces Lemma 4) | `sum_pow_le_card_top`, `unimodular_unique` | `∑ q^(K − height f)` over primitive `f` is at most the number of tuples of exact degree `K` |
| (decomposition) | `exists_unimodular_decomp` | every nonzero tuple is a nonzero polynomial times a primitive tuple |
| Theorem 9, second half | `algebra_dictionary`, `coefficients_injective` | for an algebra-built family, the equations among outputs are the relations with coefficients in the span of the `b_i` |

"Jointly uniform" is stated as surjectivity of the seed-to-outputs map `out k u`; by `card_fiber`
every value then comes from the same number of seeds, and by `tv_out` the distance is zero
exactly in that case. Distances are computed in the rationals as `½ ∑_y |P(y) − 1/|W||`.

Three formal proofs follow a different route from the first written proof; all three routes are
in the paper (Section 6, remarks). Proposition 6 is proved by duality and double counting, not by
generating functions, so it does not use Lemma 4. Lemma 5 is proved directly from a Bézout
identity, so it does not use Theorem 4; "primitive" is stated as `∑ w_l a_l = 1`. Theorem 7
uses an inequality in place of the exact count of Lemma 4.

## Not formalized

- Theorem 4 (minimal indices) and its corollary. Published algebra; nothing formalized depends on it.
- Lemma 4 (the exact number of primitive tuples). Nothing formalized depends on it.
- Lemma 6 and Theorem 8 (the exact count for any number of inputs). They rest on a published theorem, Bender, Coley,
  Robbins and Rumsey (1992), Theorem 1, which is not in Mathlib. Nothing formalized depends on them.
- The table of families under Theorem 9 and the Toeplitz-indexing remark.

## To check

    lake exe cache get      # prebuilt Mathlib; or build from source, about 45 minutes on two cores
    lake build
    lake env lean Check.lean
