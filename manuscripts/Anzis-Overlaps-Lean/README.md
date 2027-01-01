# Lean proofs for the Anzis papers on overlapping windows

Kareem Ibrahem · AARD project · 31 December 2026

[Formal statements](Statement.lean) · [Principal proofs](Verification.lean) · [Build and axiom report](Lean-check.txt)

This supplement covers selected results from three manuscripts. The proofs use finite fields of arbitrary order $q$ and rational probabilities obtained by counting finite tapes. The benchmark is $B_k=\prod_{i=1}^{k}(1-q^{-i})$. Each paper has a separate coverage guide.

| Paper | What Lean proves | Coverage guide |
| --- | --- | --- |
| [Weighted dependent extensions](../Anzis-Weighted-Extensions/Anzis-Weighted-Extensions.pdf) | Theorems 1 and 6, the consecutive case, the positive-prescription parts of Theorem 8 and Corollary 9, and an exact sum over insertions. | [Weighted extensions](Weighted-Extensions.md) |
| [Polynomial relations](../Anzis-Polynomial-Relations/Anzis-Polynomial-Relations.pdf) | Relation counts and the comparison and equality criterion of Theorem 4 for any number of independent groups of size one or two, with no width threshold. | [Polynomial relations](Polynomial-Relations.md) |
| [Joint ranks](../Anzis-Joint-Ranks/Anzis-Joint-Ranks.pdf) | The four-rank distribution, first moments, complementary minors, the initial widths and the signs of the numerical bounds. Theorem 1 for all widths still requires two probability estimates. | [Joint ranks](Joint-Ranks.md) |

## Reading the statements

In [Verification.lean](Verification.lean), `endpoint`, `cutoffs` and `small_groups` prove the indicated statements over every finite field. The proof of `paired_of_controls` takes `EvenControl` and `OddControl` as arguments. Both propositions are defined in [JointBounds.lean](JointBounds.lean). They compare the actual success probability with the lower estimates from the paper. They remain to be proved in Lean.

**The general Anzis inequality remains open in this work.** The theorem `general_iff_compensation` proves that it suffices and is necessary to control the weighted contribution from deficient prefixes. A second equivalence, `square_iff_sum` in [Aggregation.lean](Aggregation.lean), expresses the difference from the benchmark as a sum of signed terms. The proof permits cancellation. It leaves the sign of the sum undetermined for arbitrary starts.

## Reproduce the checks

Use Bash, Python 3.10 or later, Git and Lean 4.19.0. From this directory run

```sh
sha256sum -c SHA256SUMS
bash verify.sh
```

The first run uses Lake to obtain the pinned Mathlib dependencies and cache. To reuse a compiled checkout, set `MATHLIB_DIR` to the absolute path of Mathlib at revision `c44e0c8ee63ca166450922a373c7409c5d26b00b`. Set `ANZIS_JOBS=1` to use one compiler process at a time. The default is two.

[verify.py](verify.py) copies all 52 Lean modules to a temporary directory, rebuilds them with warnings treated as errors and checks the public theorem dependencies with Lean's axiom collector. The recorded run checked 270 named theorems and lemmas. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. The report prints the dependencies of 24 principal results. The count includes supporting lemmas and conditional implications.

An optional source comparison uses the neighboring [joint rank scripts](../Anzis-Joint-Ranks/). It regenerates the rational comparisons in memory and checks both Lean files byte for byte.

```sh
python3 -B generate_bounds.py --check
```

The compiler checks the polynomial proofs directly. The generator plays no role in the Lean build. Matching the generated expressions does not establish the stochastic estimates.

## Authorship

Kareem Ibrahem used OpenAI tools to develop and check this formalization. He used both OpenAI tools and Claude throughout the AARD project and takes responsibility for the work.
