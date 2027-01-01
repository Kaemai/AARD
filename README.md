# AARD
Arithmetic Abstraction and Relational Discovery

## Research manuscripts by Kareem Ibrahem

ORCID <https://orcid.org/0009-0000-9561-9321>

[**Main findings and verification guide**](manuscripts/Review-Guide.pdf) · [Open questions](manuscripts/Open-Questions.pdf) · [Sources and checks](manuscripts/)

Three papers dated 31 December 2026 study the Anzis inequality for overlapping windows. The [joint rank paper](manuscripts/Anzis-Joint-Ranks/Anzis-Joint-Ranks.pdf) proves a strict bound for starts $0,1,4,5,8,9,\ldots$ under the prescriptions in Theorem 1. The [binary tables](manuscripts/Anzis-Joint-Ranks/Anzis-Binary-Joint-Ranks.csv) give the complete joint distributions for one through ten pairs. **The general Anzis inequality remains open in this collection.**

The [29 December 2026 manuscript](manuscripts/Cancellation-Order/Cancellation-Order.pdf) bounds how far one must expand two matrix products to detect a discrepancy. When the maximum determinant overlap is one, degree four suffices for products of any length.

The 28 December 2026 collection presents proofs for two staircase conjectures, a formula for counting restrictions of partial linear maps, and an exponential width lower bound that survives invertible affine changes of variables. Deterministic polynomial-time commutative rank for arbitrary pencils and unrestricted polynomial identity testing remain open in these papers.

| Manuscript | Result and scope | Materials |
| --- | --- | --- |
| [Anzis and Hankel blocks](manuscripts/Anzis-Staircases/Anzis-Staircases.pdf) | Exact probabilities for arithmetic progressions and their conjugates, including the two staircase conjectures of Blasiak, Dwivedi and Grinberg. | [Proof files](manuscripts/Anzis-Staircases/) |
| [Weighted dependent extensions](manuscripts/Anzis-Weighted-Extensions/Anzis-Weighted-Extensions.pdf) | Two bounds for dependent last rows prove the comparison for specified singleton tails, independent completions and common lattices. | [Proof and checks](manuscripts/Anzis-Weighted-Extensions/) |
| [Polynomial relations for overlapping windows](manuscripts/Anzis-Polynomial-Relations/Anzis-Polynomial-Relations.pdf) | Four sufficient conditions cover sparse starts, short progressions, small overlaps and bounded independent groups. | [Proof and checks](manuscripts/Anzis-Polynomial-Relations/) |
| [Joint ranks of repeated pairs](manuscripts/Anzis-Joint-Ranks/Anzis-Joint-Ranks.pdf) | A joint rank calculation proves a strict bound for repeated pairs with two free digits in the first row, and one free digit at even width. | [Proof and checks](manuscripts/Anzis-Joint-Ranks/) |
| [Counting restrictions, Ram 2.7](manuscripts/Ram-Restrictions/Ram-Restrictions.pdf) | A quotient of integer determinants counts restrictions to a specified similarity type over every finite field. | [Proof files](manuscripts/Ram-Restrictions/) |
| [The restriction order, Ram 2.8](manuscripts/Ram-Order/Ram-Order.pdf) | Comparability, least chains, shellings of intervals, and flag counts in the stated ranges. | [Proof files](manuscripts/Ram-Order/) |
| [Width under affine changes](manuscripts/Affine-ROABP/Affine-ROABP.pdf) | Every nonzero multiple of the explicit polynomial requires exponential width in every variable order for read-once oblivious algebraic branching programs. | [Proof files](manuscripts/Affine-ROABP/) |
| [Edmonds and commutative rank](manuscripts/Edmonds-Profile/Edmonds-Profile.pdf) | A deterministic algorithm with polynomial cost under bounds on the profile or on the Krylov gap for supplied directions. | [Proof files](manuscripts/Edmonds-Profile/) |
| [Cancellation order in matrix products](manuscripts/Cancellation-Order/Cancellation-Order.pdf) | The order of a nonzero discrepancy $VJ-JU$ is at most $(r+1)^2$ for maximum overlap $r$. All constant solutions can be found in polynomial time for bounded $r$. | [Proof and checks](manuscripts/Cancellation-Order/) |
| [Polynomial identity testing](manuscripts/Congruence-PIT/Congruence-PIT.pdf) | A two-ended search runs in polynomial time when path rank is polynomially bounded. An explicit family shows the limit of that approach. | [Proof files](manuscripts/Congruence-PIT/) |

The [project overview](manuscripts/AARD/AARD-Manuscript.pdf) connects the finite-field results. The [Edmonds companion paper](manuscripts/Edmonds-Profile/Edmonds-Comparison.pdf) compares response tests and calibration examples.

The [Lean supplement for overlapping windows](manuscripts/Anzis-Overlaps-Lean/) covers selected results from all three Anzis papers dated 31 December. It proves the weighted endpoint and shifted bounds, the comparison for independent groups of one or two rows, and the exact four-rank formula. Lean verifies every case of the repeated-pair theorem through width six over every finite field. The [exact five- and six-row formulas](manuscripts/Anzis-Overlaps-Lean/Small-Widths.md) include an arithmetic correction at width six. For the eight cases through width six, the [sharp margin](manuscripts/Anzis-Overlaps-Lean/Small-Widths.md#a-sharp-margin-over-the-three-factor-benchmark) above $B_3$ is $\frac{11}{9}q^{-4}(1-q^{-1})$, with equality only at $(q,n,p)=(3,6,4)$. The [all-width proof](manuscripts/Anzis-Overlaps-Lean/Joint-Ranks.md#remaining-work) remains partial.

These manuscripts are available for independent review. Page 2 of the [28 December guide](manuscripts/Review-Guide.pdf) describes the original six Lean projects. The cancellation paper includes written proofs and reproducible checks. To check the files from the repository root, run the following commands.

```sh
cd manuscripts
sha256sum -c SHA256SUMS
bash check-finite.sh
bash check-all.sh
```

The [reproduction instructions](manuscripts/#reproduce-the-evidence) cover the Lean 4.19.0 builds, finite checks, and PDF sources. [Citation metadata](manuscripts/CITATION.cff) is available for this collection.

Kareem Ibrahem made extensive use of OpenAI tools and Claude throughout AARD, including the work on the Anzis conjectures. He takes responsibility for the manuscripts.

## Earlier findings

Three pieces of work on random structured matrices over finite fields, by Kareem Ibrahem (AARD project).
Each folder gives the statements, the proofs, the scripts that test them and the Lean files that check parts
of them, and says what a third party needs to verify the work without relying on the author.

| Folder | Finding | Date | Contents |
| --- | --- | --- | --- |
| [`orbit-sketches/`](orbit-sketches/) | **Random Krylov matrices of a nonderogatory matrix: independent minors and rank preservation.** The Krylov matrix with rows s, sZ, …, sZ^(k−1), for a random row s, contains the triangular Toeplitz and the f-circulant matrices used as random multipliers before elimination without pivoting. Every nonderogatory Z can take their place, and no other can | Version 9, 8 December 2026 | Proof (59 pages) and summary, 8 Python scripts and 2 C programs, Lean 4 project (14 files), literature notes |
| [`toeplitz-seed-reuse/`](toeplitz-seed-reuse/) | **Reusing one Toeplitz seed: an exact rule for joint uniformity.** When one random Toeplitz seed hashes several fixed inputs, the outputs are jointly uniform exactly when the inputs satisfy no polynomial relation of degree below the output length | 2 December 2026 | Proof (14 pages) and summary, 3 Python scripts, Lean 4 project (6 files) |
| [`preservation-mechanisms/`](preservation-mechanisms/) | **Preservation, loss and recovery under parameterized transformations.** A follow-up investigation that starts from the statements of the first finding and asks whether one mechanism explains them. Its answer: one accounting rule and four mechanisms, with three boundaries | 11 to 19 December 2026 | Report with 120 numbered results, written proofs, a referee's review, Lean 4 project (208 theorems) |

The first two findings are independent of each other. The third rests on the statements of the first.

### Standing

- **For independent review.** None of this is peer reviewed. The pages of the first two findings were written
  for reviewers. For the third, Claude wrote the proofs and no mathematician has reviewed them independently.
- **"Not located" and "derived here" are not claims of novelty.** Each finding says which of its results are
  known, which extend published theorems, and which were not found in the sources read. The searches were not
  exhaustive, and earlier versions missed published work that later versions cite.
- **One hypothesis from outside.** Corollary 32 (a), (b) of the first finding, and the results of the third
  that depend on it, use Hypothesis S, an effective solution of the Skolem problem. It is not proved here. It
  is part of a Lean statement that Levent Alpöge published on 7 December 2026. Lean proofs of his 41 statements
  were posted and independently checked from 12 to 14 December 2026; they were not checked for this
  repository, and no written account of them was found on 15 December 2026.
  [`preservation-mechanisms/aard/known-values.md`](preservation-mechanisms/aard/known-values.md) names the
  source and gives the record in a note at its end. The pages of the first finding were written on 8 December
  and describe the hypothesis as it stood then.
- **Machine-checked parts.** Each folder says which statements have Lean proofs and which do not, and what the
  check trusts.

### Verifying

Each folder's README gives the commands. The scripts are plain Python 3 without packages; `files/SHA256SUMS.txt`
in the first two folders lists a fingerprint for every file, so a copy received elsewhere can be matched to
this one. In those two folders `files/` holds the materials as they were published for review, and `lean/` is
the unpacked copy of the Lean project archive in `files/`.

### Declaration on the use of AI tools

The results were found with AARD (Arithmetic Abstraction and Relational Discovery), a prompting protocol in
which a language model proposes candidate constructions, a fixed series of checks filters them, and the
survivors are analysed recursively. The work was produced using Claude to execute and run the generator
architecture built by Kareem Ibrahem: the language model Claude Mythos 5.2 (Anthropic) ran the protocol,
drafted and revised the proofs and the text, wrote and ran the Lean formalizations and the test files, and
searched and read the literature. The author is responsible for the content.
