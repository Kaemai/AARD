# Arithmetic Abstraction and Relational Discovery

**Kareem Ibrahem** · Research manuscripts for independent review · 28 and 29 December 2026

[Main findings and open problems](Review-Guide.pdf) · [Precise remaining cases](Open-Questions.pdf) · [AARD overview](AARD/AARD-Manuscript.pdf) · [Edmonds applications](Edmonds-Profile/Edmonds-Comparison.pdf)

The Anzis manuscript proves two staircase conjectures over every finite field. Other papers give a determinant formula for counting restrictions of partial linear maps and an exponential width lower bound for affine changes of variables. **The general Anzis inequality, deterministic polynomial-time commutative rank for arbitrary pencils and unrestricted polynomial identity testing remain open in this collection.**

## Results and limits

“Closed” describes the proof in the cited manuscript. The six Lean projects cover selected results from 28 December. The cancellation theorem has a written proof and finite checks. These drafts make no claim of independent peer review.

| Manuscript | Main result | Scope |
| --- | --- | --- |
| [Anzis and Hankel blocks](Anzis-Staircases/Anzis-Staircases.pdf) | Exact invertibility probabilities for arithmetic-progression partitions and their conjugates. | **Closed** for Blasiak, Dwivedi and Grinberg 3.3 and 5.3. **Open in general** for Anzis et al. 5.10. |
| [Ram 2.7](Ram-Restrictions/Ram-Restrictions.pdf) | A quotient of integer determinants counts restrictions to a prescribed similarity type over every finite field. | **Closed** for the counting question, including proper domains. |
| [Affine ROABPs](Affine-ROABP/Affine-ROABP.pdf) | Every nonzero multiple of an explicit degree-$3n$ polynomial requires width at least $2^n$ after every invertible affine change and for every variable order. | **Proved** over every field for read-once oblivious algebraic branching programs. |
| [Ram 2.8](Ram-Order/Ram-Order.pdf) | Comparability, least chains, shellability of intervals and flag counts. | **Proved** in the stated ranges. The broader problem of studying the order is open-ended. |
| [Edmonds and commutative rank](Edmonds-Profile/Edmonds-Profile.pdf) | Formal rank, a largest nonzero minor and a witness. Polynomial time under a polynomial profile bound or a fixed bound on the Krylov gap for supplied directions at each call. | **Partial.** The general deterministic polynomial bound is open. |
| [Cancellation order in matrix products](Cancellation-Order/Cancellation-Order.pdf) | For length $d$ and maximum determinant overlap $r$, order $\min\{d,(r+1)^2\}$ detects every nonzero $VJ-JU$ with constant rectangular $J$. | **Proved** over every field. The algorithm has polynomial cost in field operations for bounded overlap. Arbitrary recombination remains open. |
| [Polynomial identity testing](Congruence-PIT/Congruence-PIT.pdf) | A deterministic two-ended search runs in polynomial time at polynomial path rank. Some zero products require exponential path rank. | **Partial.** The example limits this search rule. Unrestricted testing remains open. |

The [AARD manuscript](AARD/AARD-Manuscript.pdf) also gives a sharp threshold for cyclic operators. For every prescribed list of at most $q-2$ subspaces, a common cyclic seed exists over $\mathbb F_q$. For lists of length $q-1$, that guarantee holds exactly when the operator has at most one distinct eigenvalue in the field. The seed may depend on the list. The overview separates its own proofs, finite computations and results recorded from earlier reports.

## What the Edmonds comparison measures

The [application paper](Edmonds-Profile/Edmonds-Comparison.pdf) and Section 12 of the [rank manuscript](Edmonds-Profile/Edmonds-Profile.pdf) use the [same source](Edmonds-Profile/applications.tex). They compare the rank-one case and Kazuki Matoya’s rank-two and bounded-rank results with the response-space criteria. The threshold-one argument is self-contained. The higher fixed thresholds use external bounded-rank results as specified in the paper.

In one 64-state example with a single drive, changing the order of gains lowers the smallest field supporting full calibration **from nine elements to four** while preserving the determinant and terminal transfer.

| Gain order over $\mathbb F_4$ | Maximum attainable dimension | Rank with the same 64 settings |
| --- | ---: | ---: |
| Grouped | 32 | 27 |
| Cyclic | 38 | 31 |
| Selected interleaving | 64 | 64 |

The last column holds the test settings fixed across all three orders. See the [calculation](Edmonds-Profile/experiments/interleave_results.txt). Compare the [grouped design](Edmonds-Profile/experiments/design_F9_grouped.csv) and the [interleaved design](Edmonds-Profile/experiments/design_F4_interleaved.csv). The [experiment notes](Edmonds-Profile/README.md) explain the field encodings. This comparison measures calibration requirements. It establishes no runtime advantage over another algorithm.

## Reproduce the evidence

Run these commands from the `manuscripts/` directory. Verify the manifest before editing or rebuilding the files.

```bash
sha256sum -c SHA256SUMS
python3 -B Edmonds-Profile/experiments/audit.py
```

The second command uses only Python 3.10 or later. In a **separate** 64-state example over the five-element field it verifies 97,920 scalar coefficient equations and detects a one-entry change to the certificate.

| Command | Prerequisites | Expected result |
| --- | --- | --- |
| `bash check-all.sh` | Bash, Python 3, Lean and Mathlib 4.19.0 | Six isolated projects rebuild 21 Lean source files with warnings treated as errors. [Lean transcript](verification/lean.txt) |
| `bash Cancellation-Order/check.sh` | Bash, diff, Python 3.10+ with assertions enabled | [420 full-expansion comparisons and additional examples](Cancellation-Order/) match the recorded output. |
| `bash check-finite.sh` | Bash, diff, Python 3.10+ with assertions enabled, g++ with C++17 support | The Anzis, Ram, AARD, Edmonds and cancellation checks match their transcripts. [Finite checks](verification/finite.txt) |
| `bash build-papers.sh` | Bash and TeX Live with pdfLaTeX, Latin Modern, TikZ, LaTeX Extra and the mathematics packages | Eleven PDFs are written under `build/`, leaving the distributed copies intact. |

For a first Lean run, install Elan and Git and allow Lake to retrieve the pinned dependencies and Mathlib cache. To use an existing compiled Mathlib 4.19.0 checkout, set `MATHLIB_DIR` to its absolute path. The included run used this second route. The projects share Mathlib but build their local modules in separate temporary directories.

For each Lean project, read its `Statement.lean` and `Verification.lean` alongside the paper. The [verification guide](Review-Guide.pdf) on page 2 identifies the statements checked by Lean and the arguments that remain on paper. The two Ram projects share the same finite check. Finite experiments illustrate or test specific statements and cannot settle the open cases.

## Authorship and citation

Kareem Ibrahem made extensive use of both OpenAI tools and Claude, Anthropic’s AI model, throughout AARD and in developing the Anzis proof. He takes responsibility for the claims and their presentation.

For a particular result, cite the author, manuscript title, manuscript date and theorem or section number. [CITATION.cff](CITATION.cff) describes the collection. No reuse license is specified in this edition.
