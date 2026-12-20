# Checks for the paper on concatenated Hankel blocks and Jacobi-Trudi determinants over finite fields

Programs and logs behind Sections 5 and 6 of the paper *Concatenated Hankel blocks over finite fields and a conjecture of
Blasiak, Dwivedi and Grinberg on Jacobi-Trudi determinants*. Every count is exact. The checks do not enter the proofs, with one exception: over F_2 the proof of Proposition 7 uses
22 probabilities over polynomials of degree at most 7, and section 6 of the log of `durfee2_checks.py` recomputes them.

The subfolder [`column_step/`](column_step/), added on 19 December 2026, holds the check behind Theorems 8 and 9 of the paper:
the exact values for three parts with λ_3 ≥ 3, and the bound of Conjecture A for four parts with λ_4 ≥ 4, at every field size.
There the last step of the proof of Theorem 9 is a computation with integers, and its README says which.

[`working-notes.md`](working-notes.md), added on 20 December 2026, is the record of the work around the paper that is not in
it: a stepwise form of Conjecture A and the points at which a general proof stops, statements that were tested and are false,
blocks of rows and the dual of a projection, and, from 20 December 2026, matrix spaces over a finite field in which every
translate holds a nonsingular matrix (the subspaces of the 2 × 2 and 3 × 3 matrices over F_2 up to equivalence, tests for the
property, the levels of the reduced determinant polynomial, and how the tests compose under a decomposition into blocks).
The notes are work in progress and have not been reviewed. Their programs and logs are not in the repository yet.

## How to run

    python3 run_checks.py            # about half a minute
    python3 run_checks.py --long     # about a quarter of an hour on four processors
    python3 durfee2_checks.py        # about a minute; Proposition 7 only

Needs gcc and Python 3.8 or later, and no other package. Each script compiles the C programs into a scratch folder (the folder
named by the environment variable JT_BIN, or a temporary one) and prints a log. Each log ends with the number of checks and the
number that failed. The exit status is 0 only if none failed.

## Files

| File | Purpose |
| --- | --- |
| `run_checks.py` | Runs every check below and prints the log. |
| `bh.c` | Theorem 1: exact number of nonsingular matrices made of Hankel blocks, with prescribed prefixes. |
| `jt_count.c` | Corank distribution of one Jacobi-Trudi matrix, by enumeration of all variables. |
| `jt_patterns.c` | First method for all patterns with k parts: enumeration of the variables of each representative. |
| `jt_moebius.c` | Second method for all patterns: Moebius inversion over the subspaces of the kernel. It computes no determinant. |
| `jt_dual.c` | Rank distribution of the dual space of Proposition 6. |
| `durfee2_checks.py` | Runs the checks for Proposition 7 (Durfee square of side at most 2) and prints their log. |
| `jt_hooks.c` | For lambda = (a+d, a \| b+d, b) in Frobenius notation: how often the three hook Schur functions (a+d\|b), (a\|b+d), (a\|b) vanish together. |
| `ff.h`, `ff_test.c` | Tables of the fields F_q for q = 2, 3, 4, 5, 7, 8, 9, 11, 13, and a test of the field axioms for them. |
| `results_default.txt`, `results_long.txt` | Logs of the two runs of `run_checks.py` of 17 December 2026 (UTC: 18 December). |
| `results_durfee2.txt` | Log of the run of `durfee2_checks.py` of the same day. |
| `ff_test.txt` | Output of `ff_test`. |

A pattern is written as its k entries, each between 1 and k, for example `41221` for the partition (6,3,3,2,1). The programs
`jt_patterns` and `jt_moebius` print one line `PAT pattern L D singular` for each pattern when they get a third argument:
L is the number of variables of the representative, D the side of its Durfee square, and `singular` the number of the q^L
assignments with determinant 0.

## Sections of the log of run_checks.py

1. **Theorem 1.** Exact counts for matrices made of Hankel blocks, against the product over j = 1..b of (1 - q^-j).
2. **The Lemma of Section 3** (Lemma 2.10 of Arora, Ram and Venkateswarlu): simple extensions of simple maps, by brute force.
3. **Theorem 2 and Corollary 3.** Shifted staircases and their conjugates, by enumeration of all variables.
4. **A sharper form fails.** The partition (6,3,3,2,1), and the exact values for the three partitions with five parts that are
   above the bound with the Durfee side at some field size.
5. **Conjecture A, pattern by pattern.** Both methods, their agreement, and the known answers that the counts reproduce.
6. **Proposition 5.** Partitions with equal patterns and different sizes have equal corank distributions.
7. **Proposition 6.** The dual-rank identity, and how often its criterion holds.

## Sections of the log of durfee2_checks.py

Here lambda = (a+d, a | b+d, b), and rho = q^3 Pr[the three hooks vanish together], so that P(lambda) = 1/q + 1/q^2 - rho/q^3.

1. **Reduction to hooks.** Direct corank counts of the Jacobi-Trudi matrix against the hook count; the uniform law when the
   two differences are unequal.
2. **No overlap** (|a - b| >= d): the exact value of rho.
3. **Overlap** (|a - b| < d): the lower bounds of the proof, the bound of Conjecture A, and the exact values used in the proof.
4. **The partition (7,3,2,1,1,1,1).** It is above the bound with the Durfee side when q is congruent to 2 or 3 modulo 5.
5. **The identities of the proof** on random power series over F_2, F_3, F_5, F_7, with a fixed pseudo-random sequence.
6. **Over F_2:** the probabilities over polynomials that the proof uses, the tail bound, and the lemma with every index it allows.
7. **Fields of even order:** the bound 2/q - 1/q^2 for the three coefficients of the proof, over F_2, F_4 and F_8.

## Runs of 17 December 2026

Machine: four processors, gcc 11.4.0, Python 3.10.12, OpenMP on.

| Script and mode | Checks | Failed | Time |
| --- | --- | --- | --- |
| `run_checks.py`, default | 65,655 | 0 | 34 s |
| `run_checks.py --long` | 128,031 | 0 | 838 s |
| `durfee2_checks.py` | 11,910 | 0 | 57 s |

No pattern is above the bound of Conjecture A in these cases:

| Parts k | Patterns | Field sizes q | Counted by |
| --- | --- | --- | --- |
| 2 | 4 | 2, 3, 4, 5, 7, 8, 9, 11, 13 | both methods |
| 3 | 27 | 2, 3, 4, 5, 7, 8, 9, 11, 13 | both methods |
| 4 | 256 | 2, 3, 4, 5, 7, 8, 9, 11, 13 | both methods for q <= 4, the second method for q >= 5 |
| 5 | 3,125 | 2, 3, 4, 5, 7, 8, 9 | both methods for q = 2, the second method for q >= 3 |
| 6 | 46,656 | 2, 3 | the second method |

## Limits

- This is a verification in the listed cases. It is not a proof of Conjecture A. The paper proves the conjecture for the
  partitions of Proposition 7 and of Theorems 8 and 9; for the last two see [`column_step/`](column_step/).
- Where only the second method was run, the counts rest on that method and on the known answers that it reproduces in the
  same run: the shifted staircases and the patterns with distinct hook lengths in the Durfee square.
- `jt_patterns.c` and `bh.c` carry their own copy of the field tables of `ff.h`.
- The formulas with the residue of q modulo 5 in section 4 of the log of `run_checks.py` are fitted to nine values. They are
  not proved. The formula for (7,3,2,1,1,1,1) in the log of `durfee2_checks.py` is proved in the paper.
- `durfee2_checks.py` enumerates at most 19 variables over F_2 and fewer over the larger fields. Proposition 7 is proved in
  the paper for every size.
