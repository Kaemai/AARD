# Checks for the paper on concatenated Hankel blocks and Jacobi-Trudi determinants over finite fields

Programs and logs behind Sections 5 and 6 of the paper *Concatenated Hankel blocks over finite fields and a conjecture of
Blasiak, Dwivedi and Grinberg on Jacobi-Trudi determinants*. Every count is exact. The checks do not enter the proofs.

## How to run

    python3 run_checks.py            # about half a minute
    python3 run_checks.py --long     # about a quarter of an hour on four processors

Needs gcc and Python 3.8 or later, and no other package. The script compiles the C programs into a scratch folder (the folder
named by the environment variable JT_BIN, or a temporary one) and prints a log. The log ends with the number of checks and the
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
| `ff.h`, `ff_test.c` | Tables of the fields F_q for q = 2, 3, 4, 5, 7, 8, 9, 11, 13, and a test of the field axioms for them. |
| `results_default.txt`, `results_long.txt` | Logs of the two runs of 17 December 2026 (UTC: 18 December). |
| `ff_test.txt` | Output of `ff_test`. |

A pattern is written as its k entries, each between 1 and k, for example `41221` for the partition (6,3,3,2,1). The programs
`jt_patterns` and `jt_moebius` print one line `PAT pattern L D singular` for each pattern when they get a third argument:
L is the number of variables of the representative, D the side of its Durfee square, and `singular` the number of the q^L
assignments with determinant 0.

## Sections of the log

1. **Theorem 1.** Exact counts for matrices made of Hankel blocks, against the product over j = 1..b of (1 - q^-j).
2. **The Lemma of Section 3** (Lemma 2.10 of Arora, Ram and Venkateswarlu): simple extensions of simple maps, by brute force.
3. **Theorem 2 and Corollary 3.** Shifted staircases and their conjugates, by enumeration of all variables.
4. **A sharper form fails.** The partition (6,3,3,2,1), and the exact values for the three partitions with five parts that are
   above the bound with the Durfee side at some field size.
5. **Conjecture A, pattern by pattern.** Both methods, their agreement, and the known answers that the counts reproduce.
6. **Proposition 5.** Partitions with equal patterns and different sizes have equal corank distributions.
7. **Proposition 6.** The dual-rank identity, and how often its criterion holds.

## Runs of 17 December 2026

Machine: four processors, gcc 11.4.0, Python 3.10.12, OpenMP on.

| Mode | Checks | Failed | Time |
| --- | --- | --- | --- |
| default | 65,655 | 0 | 34 s |
| long | 128,031 | 0 | 838 s |

No pattern is above the bound of Conjecture A in these cases:

| Parts k | Patterns | Field sizes q | Counted by |
| --- | --- | --- | --- |
| 2 | 4 | 2, 3, 4, 5, 7, 8, 9, 11, 13 | both methods |
| 3 | 27 | 2, 3, 4, 5, 7, 8, 9, 11, 13 | both methods |
| 4 | 256 | 2, 3, 4, 5, 7, 8, 9, 11, 13 | both methods for q <= 4, the second method for q >= 5 |
| 5 | 3,125 | 2, 3, 4, 5, 7, 8, 9 | both methods for q = 2, the second method for q >= 3 |
| 6 | 46,656 | 2, 3 | the second method |

## Limits

- This is a verification in the listed cases. It is not a proof of Conjecture A.
- Where only the second method was run, the counts rest on that method and on the known answers that it reproduces in the
  same run: the shifted staircases and the patterns with distinct hook lengths in the Durfee square.
- `jt_patterns.c` and `bh.c` carry their own copy of the field tables of `ff.h`.
- The formulas with the residue of q modulo 5 in section 4 of the log are fitted to nine values. They are not proved.
