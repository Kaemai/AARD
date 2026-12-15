# The earlier AARD statements

[`known-values.md`](known-values.md) is the list that the investigation started from. It was compiled on
8 December 2026 from version 9 of the paper *Random Krylov matrices of a nonderogatory matrix: independent
minors and rank preservation*, under the title "AARD known values". It gives statements only, without proofs
or discussion.

The file holds three lists, and they do not have the same standing.

| List | Holds | Standing | Use in this repository |
| --- | --- | --- | --- |
| A | A1 to A37: the thirty-six results of the paper, with the wording of the paper, and one lemma that the paper does not number (A37) | Proved in the paper; the file marks the parts that are also machine-checked in Lean there | Not assumed. [`docs/theorem-index.md`](../docs/theorem-index.md) reads each one as a case of a theorem of the report. 35 of the 37 follow at least in part, A28 is not derived, and for A37 two variants are proved |
| B | B1 to B32: published statements that the paper uses or compares with, each marked with how its source was read | Cited from the literature | For reference. The report's own Sources section lists what the report used |
| C | C0: Hypothesis S, an effective solution of the Skolem problem; C1 to C41: the 41 Lean statements of the archive `statements_only.tar.gz`, published by Levent Alpöge on 7 December 2026 | Assumed on 8 December, without proofs. Lean proofs were posted and independently checked from 12 to 14 December 2026; they were not checked here | C0 is used once: R35 of the report derives A32(a) and (b) from it, and both are marked conditional. C1 to C41 are not used |

The file states the rule that goes with the lists: anything derived from it should say which list it used, and
a result that uses anything from list C is conditional and should be marked so.

## What this copy leaves out

- The paper itself. This folder holds its statements, not its proofs; the paper, its tests and its Lean
  files are in [`../../orbit-sketches/`](../../orbit-sketches/).

The file is reproduced whole, list C included. A note at its end, dated 15 December 2026, names the source
of list C, records the formal proofs posted since, and lists other formal work of the same source. The note
is not part of the file of 8 December.

The formulas of the file are LaTeX between dollar signs.

These statements were produced using Claude to execute and run the generator architecture built by
Kareem Ibrahem.
