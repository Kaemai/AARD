# AARD
Arithmetic Abstraction and Relational Discovery

## Findings

Three pieces of work on random structured matrices over finite fields, by Kareem Ibrahem (AARD project).
Each folder gives the statements, the proofs, the scripts that test them and the Lean files that check parts
of them, and says what a third party needs to verify the work without relying on the author.

| Folder | Finding | Date | Contents |
| --- | --- | --- | --- |
| [`orbit-sketches/`](orbit-sketches/) | **Random Krylov matrices of a nonderogatory matrix: independent minors and rank preservation.** The Krylov matrix with rows s, sZ, …, sZ^(k−1), for a random row s, contains the triangular Toeplitz and the f-circulant matrices used as random multipliers before elimination without pivoting. Every nonderogatory Z can take their place, and no other can | Version 9, 8 December 2026 | Proof (59 pages) and summary, 8 Python scripts and 2 C programs, Lean 4 project (14 files), literature notes |
| [`toeplitz-seed-reuse/`](toeplitz-seed-reuse/) | **Reusing one Toeplitz seed: an exact rule for joint uniformity.** When one random Toeplitz seed hashes several fixed inputs, the outputs are jointly uniform exactly when the inputs satisfy no polynomial relation of degree below the output length | 2 December 2026 | Proof (14 pages) and summary, 3 Python scripts, Lean 4 project (6 files) |
| [`preservation-mechanisms/`](preservation-mechanisms/) | **Preservation, loss and recovery under parameterized transformations.** A follow-up investigation that starts from the statements of the first finding and asks whether one mechanism explains them. Its answer: one accounting rule and four mechanisms, with three boundaries | 11 to 17 December 2026 | Report with 117 numbered results, written proofs, a referee's review, Lean 4 project (208 theorems) |

The first two findings are independent of each other. The third rests on the statements of the first.

## Standing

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

## Verifying

Each folder's README gives the commands. The scripts are plain Python 3 without packages; `files/SHA256SUMS.txt`
in the first two folders lists a fingerprint for every file, so a copy received elsewhere can be matched to
this one. In those two folders `files/` holds the materials as they were published for review, and `lean/` is
the unpacked copy of the Lean project archive in `files/`.

## Declaration on the use of AI tools

The results were found with AARD (Arithmetic Abstraction and Relational Discovery), a prompting protocol in
which a language model proposes candidate constructions, a fixed series of checks filters them, and the
survivors are analysed recursively. The work was produced using Claude to execute and run the generator
architecture built by Kareem Ibrahem: the language model Claude Mythos 5.2 (Anthropic) ran the protocol,
drafted and revised the proofs and the text, wrote and ran the Lean formalizations and the test files, and
searched and read the literature. The author is responsible for the content.
