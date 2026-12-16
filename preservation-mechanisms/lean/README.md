# Lean 4 project

Machine-checked core of the report *Preservation, loss and recovery under parameterized transformations*
([`docs/report.md`](../docs/report.md)). Produced using Claude to execute and run the generator architecture
built by Kareem Ibrahem.

- **Toolchain.** Lean 4.36.0, fixed in `lean-toolchain`.
- **Library.** Mathlib at tag v4.36.0 (commit `fc4f59e`), required in `lakefile.toml` as a git dependency and
  pinned, with the packages it depends on, in `lake-manifest.json`.

## Build

```
lake exe cache get
lake build
lake env lean Aard/Axioms.lean
lake env lean scripts/Deps.lean
```

`lake exe cache get` fetches Mathlib's prebuilt files, which is the usual first step for a project that depends
on Mathlib. `lake build` builds the library `Aard`. The third command prints the axioms that the audited
theorems depend on, and the fourth lists the Mathlib theorems that the compiled proofs call.

**What was run on this copy.** `lake build` completed successfully (4,200 build jobs) with this `lakefile.toml`
and this `lake-manifest.json`, against a local build of the same Mathlib commit. `lake exe cache get` was not
run in that check, and the build has not been repeated from a fresh clone on another machine.

## What is checked

All 132 theorems compile with no `sorry`. The 91 audited in `Aard/Axioms.lean` depend on no axiom beyond
`propext`, `Classical.choice` and `Quot.sound`.

**Coverage.** Four results of the report are stated here in full: the kill law R1, the kernel law R2 (the
closed form of the Möbius function of the subspace lattice is not formalized), the merged-invariant
counterexample R25, and the equivalence of the two-sided rank event with the two one-sided events in R21. For
thirty-four further results the theorems here are the steps of the proof that carry the argument, as
[`THEOREMS.md`](THEOREMS.md) names them. Sixty-three results have no theorem here: R4 to R8, R11, R13,
R14, R17, R19, R20, R23, R28, R31, R33, R35, R40, R44, R45, R53, R55, R57 to R69, R71 to R75, R77 to R83, R85 to R91 and R92 to R101. For R84 the theorem of `Aard/SkolemBridge.lean` is conditional:
it derives Hypothesis S from three parts of item C32 of list C, which it takes as a hypothesis.

**Sources.** Every statement is proved from Mathlib alone. No file of the archive of formal statements that
the AARD known values mention is imported. One file, `Aard/SkolemBridge.lean`, copies the definitions of three
parts of the statement `SkolemProblem.lean` of that archive and takes those parts as the hypothesis of its
theorem. Nothing of the archive is proved or checked here, and no other file uses it.

## Files

| File | Contents | Theorems |
| --- | --- | --- |
| `Aard/Counting.lean` | Finite counting layer | 12 |
| `Aard/Linear.lean` | Duality and two-sided rank | 8 |
| `Aard/Spectrum.lean` | Tensor reading: no merged invariant, stacking, Hall bound | 4 |
| `Aard/Pairs.lean` | Skeleton of the sign theorem for two-row sketches, R29 | 4 |
| `Aard/Inheritance.lean` | Extension rule of the star law, pencil rule, energy of a shadow, sign steps, R30 and R32 | 8 |
| `Aard/Inversion.lean` | q-binomial theorem and the coefficient of the inverse complement matrix, R34; its homogeneous form and the coefficient of the full inverse with its vanishing below the rank, R37 | 6 |
| `Aard/Cost.lean` | Diminishing gains of a stack and the price bound, R36 | 2 |
| `Aard/Shift.lean` | Transform of the full-rank indicator: sum to product and non-vanishing; every rank level is q^C(k,2) times a unit modulo q, R38 | 11 |
| `Aard/Orbit.lean` | Two counting identities behind the orbit system, R39 | 2 |
| `Aard/Combine.lean` | A nonzero form of degree at most q has a nonzero value on F_q^n, and the arithmetic of Serre's bound, R41; the transfer step and two counts, R42; the orbit transform through the reflection identity, R43 | 10 |
| `Aard/Windows.lean` | Failing shifts, R46 to R50: the Cayley–Hamilton recurrence of a window sequence and the identity tests; products through the Kronecker product; the multiset count; classes modulo L are nondegenerate; the progression bound; a dominant term; a sketch outside the Krylov family that preserves no window | 24 |
| `Aard/Reduced.lean` | Reduced forms and class sums, R51 and R52: a nonzero polynomial with all exponents below q has a nonzero value on F_q^n; so has a form with one such monomial; a sum of exponential terms with distinct bases that vanishes at enough shifts is zero | 3 |
| `Aard/Generic.lean` | The Schwartz–Zippel lemma of the library as a count of failing seeds, the count for one parameter, the bound of the nonzero roots by the width of the support (R54), and the averaging step of the conservation laws, R15 and R16 | 5 |
| `Aard/Family.lean` | The setting of the report stated in full: linear families, relative kernels, kill sets and the evaluation rank; the kill law R1; the kernel law R2 for every kernel and for relative kernels, with the Möbius function of Mathlib's incidence algebra; the Krylov family as an instance | 28 |
| `Aard/SkolemBridge.lean` | Hypothesis S (item C0) from three parts of item C32 of list C, R84: the definitions of those parts are copied from the published statement file and enter as a hypothesis, so the theorem is conditional on list C; the period function of C32 is primitive recursive. Nothing of the proof of C32 is used or checked | 5 |
| `Aard/Axioms.lean` | Prints the axioms each audited theorem depends on | |
| `Aard.lean` | Root of the library: imports the 15 files | |
| `THEOREMS.md` | Index of all 132 theorems: file and line, the result of the report each one supports, and the Mathlib theorems its compiled proof calls | |
| `scripts/Deps.lean` | Produces that list of library theorems from the proof terms | |
