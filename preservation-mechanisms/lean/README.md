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

**What was run on this copy.** `lake build` completed successfully (4,222 build jobs) with this `lakefile.toml`
and this `lake-manifest.json`, against a local build of the same Mathlib commit, on 16 December 2026 with all
20 files. `lake exe cache get` was not run in that check, and the build has not been repeated from a fresh
clone on another machine.

## What is checked

All 208 theorems compile with no `sorry`. The 167 audited in `Aard/Axioms.lean` depend on no axiom beyond
`propext`, `Classical.choice` and `Quot.sound`. Seventy-six of the theorems, in the five files `Paths`,
`Words`, `Periods`, `Signs` and `Instances`, were added on 16 December 2026, and all of them are audited.

**Coverage.** Six results of the report are stated here in full: the kill law R1, the kernel law R2 (the
closed form of the Möbius function of the subspace lattice is not formalized), uniform loss R17 as a count,
the merged-invariant counterexample R25, the equivalence of the two-sided rank event with the two one-sided
events in R21, and the main statement of R92 for a path given as a linear system: the branch law, the law of
the terminal quantity and the criterion, in the forms ker A ≤ ker B and rank (A; B) = rank A. For fifty-five
further results the theorems here are the steps of the proof that carry the argument, as
[`THEOREMS.md`](THEOREMS.md) names them. For R89, for R94 and for R28 with R99 the main statement is itself a
theorem here, in the form that the proof uses: the box test for u·A₁^(e₁)⋯A_t^(e_t)·v, the criterion and the
length bounds for u·A_w·v, and the rule of signs for a sum of exponential terms at integer arguments. Fifty-three
results have no theorem here: R4 to R8, R11, R13, R14, R19, R20, R23, R31, R33, R35, R40, R44, R45, R53, R55,
R57 to R60, R63, R64, R66, R67, R69, R71 to R75, R81, R82, R85, R86, R90, R93, R95 and the thirteen results
of 16 and 17 December 2026, R102 to R114. For R84 the theorem
of `Aard/SkolemBridge.lean` is conditional: it derives Hypothesis S from three parts of item C32 of list C,
which it takes as a hypothesis.

**What the statements about windows are.** The theorems for R28, R89, R91, R94, R98 and R99 speak of a
function u·A·v or of a sum of exponential terms. The identity that writes a window determinant in that form,
through compound matrices and the Cauchy–Binet formula, is not formalized, and neither is the expansion of a
window sequence as a sum of exponential terms. The rule of signs is proved for integer arguments, by
differences in place of derivatives, over every linearly ordered field; nothing is stated for real arguments,
because Mathlib's analysis library was not compiled in the workspace.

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
| `Aard/Paths.lean` | Paths of affine recursions, R92: the branch law, the terminal quantity and the criterion; seeds from one parameter, R62 and R68; uniform loss, R17; the lift of a shared parameter as an index and the interface of past and future, R76, R78, R80, R83 and R100; the submodular inequality over groups, R65; the overlap of two subspaces of inputs in a linear family, R77 | 15 |
| `Aard/Words.lean` | Words in several multipliers, R94: the criterion, the reachable spaces and the length bounds d − 1 and N − 1; the box test, R89, with the example on a lattice direction; pencils of subspaces, R91; a residue certificate, R88; the window with pure powers, R98 | 24 |
| `Aard/Periods.lean` | Steps of R96 (two witnesses, the reduction to a prime power, two identities for affine maps, the order of a lifted element), of R97 (a form x^(q)·A·x with A alternating vanishes on F_q^n) and of R101 (the defect under a combination of three maps) | 10 |
| `Aard/Signs.lean` | The rule of signs at integer arguments, R28 and R99: a sum of exponential terms with positive bases vanishes at no more integers than its coefficients have sign changes, and at fewer than its number of terms; bases that coincide and bases of both signs; the sign at a dominant term, R87 | 22 |
| `Aard/Instances.lean` | The blow-up of the alternating 3 × 3 space, R61; the two counts behind the return probabilities, R79 | 5 |
| `Aard/Axioms.lean` | Prints the axioms each audited theorem depends on | |
| `Aard.lean` | Root of the library: imports the 20 files | |
| `THEOREMS.md` | Index of all 208 theorems: file and line, the result of the report each one supports, and the Mathlib theorems its compiled proof calls | |
| `scripts/Deps.lean` | Produces that list of library theorems from the proof terms | |
