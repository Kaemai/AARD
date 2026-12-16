/-
AARD mechanisms, addendum: Hypothesis S of the AARD known values (item C0) from three parts of the
statement `SkolemProblem.Statement` (item C32 of list C); supports R84.
Produced using Claude to execute and run the generator architecture built by Kareem Ibrahem.

The definitions from `tower` to `skolemExplicit` are copied, without change,
from the file `SkolemProblem.lean` of the archive `statements_only.tar.gz`
(Levent Alpöge, 7 December 2026), in the copy that the verification page of
14 December 2026 checked.  Only the definitions that the three parts use are
copied.  Nothing of the proof of that statement is used or checked here: the
three parts enter as the hypothesis `UsedParts`, so the theorem below is
conditional on list C.

What is proved here, with the three standard axioms only:

* `primrec_skolemPeriod`: the period function of C32 is primitive recursive;
* `hypothesisS_of_parts`: the three parts give Hypothesis S, with
  θ = `skolemExplicit` and ψ = `skolemPeriod`.
-/
import Mathlib.Computability.Partrec
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Data.Nat.Factorial.Basic

namespace Aard.SkolemBridge

/-! ### Definitions copied from `SkolemProblem.lean` -/

def tower : ℕ → ℕ → ℕ
  | 0, x => x
  | h + 1, x => 2 ^ tower h x

def recStep (N : ℕ) (c : Fin N → ℤ) (s : Fin N → ℤ) : Fin N → ℤ :=
  fun j => if h : j.val + 1 < N then s ⟨j.val + 1, h⟩ else ∑ i : Fin N, c i * s (Fin.rev i)

def recSeq (N : ℕ) (c u0 : Fin N → ℤ) (k : ℕ) : ℤ :=
  if h : 0 < N then (recStep N c)^[k] u0 ⟨0, h⟩ else 0

def SkolemBound (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (N M : ℕ) (c u0 : Fin N → ℤ), (∀ i, |c i| ≤ M) → (∀ i, |u0 i| ≤ M) →
    (∃ k, recSeq N c u0 k = 0) → ∃ k ≤ B N M, recSeq N c u0 k = 0

def torsionBound (d : ℕ) : ℕ := (2 * d) ^ (d + 1)

def ZerosPeriodicFrom (f : ℕ → ℤ) (L B : ℕ) : Prop :=
  ∀ k k', B < k → B < k' → k % L = k' % L → (f k = 0 ↔ f k' = 0)

def skolemPeriod (N : ℕ) : ℕ := (torsionBound N.factorial).factorial

def SkolemZerosPeriodic (P : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (N M : ℕ) (c u0 : Fin N → ℤ), (∀ i, |c i| ≤ M) → (∀ i, |u0 i| ≤ M) →
    0 < P N ∧ ZerosPeriodicFrom (recSeq N c u0) (P N) (B N M)

def skolemExplicit (N M : ℕ) : ℕ :=
  let F := N.factorial
  let P := ((2 * F) ^ (F + 1)).factorial
  let R := N ^ 2 * (M + 1) ^ P * (2 * P) ^ N * (F * (N ^ N * (M + 1) ^ N) ^ N)
  let T := (N + 1) * ((F + 1) * 2 ^ 2 ^ tower 4 (N + N + F + 440)) *
      (1 + P * (M + 1) + N * R + (N + 1) * ((F + 1) * (2 * F ^ 3)) * (M + 2)) + R + 1
  (N + 1) * (P * (T + 1)) + N + P

/-! ### The parts of C32 that are used, and Hypothesis S -/

/-- The third, fourth and sixth parts of `SkolemProblem.Statement`:
`skolemBound_explicit`, `computable_skolemExplicit` and
`skolemZerosPeriodic_explicit`. -/
def UsedParts : Prop :=
  SkolemBound skolemExplicit ∧ Computable₂ skolemExplicit ∧
    SkolemZerosPeriodic skolemPeriod skolemExplicit

/-- Hypothesis S (C0): computable functions θ(N, M) and ψ(N) ≥ 1 such that an
integer recurrence of order N with coefficients and first N terms bounded by M
(1) has a zero at an index at most θ(N, M) if it has a zero at all, and
(2) beyond θ(N, M) has its zeros in whole classes modulo ψ(N). -/
def HypothesisS : Prop :=
  ∃ (θ : ℕ → ℕ → ℕ) (ψ : ℕ → ℕ), Computable₂ θ ∧ Computable ψ ∧ (∀ N, 1 ≤ ψ N) ∧
    ∀ (N M : ℕ) (c u0 : Fin N → ℤ), (∀ i, |c i| ≤ M) → (∀ i, |u0 i| ≤ M) →
      ((∃ k, recSeq N c u0 k = 0) → ∃ k ≤ θ N M, recSeq N c u0 k = 0) ∧
      ∀ k k', θ N M < k → θ N M < k' → k % ψ N = k' % ψ N →
        (recSeq N c u0 k = 0 ↔ recSeq N c u0 k' = 0)

/-! ### The period function is primitive recursive -/

theorem primrec_factorial : Primrec Nat.factorial := by
  have h : Primrec (Nat.rec 1 (fun n ih => (n + 1) * ih) : ℕ → ℕ) :=
    Primrec.nat_rec₁ 1 (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.fst) Primrec.snd)
  refine h.of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => simp only [Nat.factorial_succ]; rw [← ih]

theorem primrec_pow : Primrec₂ (fun a b : ℕ => a ^ b) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem primrec_skolemPeriod : Primrec skolemPeriod := by
  have hF : Primrec Nat.factorial := primrec_factorial
  have h1 : Primrec (fun N : ℕ => 2 * N.factorial) :=
    Primrec.nat_mul.comp (Primrec.const 2) hF
  have h2 : Primrec (fun N : ℕ => N.factorial + 1) := Primrec.succ.comp hF
  have h3 : Primrec (fun N : ℕ => (2 * N.factorial) ^ (N.factorial + 1)) :=
    primrec_pow.comp h1 h2
  exact (hF.comp h3).of_eq fun N => rfl

theorem skolemPeriod_pos (N : ℕ) : 1 ≤ skolemPeriod N :=
  Nat.factorial_pos _

/-! ### The bridge -/

/-- Hypothesis S follows from the three parts of C32, with θ = `skolemExplicit`
and ψ = `skolemPeriod`. -/
theorem hypothesisS_of_parts (h : UsedParts) : HypothesisS := by
  obtain ⟨hbound, hcomp, hper⟩ := h
  refine ⟨skolemExplicit, skolemPeriod, hcomp, primrec_skolemPeriod.to_comp,
    skolemPeriod_pos, ?_⟩
  intro N M c u0 hc hu
  refine ⟨hbound N M c u0 hc hu, ?_⟩
  exact (hper N M c u0 hc hu).2

end Aard.SkolemBridge
