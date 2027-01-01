import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Polynomial tests of overlapping windows

Sections 2.1 and 3 of *Polynomial relations and the Anzis bound for overlapping
windows*. The row count, width, number of tests and tape length are distinct.
The equations are valid with arbitrary overlaps and with a prescribed prefix.
-/

open Polynomial Finset

noncomputable section
namespace Anzis.Relations

variable {K : Type*} [Field K] {m r n L : ℕ}

/-- A polynomial with the given coefficient vector at the row starts. -/
def rowPoly (s : Fin m → ℕ) (u : Fin m → K) : K[X] :=
  ∑ i, C (u i) * X ^ s i

/-- The column factor has degree strictly below the width. -/
def colPoly (v : Fin n → K) : K[X] :=
  ∑ j, C (v j) * X ^ (j : ℕ)

/-- Multiplication of the tensor of the tests with the column factors. -/
def output (s : Fin m → ℕ) (U : Fin r → Fin m → K)
    (v : Fin r × Fin n → K) : K[X] :=
  ∑ a, rowPoly s (U a) * colPoly (fun j => v (a,j))

theorem output_coeff (s : Fin m → ℕ) (U : Fin r → Fin m → K)
    (v : Fin r × Fin n → K) (k : ℕ) :
    (output s U v).coeff k =
      ∑ b : Fin r × Fin n, ∑ i, if k = s i + (b.2 : ℕ) then v b * U b.1 i else 0 := by
  unfold output rowPoly colPoly
  rw [Fintype.sum_prod_type]
  simp only [Finset.mul_sum, Finset.sum_mul, finset_sum_coeff]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [show (C (U a i) * X ^ s i) * (C (v (a, j)) * X ^ (j : ℕ)) =
      C (v (a,j) * U a i) * X ^ (s i + (j : ℕ)) by
        rw [map_mul, pow_add]; ring, coeff_C_mul_X_pow]

/-- No tail of the polynomial lies beyond the given tape. -/
theorem output_vanishes (s : Fin m → ℕ) (U : Fin r → Fin m → K)
    (v : Fin r × Fin n → K) (hL : ∀ i, s i + n ≤ L)
    {k : ℕ} (hk : L ≤ k) : (output s U v).coeff k = 0 := by
  rw [output_coeff]
  refine sum_eq_zero fun b _ => sum_eq_zero fun i _ => if_neg ?_
  have := hL i
  have := b.2.isLt
  omega

/-- The input is a uniform tape. At positive p replace the first p digits
by zeros followed by a one. Every physical tape has the same multiplicity. -/
def tape (p : ℕ) (x : Fin L → K) (k : Fin L) : K :=
  if (k : ℕ) + 1 = p then 1 else if p ≤ (k : ℕ) then x k else 0

/-- Position within a window. -/
def pos (s : Fin m → ℕ) (hL : ∀ i, s i + n ≤ L) (i : Fin m) (j : Fin n) :
    Fin L := ⟨s i + (j : ℕ), lt_of_lt_of_le (Nat.add_lt_add_left j.isLt _) (hL i)⟩

/-- The r combinations of the rows, each with n entries. -/
def test (s : Fin m → ℕ) (hL : ∀ i, s i + n ≤ L)
    (U : Fin r → Fin m → K) (p : ℕ) (x : Fin L → K)
    (b : Fin r × Fin n) : K :=
  ∑ i, U b.1 i * tape p x (pos s hL i b.2)

/-- Pairing against an arbitrary tensor agrees with pairing the polynomial
product against the digits. In particular a shared digit is counted once for
each of its occurrences in the array. -/
theorem pairing (s : Fin m → ℕ) (hL : ∀ i, s i + n ≤ L)
    (U : Fin r → Fin m → K) (p : ℕ) (x : Fin L → K)
    (v : Fin r × Fin n → K) :
    ∑ b, v b * test s hL U p x b =
      ∑ k : Fin L, (output s U v).coeff k * tape p x k := by
  simp only [output_coeff, Finset.sum_mul]
  rw [Finset.sum_comm (s := (univ : Finset (Fin L)))]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm]
  unfold test
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single (pos s hL i b.2)]
  · simp [pos, mul_assoc]
  · intro k _ hne
    rw [if_neg (show (k : ℕ) ≠ s i + (b.2 : ℕ) from fun h => hne (Fin.ext h)), zero_mul]
  · simp

/-- Discard coefficients at the prescribed positions. -/
def high (p : ℕ) (P : K[X]) (k : Fin L) : K :=
  if p ≤ (k : ℕ) then P.coeff k else 0

/-- Evaluate the fixed part of the tape. -/
def impulse (p : ℕ) (P : K[X]) : K :=
  if p = 0 then 0 else P.coeff (p-1)

theorem split_tape (p : ℕ) (hp : p ≤ L) (P : K[X]) (x : Fin L → K) :
    ∑ k : Fin L, P.coeff k * tape p x k =
      impulse p P + ∑ k : Fin L, x k * high p P k := by
  have hd (k : Fin L) : P.coeff k * tape p x k =
      (if (k : ℕ) + 1 = p then P.coeff k else 0) + x k * high p P k := by
    unfold tape high
    split_ifs <;> first | omega | simp [mul_comm]
  simp only [hd, Finset.sum_add_distrib]
  congr 1
  cases p with
  | zero => simp [impulse]
  | succ p =>
    rw [Finset.sum_eq_single (⟨p, by omega⟩ : Fin L)]
    · simp [impulse]
    · intro k _ hne
      exact if_neg fun h => hne (Fin.ext (Nat.succ.inj h))
    · simp

/-- The finite projection recognizes the full degree condition. -/
theorem high_eq_zero_iff (s : Fin m → ℕ) (hL : ∀ i, s i + n ≤ L)
    (U : Fin r → Fin m → K) (v : Fin r × Fin n → K) (p : ℕ) :
    (high p (output s U v) : Fin L → K) = 0 ↔
      ∀ k : ℕ, p ≤ k → (output s U v).coeff k = 0 := by
  constructor
  · intro h k hk
    by_cases h' : k < L
    · simpa [high, hk] using congrFun h ⟨k,h'⟩
    · exact output_vanishes s U v hL (le_of_not_gt h')
  · intro h
    funext k
    simp only [high, Pi.zero_apply]
    split
    · exact h k ‹_›
    · rfl

end Anzis.Relations
