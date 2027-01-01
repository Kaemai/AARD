import JointToeplitz
import JointMinor
import Mathlib.SetTheory.Cardinal.Finite

/-!
Section 10. For every r, one free digit at even width 2r+2 has exactly
the same success count as two free digits at odd width 2r+1. The proof
exhibits a bijection of the actual successful tapes.
-/

namespace Anzis.Joint

open Matrix

noncomputable section

variable {K : Type*} [Field K]

private def rowA (r : ℕ) (i : Fin (2*r+2)) : Fin (4*r+2+1) :=
  ⟨pairStart i.val + 1, by unfold pairStart; omega⟩

private def colA (r : ℕ) (i : Fin (2*r+2)) : Fin (4*r+2+1) :=
  ⟨i.val, by omega⟩

private def rowB (r : ℕ) (i : Fin (2*r+1)) : Fin (4*r+2+1) :=
  ⟨4*r+2 - i.val, by omega⟩

private def colB (r : ℕ) (i : Fin (2*r+1)) : Fin (4*r+2+1) :=
  ⟨4*r+2 - (pairStart i.val + 2), by omega⟩

private theorem split_cols (r : ℕ) : Split (colA r) (rowB r) := by
  constructor
  · intro i j e
    simp only [colA, Fin.mk.injEq] at e
    exact Fin.ext e
  · intro i j e
    simp only [rowB, Fin.mk.injEq] at e
    omega
  · intro i j
    simp only [colA, rowB, ne_eq, Fin.mk.injEq]
    omega
  · intro k
    by_cases h : k.val < 2*r+2
    · exact Or.inl ⟨⟨k.val, h⟩, rfl⟩
    · right
      refine ⟨⟨4*r+2-k.val, by omega⟩, Fin.ext ?_⟩
      simp only [rowB]
      omega

private theorem split_rows (r : ℕ) : Split (rowA r) (colB r) := by
  constructor
  · intro i j e
    simp only [rowA, pairStart, Fin.mk.injEq] at e
    omega
  · intro i j e
    simp only [colB, pairStart, Fin.mk.injEq] at e
    omega
  · intro i j
    simp only [rowA, colB, pairStart, ne_eq, Fin.mk.injEq]
    omega
  · intro k
    by_cases h : k.val % 4 = 1 ∨ k.val % 4 = 2
    · left
      refine ⟨⟨2 * (k.val / 4) + k.val % 4 - 1, by omega⟩, Fin.ext ?_⟩
      simp only [rowA, pairStart]
      omega
    · right
      by_cases hz : k.val % 4 = 0
      · refine ⟨⟨2 * (r - k.val / 4), by omega⟩, Fin.ext ?_⟩
        simp only [colB, pairStart]
        omega
      · refine ⟨⟨2 * (r - k.val / 4) - 1, by omega⟩, Fin.ext ?_⟩
        simp only [colB, pairStart]
        omega

private theorem reflected (r : ℕ) (x : Fin (4*r+2) → K) :
    (triangular x).submatrix (rowB r) (colB r) = (windows (2*r+1) 2 x)ᵀ := by
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.transpose_apply, triangular, windows,
    Matrix.of_apply, rowB, colB, pairStart]
  split_ifs with h h' h'
  · congr 1
    omega
  · omega
  · omega
  · rfl

/-- The two complementary minors have matching singularity for each tape.
The first is evaluated on the original series, the second on its reciprocal. -/
theorem complementary_event (r : ℕ) (x : Fin (4*r+2) → K) :
    (windows (2*r+2) 1 x).det ≠ 0 ↔
      (windows (2*r+1) 2 (reciprocal x)).det ≠ 0 := by
  have h := complementary_minor (triangular_mul_reciprocal x) (split_rows r) (split_cols r)
  rw [reflected, Matrix.det_transpose] at h
  exact not_congr h

/-- A bijection of the successful input sets at consecutive widths. -/
def complementary_equiv (r : ℕ) :
    {x : Fin (4*r+2) → K // (windows (2*r+2) 1 x).det ≠ 0} ≃
    {x : Fin (4*r+2) → K // (windows (2*r+1) 2 x).det ≠ 0} where
  toFun x := ⟨reciprocal x.val, (complementary_event r x.val).mp x.property⟩
  invFun y := ⟨reciprocal y.val, (complementary_event r _).mpr (by
    rw [reciprocal_involutive y.val]
    exact y.property)⟩
  left_inv x := Subtype.ext (reciprocal_involutive x.val)
  right_inv y := Subtype.ext (reciprocal_involutive y.val)

/-- Equality of success counts. The ambient input sets also agree, so
over finite fields this is equality of success probabilities. -/
theorem complementary_count (r : ℕ) :
    Nat.card {x : Fin (4*r+2) → K // (windows (2*r+2) 1 x).det ≠ 0} =
    Nat.card {x : Fin (4*r+2) → K // (windows (2*r+1) 2 x).det ≠ 0} :=
  Nat.card_congr (complementary_equiv r)

end

end Anzis.Joint
