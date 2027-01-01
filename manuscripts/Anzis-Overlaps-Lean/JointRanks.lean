import JointWindows
import JointInversion
import Mathlib.Data.Matrix.Rank

/-!
The pair of row spaces, their intersection, and the exact joint distribution
of the four ranks. We retain all four subspaces through the inversion instead
of first grouping them by dimension. This works with integer counts.
-/

namespace Anzis.Joint

open Matrix Module

noncomputable section

variable {K : Type*} [Field K]

/-- Row counts for the first list, the second list, the entire stack and
the stack with the final row deleted. -/
def rows (r : ℕ) (j : Fin 4) : ℕ :=
  if j.val < 2 then r else if j.val = 2 then 2*r else 2*r-1

def pick (r : ℕ) (j : Fin 4) (i : Fin (rows r j)) : Fin (2*r) :=
  ⟨if j.val < 2 then 2*i.val+j.val else i.val, by
    split
    · rename_i h
      have hr : rows r j = r := if_pos h
      omega
    · have hr : rows r j ≤ 2*r := by
        unfold rows
        split_ifs <;> omega
      omega⟩

/-- The actual four matrices in Section 2, with the columns reversed
as in Section 1. -/
def tests (r : ℕ) (x : Fin (4*r-1) → K) (j : Fin 4) :
    Matrix (Fin (rows r j)) (Fin (2*r)) K :=
  (windows (2*r) 2 x).submatrix (pick r j) id

def firstSpace (r : ℕ) (x : Fin (4*r-1) → K) :=
  Submodule.span K (Set.range (tests r x 0).row)

def secondSpace (r : ℕ) (x : Fin (4*r-1) → K) :=
  Submodule.span K (Set.range (tests r x 1).row)

theorem row_union (r : ℕ) (x : Fin (4*r-1) → K) :
    Set.range (windows (2*r) 2 x).row =
    Set.range (tests r x 0).row ∪ Set.range (tests r x 1).row := by
  apply Set.ext
  intro v
  constructor
  · rintro ⟨i, rfl⟩
    by_cases h : i.val % 2 = 0
    · left
      let k : Fin r := ⟨i.val / 2, by omega⟩
      have h' : pick r 0 k = i := by
        apply Fin.ext
        change 2 * (i.val / 2) + 0 = i.val
        omega
      exact ⟨k, congrArg (windows (2*r) 2 x).row h'⟩
    · right
      let k : Fin r := ⟨i.val / 2, by omega⟩
      have h' : pick r 1 k = i := by
        apply Fin.ext
        change 2 * (i.val / 2) + 1 = i.val
        omega
      exact ⟨k, congrArg (windows (2*r) 2 x).row h'⟩
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨pick r 0 i, rfl⟩
    · exact ⟨pick r 1 i, rfl⟩

/-- The full corank equals the two marginal deficiencies plus the
dimension of the intersection. -/
theorem corank_split (r : ℕ) (x : Fin (4*r-1) → K) :
    2*r - (windows (2*r) 2 x).rank =
      (r - (tests r x 0).rank) + (r - (tests r x 1).rank) +
      finrank K (firstSpace r x ⊓ secondSpace r x : Submodule K (Fin (2*r) → K)) := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq (firstSpace r x) (secondSpace r x)
  have h₀ : (tests r x 0).rank ≤ r := Matrix.rank_le_height _
  have h₁ : (tests r x 1).rank ≤ r := Matrix.rank_le_height _
  have full : (windows (2*r) 2 x).rank + finrank K
      (firstSpace r x ⊓ secondSpace r x : Submodule K (Fin (2*r) → K)) =
      (tests r x 0).rank + (tests r x 1).rank := by
    rw [Matrix.rank_eq_finrank_span_row, row_union r x, Submodule.span_union,
      Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row]
    exact h
  omega

/-- The intersection fails to explain the entire corank exactly when
one of the lists fails to have full row rank. -/
theorem corank_exception (r : ℕ) (x : Fin (4*r-1) → K) :
    2*r - (windows (2*r) 2 x).rank ≠
      finrank K (firstSpace r x ⊓ secondSpace r x : Submodule K (Fin (2*r) → K)) ↔
      (tests r x 0).rank < r ∨ (tests r x 1).rank < r := by
  rw [corank_split]
  omega

/-- The four right kernels are recorded on the same input. -/
abbrev Spaces (K : Type*) [Field K] (r : ℕ) := Fin 4 → Submodule K (Fin (2*r) → K)

def kernels (r : ℕ) (x : Fin (4*r-1) → K) : Spaces K r :=
  fun j => LinearMap.ker (tests r x j).mulVecLin

def readRanks (r : ℕ) (W : Spaces K r) : Fin 4 → ℕ := fun j => 2*r - finrank K (W j)

theorem read_kernels (r : ℕ) (x : Fin (4*r-1) → K) :
    readRanks r (kernels r x) = fun j => (tests r x j).rank := by
  funext j
  have eq := (tests r x j).mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi, Fintype.card_fin] at eq
  unfold readRanks kernels Matrix.rank
  exact Nat.sub_eq_of_eq_add eq.symm

end

end Anzis.Joint
