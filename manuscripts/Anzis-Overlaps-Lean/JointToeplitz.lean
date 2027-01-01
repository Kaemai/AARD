import JointWindows
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.LinearAlgebra.Matrix.SemiringInverse

/-! The finite reciprocal map on positive digits of a unit series. -/

namespace Anzis.Joint

open PowerSeries

noncomputable section

variable {K : Type*} [Field K] {d : ℕ}

/-- Unit lower triangular Toeplitz matrix of a tape. -/
def triangular (x : Fin d → K) : Matrix (Fin (d+1)) (Fin (d+1)) K :=
  Matrix.of fun i j => if j.val ≤ i.val then tape x (i.val - j.val) else 0

/-- Positive coefficients, through degree d, of the formal reciprocal. -/
def reciprocal (x : Fin d → K) : Fin d → K :=
  fun i => coeff K (i.val + 1) ((PowerSeries.mk (tape x))⁻¹)

theorem reciprocal_coeff (x : Fin d → K) (k : ℕ) (hk : k ≤ d) :
    tape (reciprocal x) k = coeff K k ((PowerSeries.mk (tape x))⁻¹) := by
  cases k with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv]
    simp [tape]
  | succ k =>
    have h : k < d := by omega
    simp [tape, h, reciprocal]

/-- Matrix multiplication computes the truncated convolution, including
the constant term. -/
theorem triangular_mul_reciprocal (x : Fin d → K) :
    triangular x * triangular (reciprocal x) = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hij : j.val ≤ i.val
  · have convolution : (∑ k, triangular x i k * triangular (reciprocal x) k j) =
        coeff K (i.val - j.val) ((PowerSeries.mk (tape x)) * (PowerSeries.mk (tape x))⁻¹) := by
      rw [PowerSeries.coeff_mul]
      let good := Finset.univ.filter (fun k : Fin (d+1) => j.val ≤ k.val ∧ k.val ≤ i.val)
      refine (Finset.sum_subset (Finset.subset_univ good) ?_).symm.trans ?_
      · intro k _ hk
        simp only [good, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        by_cases hi : k.val ≤ i.val
        · have hj : ¬ j.val ≤ k.val := by omega
          simp only [triangular, Matrix.of_apply, if_neg hj, mul_zero]
        · simp only [triangular, Matrix.of_apply, if_neg hi, zero_mul]
      refine Finset.sum_bij (fun k _ => (i.val - k.val, k.val - j.val)) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [good, Finset.mem_filter] at hk
        rw [Finset.mem_antidiagonal]
        dsimp
        omega
      · intro k hk l hl eq
        simp only [good, Finset.mem_filter] at hk hl
        simp only [Prod.mk.injEq] at eq
        exact Fin.ext (by omega)
      · rintro ⟨a,b⟩ hab
        rw [Finset.mem_antidiagonal] at hab
        dsimp at hab
        refine ⟨⟨j.val + b, by omega⟩, ?_, ?_⟩
        · simp only [good, Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        · simp only [Prod.mk.injEq]
          omega
      · intro k hk
        simp only [good, Finset.mem_filter] at hk
        simp only [triangular, Matrix.of_apply, if_pos hk.2.1, if_pos hk.2.2,
          PowerSeries.coeff_mk]
        rw [reciprocal_coeff _ _ (by omega)]
    have unit : constantCoeff K (PowerSeries.mk (tape x)) ≠ 0 := by simp [tape]
    rw [convolution, PowerSeries.mul_inv_cancel _ unit, PowerSeries.coeff_one]
    have : i.val - j.val = 0 ↔ i = j := by omega
    simp only [this]
  · have ne : i ≠ j := by omega
    rw [if_neg ne]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hi : k.val ≤ i.val
    · have hj : ¬ j.val ≤ k.val := by omega
      simp only [triangular, Matrix.of_apply, if_neg hj, mul_zero]
    · simp only [triangular, Matrix.of_apply, if_neg hi, zero_mul]

theorem triangular_injective : Function.Injective (triangular (d := d) (K := K)) := by
  intro x y h
  funext i
  have hentry := congrArg (fun M : Matrix (Fin (d+1)) (Fin (d+1)) K =>
      M i.succ 0) h
  simpa [triangular, tape, i.isLt] using hentry

/-- Reciprocation preserves uniform counting measure without any
assumption on the characteristic. -/
theorem reciprocal_involutive : Function.Involutive (reciprocal (d := d) (K := K)) := by
  intro x
  apply triangular_injective
  calc
    _ = 1 * triangular (reciprocal (reciprocal x)) := (one_mul _).symm
    _ = triangular x * (triangular (reciprocal x) * triangular (reciprocal (reciprocal x))) := by
      rw [← Matrix.mul_assoc, triangular_mul_reciprocal]
    _ = triangular x := by rw [triangular_mul_reciprocal, mul_one]

end

end Anzis.Joint
