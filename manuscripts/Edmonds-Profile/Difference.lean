import Mathlib.Algebra.Group.Invertible.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Insert
import Mathlib.Logic.Function.Basic

/-!
Two identities for an arbitrary, possibly noncommutative, ring and a finite
coordinate criterion. In a matrix application the ring can be taken over a
rational function field.
-/
namespace Edmonds.Difference

section
variable {A : Type} [Ring A]

/-- The two placements of the inverse describe the same response. -/
theorem push_through (C Z : A) [Invertible (1 - Z * C)] [Invertible (1 - C * Z)] :
    ⅟ (1 - Z * C) * Z = Z * ⅟ (1 - C * Z) := by
  have h : Z * (1 - C * Z) = (1 - Z * C) * Z := by
    rw [mul_sub, sub_mul, mul_one, one_mul, mul_assoc]
  calc
    _ = ⅟ (1 - Z * C) * (Z * (1 - C * Z)) * ⅟ (1 - C * Z) := by
      rw [← mul_assoc, mul_assoc (_ * Z), mul_invOf_self, mul_one]
    _ = _ := by rw [h, ← mul_assoc, invOf_mul_self, one_mul]

/-- A difference of two responses with the inverses on opposite sides. -/
theorem resolvent_difference (C Y Z : A)
    [Invertible (1 - Y * C)] [Invertible (1 - C * Z)] :
    ⅟ (1 - Y * C) * Y - Z * ⅟ (1 - C * Z) =
    ⅟ (1 - Y * C) * (Y - Z) * ⅟ (1 - C * Z) := by
  have h : Y - Z = Y * (1 - C * Z) - (1 - Y * C) * Z := by
    rw [mul_sub, sub_mul, mul_one, one_mul, mul_assoc, sub_sub_sub_cancel_right]
  rw [h, mul_sub, sub_mul, ← mul_assoc, ← mul_assoc, invOf_mul_self,
    one_mul, mul_assoc (_ * Y), mul_invOf_self, mul_one]

/-- The same difference using the left inverse placement on both responses. -/
theorem left_difference (C Y Z : A)
    [Invertible (1 - Y * C)] [Invertible (1 - Z * C)] [Invertible (1 - C * Z)] :
    ⅟ (1 - Y * C) * Y - ⅟ (1 - Z * C) * Z =
    ⅟ (1 - Y * C) * (Y - Z) * ⅟ (1 - C * Z) := by
  rw [push_through C Z, resolvent_difference]

end

/-- Invariance when zeroing any single entry forces constancy on all tuples. -/
theorem telescope {ι A B : Type} [Fintype ι] [DecidableEq ι] [Zero A]
    (f : (ι → A) → B) (h : ∀ x i, f x = f (Function.update x i 0))
    (x : ι → A) : f x = f 0 := by
  have step (s : Finset ι) : f x = f (fun j => if j ∈ s then 0 else x j) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s _ ih =>
      refine ih.trans ((h _ i).trans ?_)
      apply congrArg f
      funext j
      by_cases hj : j = i
      · subst j
        simp
      · simp [Function.update_of_ne hj, hj]
  simpa only [Finset.mem_univ, if_true, Pi.zero_def] using step Finset.univ

end Edmonds.Difference

#print axioms Edmonds.Difference.push_through
#print axioms Edmonds.Difference.resolvent_difference
#print axioms Edmonds.Difference.left_difference
#print axioms Edmonds.Difference.telescope
