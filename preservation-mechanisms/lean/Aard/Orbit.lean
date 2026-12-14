/-
AARD mechanisms, addendum: two counting identities behind the orbit system of R39.
Produced using Claude to execute and run the generator architecture built by Kareem Ibrahem.

R39 (construction and criterion by Kareem Ibrahem).  For irreducible `χ` of degree `n` the kernels of Krylov sketches are
the multiples `h K_0` of `K_0 = span(1, .., α^(n-k-1))`, and the preservation probabilities on the multiples of
`U_0 = span(1, .., α^(k-1))` form a cyclic system with `f(g) = [U_0 ∩ g K_0 = 0]`.  The bad `g` are the reduced
fractions `u/κ` with `deg u < k` and `deg κ < n - k`.

`reduced_weight`: a reduced fraction with room `D + 1` for a common factor is counted `1 + q + .. + q^(D+1)` times among
all fractions of the box and `1 + q + .. + q^D` times in the box smaller by one, so `(big) - q (small)` counts it once.
`orbit_bad_count`: with `q^j - 1` nonzero polynomials of degree `< j`, the reduced fractions number
`(q - 1)(q^(n-1) - 1)` up to the two scalings, that is `(q^(n-1) - 1)/(q - 1)` classes; hence `F(1) = q^(n-1)`.
-/
import Aard.Counting
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Aard

open Finset

/-- The weights of a reduced fraction in the two boxes telescope to 1. -/
theorem reduced_weight (q : ℤ) (D : ℕ) :
    ∑ e ∈ range (D + 2), q ^ e - q * ∑ e ∈ range (D + 1), q ^ e = 1 := by
  rw [sum_range_succ', mul_sum]
  have h : ∀ e ∈ range (D + 1), q ^ (e + 1) = q * q ^ e := fun e _ => by ring
  rw [sum_congr rfl h]
  simp

/-- Count of the reduced fractions: `k = a + 1`, `n - k = b + 1`, `n - 1 = a + b + 1`. -/
theorem orbit_bad_count (q : ℤ) (a b : ℕ) :
    (q ^ (a + 1) - 1) * (q ^ (b + 1) - 1) - q * (q ^ a - 1) * (q ^ b - 1)
      = (q - 1) * (q ^ (a + b + 1) - 1) := by
  ring

end Aard
