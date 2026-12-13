/-
AARD mechanisms, addendum: the q-binomial theorem behind the inverse of the complement matrix (R34).
Produced using Claude to execute and run the generator architecture built by Kareem Ibrahem.

R34 says that the preservation probabilities `p_U` of a random `k × n` matrix determine the law of its kernel:
`Pr[ker S = K, rank S = k] = q^(-k(n-k)) ∑_U c(dim (U ∩ K)) p_U`.  The coefficient is
`c(i) = ∑_j (-1)^j q^(tri (j+1)) [i, j]`, and the theorem `inverse_coefficient` below evaluates it as
`∏_{l=1}^{i} (1 - q^l)`.  It is the case `x = q` of the q-binomial theorem `q_binomial`.
`gb` and `tri` are the Gaussian binomial coefficients and triangular numbers of `Aard.Counting`.

R37 extends this to every rank.  The coefficient of `p_j(L)` in `Pr[ker S = K]` is, up to a power of `q`,
`∑_u (-1)^u q^(tri u) (q^i)^(m-u) [m, u]` with `i = dim (K ∩ L)` and `m = n - dim (K + L)`.
`q_binomial_hom` is the homogeneous q-binomial theorem, `full_inverse_coefficient` evaluates the sum as
`∏_{l<m} (q^i - q^l)`, and `full_inverse_coefficient_zero` says that it vanishes for `i < m`: the levels below
the rank of `K` do not enter.
-/
import Aard.Counting
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Aard

open Finset

/-- A Gaussian binomial coefficient with lower index above the upper one vanishes. -/
theorem gb_eq_zero_of_lt (q : ℤ) : ∀ n k : ℕ, n < k → gb q n k = 0
  | _, 0, h => absurd h (Nat.not_lt_zero _)
  | 0, k + 1, _ => by simp [gb]
  | n + 1, k + 1, h => by
      rw [gb_succ_succ, gb_eq_zero_of_lt q n k (by omega), gb_eq_zero_of_lt q n (k + 1) (by omega)]
      simp

/-- The q-binomial theorem: `∑_j (-1)^j q^(j(j-1)/2) x^j [n, j] = ∏_{l<n} (1 - x q^l)`. -/
theorem q_binomial (q : ℤ) (n : ℕ) : ∀ x : ℤ,
    ∑ j ∈ range (n + 1), (-1 : ℤ) ^ j * q ^ tri j * x ^ j * gb q n j
      = ∏ l ∈ range n, (1 - x * q ^ l) := by
  induction n with
  | zero => intro x; simp [gb, tri]
  | succ n ih =>
    intro x
    have hstep : ∀ j ∈ range (n + 1),
        (-1 : ℤ) ^ (j + 1) * q ^ tri (j + 1) * x ^ (j + 1) * gb q (n + 1) (j + 1)
          = -x * ((-1 : ℤ) ^ j * q ^ tri j * (x * q) ^ j * gb q n j)
            + (-1 : ℤ) ^ (j + 1) * q ^ tri (j + 1) * (x * q) ^ (j + 1) * gb q n (j + 1) := by
      intro j _
      rw [gb_succ_succ, tri_succ]
      ring
    have h0 : (-1 : ℤ) ^ 0 * q ^ tri 0 * x ^ 0 * gb q (n + 1) 0
        = (-1 : ℤ) ^ 0 * q ^ tri 0 * (x * q) ^ 0 * gb q n 0 := by
      simp [gb, tri]
    have hsum : ∑ j ∈ range (n + 1),
          (-1 : ℤ) ^ (j + 1) * q ^ tri (j + 1) * (x * q) ^ (j + 1) * gb q n (j + 1)
        + (-1 : ℤ) ^ 0 * q ^ tri 0 * (x * q) ^ 0 * gb q n 0
        = ∏ l ∈ range n, (1 - x * q * q ^ l) := by
      rw [← sum_range_succ' (fun j => (-1 : ℤ) ^ j * q ^ tri j * (x * q) ^ j * gb q n j) (n + 1)]
      rw [sum_range_succ, ih (x * q), gb_eq_zero_of_lt q n (n + 1) (by omega)]
      simp
    rw [sum_range_succ', sum_congr rfl hstep, sum_add_distrib, ← mul_sum, ih (x * q), h0, add_assoc,
      hsum, prod_range_succ']
    have hprod : ∏ l ∈ range n, (1 - x * q ^ (l + 1)) = ∏ l ∈ range n, (1 - x * q * q ^ l) :=
      prod_congr rfl (fun l _ => by ring)
    rw [hprod]
    ring

/-- The coefficient of the inverse of the complement matrix:
`∑_j (-1)^j q^(j(j+1)/2) [i, j] = ∏_{l=1}^{i} (1 - q^l)`. -/
theorem inverse_coefficient (q : ℤ) (i : ℕ) :
    ∑ j ∈ range (i + 1), (-1 : ℤ) ^ j * q ^ tri (j + 1) * gb q i j
      = ∏ l ∈ range i, (1 - q ^ (l + 1)) := by
  have h := q_binomial q i q
  have hl : ∀ j ∈ range (i + 1), (-1 : ℤ) ^ j * q ^ tri (j + 1) * gb q i j
      = (-1 : ℤ) ^ j * q ^ tri j * q ^ j * gb q i j := by
    intro j _
    rw [tri_succ, pow_add]
    ring
  rw [sum_congr rfl hl, h]
  exact prod_congr rfl (fun l _ => by ring)

/-- The homogeneous q-binomial theorem:
`∑_u (-1)^u q^(u(u-1)/2) x^u y^(n-u) [n, u] = ∏_{l<n} (y - x q^l)`. -/
theorem q_binomial_hom (q : ℤ) (n : ℕ) : ∀ x y : ℤ,
    ∑ u ∈ range (n + 1), (-1 : ℤ) ^ u * q ^ tri u * x ^ u * y ^ (n - u) * gb q n u
      = ∏ l ∈ range n, (y - x * q ^ l) := by
  induction n with
  | zero => intro x y; simp [gb, tri]
  | succ n ih =>
    intro x y
    have hstep : ∀ j ∈ range (n + 1),
        (-1 : ℤ) ^ (j + 1) * q ^ tri (j + 1) * x ^ (j + 1) * y ^ (n + 1 - (j + 1)) * gb q (n + 1) (j + 1)
          = -x * ((-1 : ℤ) ^ j * q ^ tri j * (x * q) ^ j * y ^ (n - j) * gb q n j)
            + (-1 : ℤ) ^ (j + 1) * q ^ tri (j + 1) * (x * q) ^ (j + 1) * y ^ (n - j) * gb q n (j + 1) := by
      intro j _
      rw [gb_succ_succ, tri_succ, Nat.add_sub_add_right]
      ring
    have h0 : (-1 : ℤ) ^ 0 * q ^ tri 0 * x ^ 0 * y ^ (n + 1 - 0) * gb q (n + 1) 0 = y ^ (n + 1) := by
      simp [gb, tri]
    have hsum : ∑ j ∈ range (n + 1),
          (-1 : ℤ) ^ (j + 1) * q ^ tri (j + 1) * (x * q) ^ (j + 1) * y ^ (n - j) * gb q n (j + 1)
        + y ^ (n + 1)
        = y * ∑ u ∈ range (n + 1), (-1 : ℤ) ^ u * q ^ tri u * (x * q) ^ u * y ^ (n - u) * gb q n u := by
      have hterm : ∀ j ∈ range n,
          (-1 : ℤ) ^ (j + 1) * q ^ tri (j + 1) * (x * q) ^ (j + 1) * y ^ (n - j) * gb q n (j + 1)
            = y * ((-1 : ℤ) ^ (j + 1) * q ^ tri (j + 1) * (x * q) ^ (j + 1) * y ^ (n - (j + 1))
                * gb q n (j + 1)) := by
        intro j hj
        have hjn : n - j = (n - (j + 1)) + 1 := by
          have := mem_range.mp hj
          omega
        rw [hjn, pow_succ]
        ring
      have hz : (-1 : ℤ) ^ 0 * q ^ tri 0 * (x * q) ^ 0 * y ^ (n - 0) * gb q n 0 = y ^ n := by
        simp [gb, tri]
      rw [sum_range_succ, gb_eq_zero_of_lt q n (n + 1) (by omega),
        sum_range_succ' (fun u => (-1 : ℤ) ^ u * q ^ tri u * (x * q) ^ u * y ^ (n - u) * gb q n u) n,
        mul_add, mul_sum, sum_congr rfl hterm, hz]
      ring
    rw [sum_range_succ', sum_congr rfl hstep, sum_add_distrib, ← mul_sum, ih (x * q) y, h0, add_assoc,
      hsum, ih (x * q) y, prod_range_succ']
    have hprod : ∏ l ∈ range n, (y - x * q ^ (l + 1)) = ∏ l ∈ range n, (y - x * q * q ^ l) :=
      prod_congr rfl (fun l _ => by ring)
    rw [hprod]
    ring

/-- The coefficient sum of the full inverse (R37):
`∑_u (-1)^u q^(u(u-1)/2) (q^i)^(m-u) [m, u] = ∏_{l<m} (q^i - q^l)`. -/
theorem full_inverse_coefficient (q : ℤ) (m i : ℕ) :
    ∑ u ∈ range (m + 1), (-1 : ℤ) ^ u * q ^ tri u * (q ^ i) ^ (m - u) * gb q m u
      = ∏ l ∈ range m, (q ^ i - q ^ l) := by
  have h := q_binomial_hom q m 1 (q ^ i)
  simpa using h

/-- Triangularity of the full inverse (R37): for `i < m` the coefficient sum vanishes, so the levels
below the rank of a kernel do not enter its probability. -/
theorem full_inverse_coefficient_zero (q : ℤ) (m i : ℕ) (h : i < m) :
    ∑ u ∈ range (m + 1), (-1 : ℤ) ^ u * q ^ tri u * (q ^ i) ^ (m - u) * gb q m u = 0 := by
  rw [full_inverse_coefficient]
  exact prod_eq_zero (mem_range.mpr h) (sub_self _)

end Aard
