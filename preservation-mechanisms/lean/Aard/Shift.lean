/-
AARD mechanisms, addendum: the transform of the full-rank indicator (R38).
Produced using Claude to execute and run the generator architecture built by Kareem Ibrahem.

R38 (statement and derivation by Kareem Ibrahem).  Let `T` be a random `m × n` matrix over `F_q` with `m ≥ n`, and
`p(A) = Pr[T - A injective]` for every fixed matrix `A`.  Then `p = ν * f`, the additive convolution of the law `ν` of `T`
with the indicator `f` of full column rank.  At a matrix of rank `r` the Fourier transform of `f` is
`∑_{d=r}^{n} [n-r, d-r] (-1)^d q^(tri d) q^(m (n-d))`.

`shift_transform` evaluates this sum, written with `u = d - r`, as `(-1)^r q^(tri n) ∏_{l < n-r} (q^(m-r-l) - 1)`.
It is the homogeneous q-binomial theorem `q_binomial_hom` of `Aard.Inversion` at `x = q^r`, `y = q^m`.
`shift_transform_ne_zero` says that the value is not zero for `q ≥ 2`, so the convolution with `f` is invertible and the
probabilities `p(A)` determine the law of `T`.

`level_transform_valuation` treats every rank level: the transform of the indicator of rank `k`, at a matrix of rank `r`, is
`q^(tri k)` times an integer congruent to `(-1)^k` modulo `q`.  So it never vanishes (`level_transform_ne_zero`), and the
probabilities `Pr[rank (T - A) = k]` determine the law of `T` for every `k` from `0` to `min m n`.
-/
import Aard.Inversion

namespace Aard

open Finset

/-- Triangular numbers of a sum. -/
theorem tri_add (a b : ℕ) : tri (a + b) = tri a + a * b + tri b := by
  induction b with
  | zero => simp [tri]
  | succ b ih =>
    rw [← Nat.add_assoc, tri_succ, ih, tri_succ]
    ring

/-- A product of consecutive powers. -/
theorem prod_pow_shift (q : ℤ) (r : ℕ) : ∀ M : ℕ,
    ∏ l ∈ range M, q ^ (r + l) = q ^ (r * M + tri M) := by
  intro M
  induction M with
  | zero => simp [tri]
  | succ M ih =>
    rw [prod_range_succ, ih, tri_succ, ← pow_add]
    congr 1
    ring

/-- The transform of the full-rank indicator at a matrix of rank `r` (R38):
`∑_u (-1)^(r+u) q^(tri (r+u)) q^(m (n-r-u)) [n-r, u] = (-1)^r q^(tri n) ∏_{l<n-r} (q^(m-r-l) - 1)`. -/
theorem shift_transform (q : ℤ) (m n r : ℕ) (hr : r ≤ n) (hn : n ≤ m) :
    ∑ u ∈ range (n - r + 1),
        (-1 : ℤ) ^ (r + u) * q ^ tri (r + u) * q ^ (m * (n - r - u)) * gb q (n - r) u
      = (-1) ^ r * q ^ tri n * ∏ l ∈ range (n - r), (q ^ (m - r - l) - 1) := by
  obtain ⟨M, rfl⟩ : ∃ M, n = r + M := ⟨n - r, (Nat.add_sub_cancel' hr).symm⟩
  simp only [Nat.add_sub_cancel_left]
  have hterm : ∀ u ∈ range (M + 1),
      (-1 : ℤ) ^ (r + u) * q ^ tri (r + u) * q ^ (m * (M - u)) * gb q M u
        = ((-1) ^ r * q ^ tri r)
          * ((-1 : ℤ) ^ u * q ^ tri u * (q ^ r) ^ u * (q ^ m) ^ (M - u) * gb q M u) := by
    intro u _
    have h1 : q ^ tri (r + u) = q ^ tri r * (q ^ r) ^ u * q ^ tri u := by
      rw [tri_add, pow_add, pow_add, pow_mul]
    have h2 : q ^ (m * (M - u)) = (q ^ m) ^ (M - u) := pow_mul q m (M - u)
    rw [h1, h2, pow_add]
    ring
  rw [sum_congr rfl hterm, ← mul_sum, q_binomial_hom q M (q ^ r) (q ^ m)]
  have hfac : ∀ l ∈ range M, q ^ m - q ^ r * q ^ l = q ^ (r + l) * (q ^ (m - r - l) - 1) := by
    intro l hl
    have hl' : l < M := mem_range.mp hl
    have hm : q ^ m = q ^ (r + l) * q ^ (m - r - l) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hm]
    ring
  rw [prod_congr rfl hfac, prod_mul_distrib, prod_pow_shift, tri_add]
  ring

/-- Powers of an integer `q ≥ 2` with positive exponent are at least 2. -/
theorem two_le_pow (q : ℤ) (hq : 2 ≤ q) : ∀ k : ℕ, 0 < k → 2 ≤ q ^ k := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h
      simpa using hq
    · have h2 := ih h
      rw [pow_succ]
      nlinarith [mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr hq)]

/-- The transform of the full-rank indicator never vanishes (R38): the shifted probabilities determine the law. -/
theorem shift_transform_ne_zero (q : ℤ) (hq : 2 ≤ q) (m n r : ℕ) (hr : r ≤ n) (hn : n ≤ m) :
    (-1 : ℤ) ^ r * q ^ tri n * ∏ l ∈ range (n - r), (q ^ (m - r - l) - 1) ≠ 0 := by
  have hq0 : q ≠ 0 := by omega
  refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ hq0)) ?_
  rw [prod_ne_zero_iff]
  intro l hl
  have hl' : l < n - r := mem_range.mp hl
  have hpos : 0 < m - r - l := by omega
  have h1 := two_le_pow q hq (m - r - l) hpos
  intro h
  linarith

/-! ## Every rank level

For `m × n` matrices the indicator of rank `k` has, at a matrix of rank `r`, the transform
`∑_{j=0}^{k} (-1)^(k-j) q^(m j + tri (k-j)) [n-j, n-k] [n-r, j]` (Möbius inversion above the kernel and character
orthogonality; the derivation is in the report, not in Lean).  The exponents increase strictly with `j` when `k ≤ m`,
so the term `j = 0` decides the power of `q`. -/

/-- A Gaussian binomial with lower index 0 is 1. -/
theorem gb_zero_right (q : ℤ) (n : ℕ) : gb q n 0 = 1 := by
  cases n <;> simp [gb]

/-- Gaussian binomial coefficients are congruent to 1 modulo `q`. -/
theorem gb_eq_one_add (q : ℤ) : ∀ n k : ℕ, k ≤ n → ∃ c : ℤ, gb q n k = 1 + q * c := by
  intro n
  induction n with
  | zero =>
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    exact ⟨0, by simp [gb]⟩
  | succ n ih =>
    intro k hk
    cases k with
    | zero => exact ⟨0, by simp [gb]⟩
    | succ k =>
      obtain ⟨c, hc⟩ := ih k (by omega)
      refine ⟨c + q ^ k * gb q n (k + 1), ?_⟩
      rw [gb_succ_succ, hc, pow_succ]
      ring

theorem tri_le (j : ℕ) : tri j ≤ j * j := by
  induction j with
  | zero => simp [tri]
  | succ j ih =>
    rw [tri_succ]
    nlinarith

/-- The exponent of the term `j + 1` exceeds that of the term `0`. -/
theorem level_exponent (m k j : ℕ) (hj : j < k) (hkm : k ≤ m) :
    tri k + 1 ≤ m * (j + 1) + tri (k - (j + 1)) := by
  obtain ⟨a, rfl⟩ : ∃ a, k = a + (j + 1) := ⟨k - (j + 1), by omega⟩
  rw [Nat.add_sub_cancel, tri_add, tri_succ]
  have h1 := tri_le j
  have h2 : (a + (j + 1)) * (j + 1) ≤ m * (j + 1) := Nat.mul_le_mul_right _ hkm
  nlinarith

/-- The transform of the indicator of rank `k` at a matrix of rank `r`, for `m × n` matrices over `F_q`. -/
def levelTransform (q : ℤ) (m n k r : ℕ) : ℤ :=
  ∑ j ∈ range (k + 1),
    (-1 : ℤ) ^ (k - j) * q ^ (m * j + tri (k - j)) * gb q (n - j) (n - k) * gb q (n - r) j

example : levelTransform 2 2 2 2 0 = 6 := by decide
example : levelTransform 2 2 2 2 1 = -2 := by decide
example : levelTransform 2 2 2 1 1 = 1 := by decide

/-- The transform of a rank level is `q^(tri k)` times an integer congruent to `(-1)^k` modulo `q` (R38). -/
theorem level_transform_valuation (q : ℤ) (m n k r : ℕ) (hkm : k ≤ m) :
    ∃ c : ℤ, levelTransform q m n k r = q ^ tri k * ((-1) ^ k + q * c) := by
  obtain ⟨c0, hc0⟩ := gb_eq_one_add q n (n - k) (Nat.sub_le n k)
  unfold levelTransform
  rw [sum_range_succ']
  have h0 : (-1 : ℤ) ^ (k - 0) * q ^ (m * 0 + tri (k - 0)) * gb q (n - 0) (n - k) * gb q (n - r) 0
      = q ^ tri k * ((-1) ^ k * (1 + q * c0)) := by
    rw [Nat.sub_zero, Nat.mul_zero, Nat.zero_add, Nat.sub_zero, hc0, gb_zero_right]
    ring
  have hsplit : ∀ E : ℕ, tri k + 1 ≤ E → q ^ E = q ^ tri k * q * q ^ (E - (tri k + 1)) := by
    intro E hE
    rw [← pow_succ, ← pow_add]
    congr 1
    omega
  have hstep : ∀ j ∈ range k,
      (-1 : ℤ) ^ (k - (j + 1)) * q ^ (m * (j + 1) + tri (k - (j + 1))) * gb q (n - (j + 1)) (n - k)
          * gb q (n - r) (j + 1)
        = q ^ tri k * (q * ((-1 : ℤ) ^ (k - (j + 1))
            * q ^ (m * (j + 1) + tri (k - (j + 1)) - (tri k + 1)) * gb q (n - (j + 1)) (n - k)
            * gb q (n - r) (j + 1))) := by
    intro j hj
    have hexp := level_exponent m k j (mem_range.mp hj) hkm
    rw [hsplit _ hexp]
    ring
  rw [sum_congr rfl hstep, ← mul_sum, ← mul_sum, h0]
  have key : ∀ S : ℤ, q ^ tri k * (q * S) + q ^ tri k * ((-1) ^ k * (1 + q * c0))
      = q ^ tri k * ((-1) ^ k + q * ((-1) ^ k * c0 + S)) := by
    intro S
    ring
  exact ⟨_, key _⟩

/-- No rank level has a vanishing transform (R38): for every `k ≤ m` and `q ≥ 2`. -/
theorem level_transform_ne_zero (q : ℤ) (hq : 2 ≤ q) (m n k r : ℕ) (hkm : k ≤ m) :
    levelTransform q m n k r ≠ 0 := by
  obtain ⟨c, hc⟩ := level_transform_valuation q m n k r hkm
  rw [hc]
  have hq0 : q ≠ 0 := by omega
  refine mul_ne_zero (pow_ne_zero _ hq0) ?_
  intro h
  rcases neg_one_pow_eq_or ℤ k with h1 | h1
  · rw [h1] at h
    by_cases hc1 : c ≤ -1
    · nlinarith [mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hc1)]
    · have hc2 : 0 ≤ c := by omega
      nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ q) hc2]
  · rw [h1] at h
    by_cases hc1 : c ≤ 0
    · nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ q) (by linarith : (0 : ℤ) ≤ -c)]
    · have hc2 : 0 ≤ c - 1 := by omega
      nlinarith [mul_nonneg (sub_nonneg.mpr hq) hc2]

end Aard
