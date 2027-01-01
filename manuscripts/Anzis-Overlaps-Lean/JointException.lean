import JointMoment

/-! Uniform error estimate for replacing the stack corank by the
intersection dimension. The result is given with denominators cleared. -/

namespace Anzis.Joint

open Finset Module
open scoped Classical

variable {K : Type*} [Field K]

def mismatched (r : ℕ) (x : Fin (4*r-1) → K) : Prop :=
  2*r - (windows (2*r) 2 x).rank ≠
    finrank K (firstSpace r x ⊓ secondSpace r x : Submodule K (Fin (2*r) → K))

private theorem point_bound (r : ℕ) (x : Fin (4*r-1) → K) (q : ℕ) (hq : 1 < q) :
    2 + (if mismatched r x then q-1 else 0) ≤
      q ^ (r-(tests r x 0).rank) + q ^ (r-(tests r x 1).rank) := by
  have lower (a : ℕ) : 1 ≤ q ^ (r-a) := Nat.one_le_pow _ _ (by omega)
  have sharp (a : ℕ) (h : a < r) : q ≤ q ^ (r-a) := by
    simpa only [pow_one] using
      (Nat.pow_le_pow_right (by omega : 0 < q) (by omega : 1 ≤ r-a))
  have := lower (tests r x 0).rank
  have := lower (tests r x 1).rank
  split
  · rename_i h
    rcases (corank_exception r x).mp h with h | h
    · have := sharp _ h
      omega
    · have := sharp _ h
      omega
  · omega

/-- In raw input counts the marginal error is at most the sum of the
two expected counts of nonzero relations, divided by q-1. -/
theorem mismatch_bound (K : Type*) [Field K] [Fintype K] (r : ℕ) :
    Nat.card {x : Fin (4*r-1) → K // mismatched r x} * (Nat.card K - 1) ≤
    2 * (Nat.card K ^ r - Nat.card K ^ (r/2)) * Nat.card K ^ (4*r-1-2*r) := by
  have hq : 1 < Nat.card K := by rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  have h := sum_le_sum (s := univ) (fun (x : Fin (4*r-1) → K) _ =>
    point_bound r x _ hq)
  rw [sum_add_distrib, sum_add_distrib, marginal_moment K r 0 (by decide),
    marginal_moment K r 1 (by decide), ← sum_filter, sum_const, sum_const, card_univ,
    smul_eq_mul, smul_eq_mul, ← Fintype.card_subtype,
    ← Nat.card_eq_fintype_card (α := {x : Fin (4*r-1) → K // mismatched r x}),
    Fintype.card_fun, Fintype.card_fin, ← Nat.card_eq_fintype_card] at h
  rw [Nat.mul_assoc]
  omega

end Anzis.Joint
