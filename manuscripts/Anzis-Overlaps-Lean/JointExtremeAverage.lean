import JointExtremeTail
import JointCases

/-!
# Averaging conditional completions over retained prefixes

Prefix and suffix are disjoint blocks of the actual random coefficients.
There is no assumption on the distribution of the retained histories.
-/

namespace Anzis.Joint

open Finset
open scoped Classical
noncomputable section

variable {K : Type*} [Field K]

/-- A history inside the degree cutoff. -/
def retained (s b : ℕ) (x : Fin (4*s-1) → K) : Prop :=
  ∀ a, -(b:ℤ) ≤ centeredDegree s x a ∧ centeredDegree s x a ≤ 3+(b:ℤ)

/-- The lower bound on the surviving fraction. -/
def retention (q : ℚ) (b : ℕ) : ℚ := 1 - 2 / ((q-1) * q^b)

/-- The coarser degrees at the eleven-pair cutoff. -/
theorem eleven_deficits [Fintype K] (s : ℕ) (x : Fin (4*s-1) → K) (h : retained s 10 x) :
    (∑ a, signedCeiling s x (2*(s+11)) a) = 22 ∧
    ∀ a, 3 ≤ signedCeiling s x (2*(s+11)) a ∧ signedCeiling s x (2*(s+11)) a ≤ 8 := by
  constructor
  · rw [signedCeiling_sum]; omega
  intro a
  have hh := h a
  unfold centeredDegree at hh
  unfold signedCeiling
  omega

theorem retained_automatic (s b : ℕ) (h : 2*s ≤ b) (x : Fin (4*s-1) → K) :
    retained s b x := by
  intro a
  have := leastDegree_le s x a
  unfold centeredDegree
  omega

variable (K : Type*) [Field K] [Fintype K]

private theorem cardSum {α : Type*} [Fintype α] (p : α → Prop) :
    (Nat.card {x // p x} : ℚ) = ∑ x, if p x then 1 else 0 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, sum_boole]

/-- The count of retained histories divided by the number of prefixes. -/
theorem retained_fraction (s b : ℕ) :
    retention (Fintype.card K) b ≤
      (Nat.card {x : Fin (4*s-1) → K // retained s b x} : ℚ) /
      (Fintype.card K : ℚ)^(4*s-1) := by
  let good := fun x : Fin (4*s-1) → K => retained s b x
  have same : (fun x : Fin (4*s-1) → K => ∃ a, centeredDegree s x a < -(b:ℤ) ∨
      3 + (b:ℤ) < centeredDegree s x a) = fun x => ¬good x := by
    funext x
    simp only [good,retained,not_forall,not_and_or,not_le]
  have hf := extreme_degree_bound K s b
  rw [same] at hf
  simp only [Nat.card_eq_fintype_card] at hf
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  have hq' : (1:ℚ) < Fintype.card K := by exact_mod_cast hq
  let q : ℚ := Fintype.card K
  let A := (Fintype.card {x // good x} : ℚ)
  let B := (Fintype.card {x // ¬good x} : ℚ)
  have h : B * (q-1) * q^b ≤ 2 * q^(4*s-1) := by
    dsimp only [B,q]
    have hfc := (Nat.cast_le (α := ℚ)).mpr hf
    push_cast [Nat.cast_sub hq.le] at hfc
    exact hfc
  have tot : A + B = q^(4*s-1) := by
    have eq := Fintype.card_congr (Equiv.sumCompl good)
    rw [Fintype.card_sum,Fintype.card_fun,Fintype.card_fin] at eq
    dsimp only [A,B,q]
    exact_mod_cast eq
  have pos : 1 < q := hq'
  have bound : B / q^(4*s-1) ≤ 2 / ((q-1) * q^b) := by
    rw [div_le_div_iff₀ (by positivity) (mul_pos (sub_pos.mpr pos) (by positivity)), ← mul_assoc]
    exact h
  rw [Nat.card_eq_fintype_card, retention]
  change 1 - 2 / ((q-1)*q^b) ≤ A / q^(4*s-1)
  have one : A / q^(4*s-1) + B / q^(4*s-1) = 1 := by
    rw [← add_div,tot,div_self (by positivity)]
  linarith

/-- The fraction of suffixes attaining full rank at a fixed actual prefix. -/
def suffixSuccess (n l : ℕ) {d : ℕ} (x : Fin d → K) : ℚ :=
  (Nat.card {y : Fin l → K // (windows n 2 (Fin.append x y)).det ≠ 0} : ℚ) /
    (Fintype.card K : ℚ)^l

theorem average_suffix (n d l : ℕ) :
    prob K n 2 (d+l) =
    (∑ x : Fin d → K, suffixSuccess K n l x) / (Fintype.card K : ℚ)^d := by
  unfold prob suffixSuccess
  rw [cardSum, ← Equiv.sum_comp (Fin.appendEquiv d l), Fintype.sum_prod_type]
  simp_rw [cardSum]
  simp only [div_eq_mul_inv, ← sum_mul, pow_add, mul_inv_rev, mul_assoc]
  try rfl

/-- Any lower estimate valid at every retained prefix can be multiplied
by the unconditional retention bound, on the original probability space. -/
theorem retained_average (n s b l : ℕ) (v : ℚ) (hv : 0 ≤ v)
    (h : ∀ x : Fin (4*s-1) → K, retained s b x → v ≤ suffixSuccess K n l x) :
    retention (Fintype.card K) b * v ≤ prob K n 2 (4*s-1+l) := by
  have step := mul_le_mul_of_nonneg_right (retained_fraction K s b) hv
  refine step.trans ?_
  rw [average_suffix,cardSum,div_mul_eq_mul_div,sum_mul]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine sum_le_sum (fun x _ => ?_)
  split
  · rename_i hx
    rw [one_mul]
    exact h x hx
  · rw [zero_mul]
    unfold suffixSuccess
    positivity

end
end Anzis.Joint
