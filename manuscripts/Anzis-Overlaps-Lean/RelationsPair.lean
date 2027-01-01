import RelationsLines
import Mathlib.Tactic.Linarith

/-!
# Exact compensation for two incoming rows

A simultaneous zero is counted q+1 times by the line tests. Removing its
q excess copies gives a comparison with two independent rows on *any*
quotient. This is the two-row case of the compensation in Section 6.
-/

open Finset Module
noncomputable section
namespace Anzis.Relations

open scoped Classical

/-- A rational-valued indicator. -/
def bit (P : Prop) : ℚ := if P then 1 else 0

/-- Probability on the uniform finite sample space. -/
def prob {Ω : Type*} [Fintype Ω] (P : Ω → Prop) : ℚ :=
  (∑ x, bit (P x)) / Fintype.card Ω

variable {K Ω V : Type*} [Field K]
  [AddCommGroup Ω] [Module K Ω] [AddCommGroup V] [Module K V]

/-- The second vector must avoid the span of the first. -/
def two (K : Type*) [Field K] {V : Type*} [AddCommGroup V] [Module K V] (x y : V) : Prop :=
  x ≠ 0 ∧ ∀ a : K, y - a • x ≠ 0

variable [Fintype K]

/-- Exact inclusion and exclusion, before taking the average. -/
theorem line_balance (x y : V) :
    bit (two K x y) = 1 - bit (x = 0) - (∑ a : K, bit (y - a • x = 0)) +
      (Fintype.card K : ℚ) * bit (x = 0 ∧ y = 0) := by
  by_cases hx : x = 0
  · by_cases hy : y = 0 <;> simp [two, bit, hx, hy]
  by_cases h : ∀ a : K, y - a • x ≠ 0
  · have ht : two K x y := ⟨hx,h⟩
    simp [bit, ht, hx, h]
  push_neg at h
  obtain ⟨a, ha⟩ := h
  have ht : ¬ two K x y := fun ht => ht.2 a ha
  rw [Finset.sum_eq_single_of_mem a (mem_univ _)]
  · simp [bit, ht, hx, ha]
  · intro b _ hba
    have hn : y - b • x ≠ 0 := fun e =>
      hba (smul_left_injective K hx ((sub_eq_zero.mp e).symm.trans (sub_eq_zero.mp ha)))
    simp [bit, hn]

variable [Fintype Ω] [FiniteDimensional K Ω]

/-- Probability of hitting zero under a linear map. -/
theorem zero_prob (f : Ω →ₗ[K] V) :
    prob (fun x => f x = 0) = 1 / (Fintype.card K : ℚ) ^ finrank K (LinearMap.range f) := by
  have hc : #{x | f x = 0} = Fintype.card K ^ finrank K (LinearMap.ker f) := by
    rw [← Module.card_eq_pow_finrank, ← Fintype.card_subtype]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ => LinearMap.mem_ker.symm)
  unfold prob bit
  rw [Finset.sum_boole, hc, Module.card_eq_pow_finrank (K := K) (V := Ω),
    ← f.finrank_range_add_finrank_ker, pow_add]
  push_cast
  have h : (Fintype.card K : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp
  rw [mul_comm]

theorem zero_prob_surj (f : Ω →ₗ[K] V) (h : Function.Surjective f) :
    prob (fun x => f x = 0) = 1 / (Fintype.card K : ℚ) ^ finrank K V := by
  rw [zero_prob, LinearMap.range_eq_top.mpr h, finrank_top]

theorem zero_prob_compl (f : Ω →ₗ[K] V) (h : Function.Surjective f) :
    prob (fun x => f x ≠ 0) = 1 - 1 / (Fintype.card K : ℚ) ^ finrank K V := by
  rw [← zero_prob_surj f h]
  have hbit (x : Ω) : bit (f x ≠ 0) = 1 - bit (f x = 0) := by
    by_cases hx : f x = 0 <;> simp [bit, hx]
  unfold prob
  simp_rw [hbit]
  rw [Finset.sum_sub_distrib, sub_div, sum_const, card_univ, nsmul_eq_mul, mul_one,
    div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

/-- Exact formula in terms of the joint rank. The separate line tests are
uniform, but no independence between the two vectors is assumed. -/
theorem pair_formula (A B : Ω →ₗ[K] V) (ha : Function.Surjective A)
    (hab : ∀ a : K, Function.Surjective (B - a • A)) :
    prob (fun x => two K (A x) (B x)) =
      1 - 1 / (Fintype.card K : ℚ) ^ finrank K V -
      (Fintype.card K : ℚ) * (1 / (Fintype.card K : ℚ) ^ finrank K V) +
      (Fintype.card K : ℚ) * (1 / (Fintype.card K : ℚ) ^ finrank K (LinearMap.range (A.prod B))) := by
  have ha' := zero_prob_surj A ha
  have hb' (a : K) : prob (fun x => B x - a • A x = 0) =
      1 / (Fintype.card K : ℚ)^finrank K V := zero_prob_surj _ (hab a)
  have hc := zero_prob (A.prod B)
  have he : (fun x => (A.prod B) x = 0) = fun x => A x = 0 ∧ B x = 0 := by
    funext x
    exact propext Prod.mk_eq_zero
  rw [he] at hc
  calc
    _ = 1 - prob (fun x => A x = 0) -
        (∑ a : K, prob (fun x => B x - a • A x = 0)) +
        (Fintype.card K : ℚ) * prob (fun x => A x = 0 ∧ B x = 0) := by
      unfold prob
      simp_rw [line_balance]
      rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← Finset.mul_sum, sum_const,
        card_univ, nsmul_eq_mul, mul_one, Finset.sum_comm, add_div, sub_div, sub_div,
        div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), mul_div_assoc]
      simp only [Finset.sum_div]
    _ = _ := by
      simp_rw [ha', hb', hc]
      rw [Finset.sum_const, card_univ, nsmul_eq_mul]

/-- Gain over the independent row model, written as a single joint-rank
correction. -/
theorem pair_gain (A B : Ω →ₗ[K] V) (ha : Function.Surjective A)
    (hab : ∀ a : K, Function.Surjective (B - a • A)) :
    prob (fun x => two K (A x) (B x)) -
      (1 - 1 / (Fintype.card K : ℚ) ^ finrank K V) *
      (1 - (Fintype.card K : ℚ) / (Fintype.card K : ℚ)^finrank K V) =
      (Fintype.card K : ℚ) *
      (1 / (Fintype.card K : ℚ) ^ finrank K (LinearMap.range (A.prod B)) -
        1 / (Fintype.card K : ℚ) ^ (finrank K V + finrank K V)) := by
  rw [pair_formula A B ha hab, pow_add]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

variable [FiniteDimensional K V]

theorem pair_lower (A B : Ω →ₗ[K] V) (ha : Function.Surjective A)
    (hab : ∀ a : K, Function.Surjective (B - a • A)) :
    (1 - 1 / (Fintype.card K : ℚ) ^ finrank K V) *
      (1 - (Fintype.card K : ℚ) / (Fintype.card K : ℚ)^finrank K V) ≤
      prob (fun x => two K (A x) (B x)) := by
  rw [← sub_nonneg, pair_gain A B ha hab]
  have hq : 1 ≤ (Fintype.card K : ℚ) := by exact_mod_cast (Fintype.one_lt_card (α := K)).le
  have hd := (LinearMap.range (A.prod B)).finrank_le
  rw [Module.finrank_prod] at hd
  exact mul_nonneg (by positivity) (sub_nonneg.mpr
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hq hd)))

omit [FiniteDimensional K V] in
theorem pair_strict (A B : Ω →ₗ[K] V) (ha : Function.Surjective A)
    (hab : ∀ a : K, Function.Surjective (B - a • A))
    (h : finrank K Ω < finrank K V + finrank K V) :
    (1 - 1 / (Fintype.card K : ℚ) ^ finrank K V) *
      (1 - (Fintype.card K : ℚ) / (Fintype.card K : ℚ)^finrank K V) <
      prob (fun x => two K (A x) (B x)) := by
  rw [← sub_pos, pair_gain A B ha hab]
  have hq : 1 < (Fintype.card K : ℚ) := by exact_mod_cast (Fintype.one_lt_card (α := K))
  have hd := lt_of_le_of_lt (A.prod B).finrank_range_le h
  exact mul_pos (by positivity)
    (sub_pos.mpr (one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_right₀ hq hd)))

end Anzis.Relations
