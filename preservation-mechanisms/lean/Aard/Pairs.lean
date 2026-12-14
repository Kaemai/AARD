/-
AARD mechanisms, addendum: the formal skeleton of the sign theorem for two-row sketches (R29).
The derivation is Kareem Ibrahem's; these statements are its three combinatorial steps.
Produced using Claude to execute and run the generator architecture built by Kareem Ibrahem.

* `adjacent_sum_of_line_balance`: in an incidence structure where every block has `c` points and two
  distinct blocks share at most one point, a function on blocks whose sum over the blocks through
  every point is zero is an eigenfunction of the adjacency "share a point", with eigenvalue `-c`.
* `complement_eigen`: with total sum zero, the non-adjacent blocks then give the eigenvalue `-1 - a`.
* `mean_product_of_eigen`: the sum of `(p̄ + δ U)(p̄ + δ V)` over the pairs of a regular relation of
  which `δ` is an eigenfunction.
* `cov_signs`: the final inequalities.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace Aard

open Finset

/-- **Line balance gives the eigenvalue.** `inc l U` says that the point `l` lies on the block `U`. -/
theorem adjacent_sum_of_line_balance {P L : Type*} [Fintype P] [Fintype L] [DecidableEq P]
    (inc : L → P → Prop) [DecidableRel inc] (c : ℕ)
    (hc : ∀ U : P, (univ.filter (fun l => inc l U)).card = c)
    (hmeet : ∀ U V : P, U ≠ V → (univ.filter (fun l => inc l U ∧ inc l V)).card ≤ 1)
    (δ : P → ℚ) (hbal : ∀ l : L, ∑ V ∈ univ.filter (fun V => inc l V), δ V = 0) (U : P) :
    ∑ V ∈ univ.filter (fun V => V ≠ U ∧ ∃ l, inc l U ∧ inc l V), δ V = -(c : ℚ) * δ U := by
  classical
  have hA : ∑ l ∈ univ.filter (fun l => inc l U), ∑ V ∈ univ.filter (fun V => inc l V), δ V = 0 :=
    Finset.sum_eq_zero (fun l _ => hbal l)
  have hB : ∑ l ∈ univ.filter (fun l => inc l U), ∑ V ∈ univ.filter (fun V => inc l V), δ V
      = ∑ V, ((univ.filter (fun l => inc l U ∧ inc l V)).card : ℚ) * δ V := by
    rw [Finset.sum_comm' (s' := fun V => univ.filter (fun l => inc l U ∧ inc l V)) (t' := univ)]
    · refine Finset.sum_congr rfl (fun V _ => ?_)
      rw [Finset.sum_const, nsmul_eq_mul]
    · intro l V
      simp
  have hterm : ∀ V : P, ((univ.filter (fun l => inc l U ∧ inc l V)).card : ℚ) * δ V
      = (if V = U then (c : ℚ) * δ V else 0)
        + (if V ≠ U ∧ ∃ l, inc l U ∧ inc l V then δ V else 0) := by
    intro V
    by_cases hV : V = U
    · subst hV
      have hself : (univ.filter (fun l => inc l V ∧ inc l V)) = univ.filter (fun l => inc l V) := by
        simp only [and_self]
      rw [hself, hc V]
      simp
    · have hle := hmeet U V (Ne.symm hV)
      by_cases hex : ∃ l, inc l U ∧ inc l V
      · obtain ⟨l, hl⟩ := hex
        have hpos : 0 < (univ.filter (fun l => inc l U ∧ inc l V)).card :=
          Finset.card_pos.mpr ⟨l, by simp [hl]⟩
        have h1 : (univ.filter (fun l => inc l U ∧ inc l V)).card = 1 := by omega
        have hex' : ∃ l, inc l U ∧ inc l V := ⟨l, hl⟩
        rw [h1]
        simp [hV, hex']
      · have h0 : (univ.filter (fun l => inc l U ∧ inc l V)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro l _ hl
          exact hex ⟨l, hl⟩
        rw [h0]
        simp [hV, hex]
  rw [hB] at hA
  have hC : ∑ V, ((univ.filter (fun l => inc l U ∧ inc l V)).card : ℚ) * δ V
      = (c : ℚ) * δ U + ∑ V ∈ univ.filter (fun V => V ≠ U ∧ ∃ l, inc l U ∧ inc l V), δ V := by
    rw [Finset.sum_congr rfl (fun V _ => hterm V), Finset.sum_add_distrib, Finset.sum_ite_eq',
      ← Finset.sum_filter]
    simp
  rw [hC] at hA
  linarith

/-- **The complement.** If `δ` sums to zero and is an eigenfunction for the neighbours of `U` with
eigenvalue `a`, the remaining blocks give `-1 - a`. -/
theorem complement_eigen {P : Type*} [Fintype P] [DecidableEq P] (adj : P → P → Prop)
    [DecidableRel adj] (δ : P → ℚ) (a : ℚ) (hsum : ∑ V, δ V = 0) (U : P)
    (h1 : ∑ V ∈ univ.filter (fun V => V ≠ U ∧ adj U V), δ V = a * δ U) :
    ∑ V ∈ univ.filter (fun V => V ≠ U ∧ ¬ adj U V), δ V = (-1 - a) * δ U := by
  have hsplit : ∀ V : P, δ V = (if V = U then δ V else 0)
      + (if V ≠ U ∧ adj U V then δ V else 0) + (if V ≠ U ∧ ¬ adj U V then δ V else 0) := by
    intro V
    by_cases hV : V = U
    · simp [hV]
    · by_cases ha : adj U V <;> simp [hV, ha]
  have h : ∑ V, δ V = δ U + ∑ V ∈ univ.filter (fun V => V ≠ U ∧ adj U V), δ V
      + ∑ V ∈ univ.filter (fun V => V ≠ U ∧ ¬ adj U V), δ V := by
    have hU : δ U = ∑ V, (if V = U then δ V else 0) := by simp
    rw [Finset.sum_filter, Finset.sum_filter, hU, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun V _ => hsplit V)
  linarith

/-- **The quadratic identity.** `N U` is the set of blocks at a fixed distance from `U`. -/
theorem mean_product_of_eigen {P : Type*} [Fintype P] (N : P → Finset P) (d : ℕ) (lam pbar : ℚ)
    (δ : P → ℚ) (hd : ∀ U, (N U).card = d) (hsum : ∑ U, δ U = 0)
    (heig : ∀ U, ∑ V ∈ N U, δ V = lam * δ U) :
    ∑ U, ∑ V ∈ N U, (pbar + δ U) * (pbar + δ V)
      = (Fintype.card P : ℚ) * d * pbar ^ 2 + lam * ∑ U, δ U ^ 2 := by
  have inner : ∀ U, ∑ V ∈ N U, (pbar + δ U) * (pbar + δ V)
      = (d : ℚ) * pbar ^ 2 + (lam * pbar + d * pbar) * δ U + lam * δ U ^ 2 := by
    intro U
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, heig U, hd U, nsmul_eq_mul]
    ring
  rw [Finset.sum_congr rfl (fun U _ => inner U), Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_const, ← Finset.mul_sum, ← Finset.mul_sum, hsum, Finset.card_univ, nsmul_eq_mul]
  ring

/-- **Signs.** With the mean strictly between the two conditional probabilities, the mean covariance
is positive at distance 1 and negative at distance 2. -/
theorem cov_signs (p phi1 phi2 v q d1 d2 : ℚ) (hp : 0 < p) (h1 : p < phi1) (h2 : phi2 < p)
    (hv : 0 ≤ v) (hq : 0 < q) (hd1 : 0 < d1) (hd2 : 0 < d2) :
    0 < p * (phi1 - p) + (q + 1) * v / d1 ∧ p * (phi2 - p) - q * v / d2 < 0 := by
  constructor
  · have a1 : 0 ≤ (q + 1) * v / d1 := div_nonneg (mul_nonneg (by linarith) hv) hd1.le
    have a2 : 0 < p * (phi1 - p) := mul_pos hp (by linarith)
    linarith
  · have a1 : 0 ≤ q * v / d2 := div_nonneg (mul_nonneg hq.le hv) hd2.le
    have a2 : p * (phi2 - p) < 0 := mul_neg_of_pos_of_neg hp (by linarith)
    linarith

end Aard
