import Mathlib.Data.Matrix.Rank
import Mathlib.FieldTheory.Finiteness
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite uniform averages, triangular tests and the prescribed window model.
The tape contains all positions through the end of the new window. Positions
below the prescription are overwritten, so the ignored digits give the same
multiplicity to every allowed input. -/

noncomputable section
open scoped Classical
open Finset Matrix
namespace Anzis.Weighted

def bit (P : Prop) : ℚ := if P then 1 else 0
@[simp] lemma bit_true {P : Prop} (h : P) : bit P = 1 := if_pos h
@[simp] lemma bit_false {P : Prop} (h : ¬ P) : bit P = 0 := if_neg h
lemma bit_nonneg (P : Prop) : 0 ≤ bit P := by unfold bit; split <;> norm_num
lemma bit_le (P : Prop) : bit P ≤ 1 := by unfold bit; split <;> norm_num
lemma bit_and (P Q : Prop) : bit (P ∧ Q) = bit P * bit Q := by
  by_cases h : P <;> simp [h]

def avg {α : Type} [Fintype α] (g : α → ℚ) : ℚ :=
  (∑ x, g x) / Fintype.card α

section Average
variable {α β : Type} [Fintype α] (f g : α → ℚ)
lemma avg_add : avg (fun x => f x + g x) = avg f + avg g := by
  simp only [avg, Finset.sum_add_distrib, add_div]
lemma avg_sub : avg (fun x => f x - g x) = avg f - avg g := by
  simp only [avg, Finset.sum_sub_distrib, sub_div]
lemma avg_smul (c : ℚ) : avg (fun x => c * f x) = c * avg f := by
  simp only [avg, ← mul_sum, mul_div_assoc]
lemma avg_const [Nonempty α] (c : ℚ) : avg (fun _ : α => c) = c := by
  have hn : (Fintype.card α : ℚ) ≠ 0 := by positivity
  simp only [avg, Finset.sum_const, card_univ, nsmul_eq_mul]
  field_simp
lemma avg_mono (h : ∀ x, f x ≤ g x) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum fun a _ => h a) (by positivity)
lemma avg_nonneg (h : ∀ x, 0 ≤ f x) : 0 ≤ avg f :=
  div_nonneg (sum_nonneg fun a _ => h a) (by positivity)
lemma sum_avg (s : Finset β) (A : β → α → ℚ) :
    ∑ i ∈ s, avg (A i) = avg (fun x => ∑ i ∈ s, A i x) := by
  simp only [avg, div_eq_mul_inv, ← Finset.sum_mul]
  rw [sum_comm]
lemma avg_congr (h : ∀ x, f x = g x) : avg f = avg g := congrArg avg (funext h)
end Average

variable {K : Type} [Field K]
abbrev Tape (K : Type) (n : ℕ) := Fin n → K
variable {n : ℕ}

def read (p : ℕ) (x : Tape K n) (i : ℕ) : K :=
  if i + 1 < p then 0 else if i + 1 = p then 1
  else if h : i < n then x ⟨i,h⟩ else 0

def rows (S : Finset ℕ) (k p : ℕ) (x : Tape K n) : Matrix (↥S) (Fin k) K :=
  fun i j => read p x (i.val + j.val)

def lastRow (k p y : ℕ) (x : Tape K n) : Fin k → K :=
  fun j => read p x (y + j.val)

def bump (j : ℕ) (a : K) : Tape K n := fun i => if i.val = j then a else 0

lemma read_bump_of_ne (p i j : ℕ) (x : Tape K n) (a : K) (h : i ≠ j) :
    read p (x + bump j a) i = read p x i := by
  simp [read, Pi.add_apply, bump, h]

lemma read_bump {p j : ℕ} (x : Tape K n) (a : K) (hp : p ≤ j) (hj : j < n) :
    read p (x + bump j a) j = read p x j + a := by
  simp [read, Pi.add_apply, bump, hj, show ¬j+1 < p by omega, show j+1 ≠ p by omega]

variable [Fintype K]
def order (K : Type) [Fintype K] : ℚ := Fintype.card K
lemma one_lt_order (K : Type) [Field K] [Fintype K] : 1 < order K := by
  unfold order
  exact_mod_cast Fintype.one_lt_card (α := K)
lemma order_pos (K : Type) [Field K] [Fintype K] : 0 < order K :=
  lt_trans zero_lt_one (one_lt_order K)

/-- The digit at the pivot enters the tested output with unit slope.
Weights may depend arbitrarily on the other digits. -/
lemma uniform_test (L : Tape K n → K) (g : Tape K n → ℚ)
    (T : K → Tape K n)
    (hL : ∀ x a, L (x + T a) = L x + a)
    (hg : ∀ x a, g (x + T a) = g x) :
    order K * avg (fun x => g x * bit (L x = 0)) = avg g := by
  let f := fun x => g x * bit (L x = 0)
  have h (a : K) : (∑ x, f x) = ∑ x, g x * bit (a = -L x) := by
    rw [← Equiv.sum_comp (Equiv.addRight (T a)) f]
    apply sum_congr rfl
    intro x _
    change g (x + T a) * bit (L (x + T a) = 0) = _
    rw [hL, hg, add_eq_zero_iff_neg_eq, show (-L x = a) ↔ a = -L x from eq_comm]
  have e : order K * (∑ x, f x) = ∑ x, g x := by
    calc
      _ = ∑ _ : K, ∑ x, f x := by simp [order]
      _ = ∑ a : K, ∑ x, g x * bit (a = -L x) := sum_congr rfl fun a _ => h a
      _ = _ := by
        rw [sum_comm]
        simp [bit, ← Finset.mul_sum]
  exact (mul_div_assoc _ _ _).symm.trans (congrArg (fun z : ℚ => z / Fintype.card (Tape K n)) e)

/-- Exact joint cost of triangular zero tests with distinct fresh pivots. -/
lemma triangular (s : Finset ℕ) (L : ℕ → Tape K n → K)
    (T : ℕ → K → Tape K n)
    (hL : ∀ i ∈ s, ∀ x a, L i (x + T i a) = L i x + a)
    (hpre : ∀ i ∈ s, ∀ j ∈ s, j < i → ∀ x a, L j (x + T i a) = L j x) :
    avg (fun x => bit (∀ i ∈ s, L i x = 0)) = (order K)⁻¹ ^ s.card := by
  induction s using Finset.induction_on_max with
  | h0 => simp [avg_const]
  | step i s hlt ih =>
    have hnot : i ∉ s := fun hi => lt_irrefl _ (hlt i hi)
    have h0 := ih (fun j hj => hL j (mem_insert_of_mem hj))
      (fun j hj l hl => hpre j (mem_insert_of_mem hj) l (mem_insert_of_mem hl))
    have hx := uniform_test (L i) (fun x => bit (∀ j ∈ s, L j x = 0)) (T i)
      (hL i (mem_insert_self ..)) (by
        intro x a
        apply congrArg bit
        exact propext (forall_congr' fun j => forall_congr' fun hj =>
          by rw [hpre i (mem_insert_self ..) j (mem_insert_of_mem hj) (hlt j hj)]))
    rw [card_insert_of_not_mem hnot, pow_succ', ← h0, ← hx]
    rw [inv_mul_cancel_left₀ (order_pos K).ne']
    apply avg_congr
    intro x
    rw [Finset.forall_mem_insert, bit_and, mul_comm]

end Anzis.Weighted
