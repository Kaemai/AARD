import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Fixed-trace pivot counts for repeated pairs

Work in the common coordinates of the last part of Section 4. The ordered
active lines have representatives e₁,e₂. The first passive direction is e₁
when 'same' is true, and e₂ otherwise. The second is the complementary
coordinate. Three independent field elements parameterize the trace fiber.
-/

noncomputable section
namespace Anzis.Joint
open Finset
open scoped Classical

variable {K : Type*} [Field K]

/-- A chart of the entire trace fiber, including its singular matrices. -/
def pivotChart (d : K) : (K × K × K) ≃
    {Z : Matrix (Fin 2) (Fin 2) K // Z.trace = d} where
  toFun x := ⟨!![x.1,x.2.1;x.2.2,d-x.1], by simp [Matrix.trace_fin_two_of]⟩
  invFun Z := (Z.1 0 0, Z.1 0 1, Z.1 1 0)
  left_inv _ := rfl
  right_inv Z := by
    have h : d - Z.1 0 0 = Z.1 1 1 := by
      have hZ := Z.2
      rw [Matrix.trace_fin_two] at hZ
      exact sub_eq_of_eq_add' hZ.symm
    apply Subtype.ext
    change !![Z.1 0 0, Z.1 0 1; Z.1 1 0, d-Z.1 0 0] = Z.1
    rw [h]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl

variable [Fintype K]

/-- Uniform average over the three free entries in the matrix
[[a,b],[c,d-a]]. -/
def pivotMean (F : K → K → K → ℚ) : ℚ :=
  (∑ a, ∑ b, ∑ c, F a b c) / (Fintype.card K : ℚ)^3

/-- Uniformity in the coordinates is exactly uniformity on the fiber. -/
theorem pivotMean_chart (d : K) (g : Matrix (Fin 2) (Fin 2) K → ℚ) :
    pivotMean (fun a b c => g !![a,b;c,d-a]) =
    (∑ Z : {M : Matrix (Fin 2) (Fin 2) K // M.trace = d}, g Z.1) /
      (Fintype.card K : ℚ)^3 := by
  unfold pivotMean
  rw [← Equiv.sum_comp (pivotChart d) (fun Z => g Z.1), Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  rfl

def pivotTick (P : Prop) : ℚ := if P then 1 else 0

private theorem order_ne (K : Type*) [Field K] [Fintype K] : (Fintype.card K : ℚ) ≠ 0 := by
  exact_mod_cast Fintype.card_ne_zero

theorem pivotMean_const (K : Type*) [Field K] [Fintype K] (x : ℚ) :
    pivotMean (fun (_ _ _ : K) => x) = x := by
  have h := order_ne K
  simp only [pivotMean, sum_const, card_univ, nsmul_eq_mul]
  field_simp
  ring

omit [Field K] in
theorem pivotMean_add (f g : K → K → K → ℚ) :
    pivotMean (fun a b c => f a b c + g a b c) = pivotMean f + pivotMean g := by
  simp only [pivotMean, sum_add_distrib, add_div]

omit [Field K] in
theorem pivotMean_mul (f : K → K → K → ℚ) (x : ℚ) :
    pivotMean (fun a b c => f a b c * x) = pivotMean f * x := by
  simp only [pivotMean, ← sum_mul, div_mul_eq_mul_div]

/-- A₁ lies on the first passive line, including a zero discrepancy. -/
def pivotAligned (same : Bool) (a c : K) : Prop := if same then c = 0 else a = 0

/-- The whole image lies in the first passive line. -/
def pivotImage (same : Bool) (d a b c : K) : Prop :=
  pivotAligned same a c ∧ pivotAligned same b (d-a)

/-- The first active column has zero discrepancy. -/
def pivotKilled (a c : K) : Prop := a = 0 ∧ c = 0

theorem pivotMean_aligned (K : Type*) [Field K] [Fintype K] (same : Bool) :
    pivotMean (fun (a _ c : K) => pivotTick (pivotAligned same a c)) =
      (Fintype.card K : ℚ)⁻¹ := by
  have h := order_ne K
  cases same <;> simp [pivotMean, pivotTick, pivotAligned] <;> field_simp <;> ring

theorem pivotMean_killed (K : Type*) [Field K] [Fintype K] :
    pivotMean (fun (a _ c : K) => pivotTick (pivotKilled a c)) =
      ((Fintype.card K : ℚ)⁻¹)^2 := by
  have h := order_ne K
  have e (a c : K) : pivotTick (pivotKilled a c) = if c = 0 then pivotTick (a = 0) else 0 := by
    by_cases h : c = 0 <;> simp [h, pivotTick, pivotKilled]
  simp only [pivotMean, e, sum_ite_eq', mem_univ, if_true, sum_const, card_univ, nsmul_eq_mul]
  simp [pivotTick]
  field_simp
  ring

theorem pivotMean_image (same : Bool) (d : K) :
    pivotMean (fun a b c => pivotTick (pivotImage same d a b c)) =
      ((Fintype.card K : ℚ)⁻¹)^2 := by
  have h := order_ne K
  cases same <;> simp [pivotMean, pivotTick, pivotImage, pivotAligned, sub_eq_zero, ite_and] <;>
    field_simp <;> ring

theorem pivotMean_meet (same : Bool) (d : K) :
    pivotMean (fun a b c => pivotTick (pivotKilled a c ∧ pivotImage same d a b c)) =
      (if same then ((Fintype.card K : ℚ)⁻¹)^2 * pivotTick (d = 0)
       else ((Fintype.card K : ℚ)⁻¹)^3) := by
  have h := order_ne K
  cases same <;> by_cases hd : d = 0 <;> simp [pivotMean, pivotTick, pivotKilled, pivotImage, pivotAligned,
    sub_eq_zero, ite_and, hd]
  field_simp
  ring

theorem pivotMean_zero (d : K) :
    pivotMean (fun a b c => pivotTick (a = 0 ∧ c = 0 ∧ b = 0 ∧ d-a = 0)) =
      ((Fintype.card K : ℚ)⁻¹)^3 * pivotTick (d = 0) := by
  have h := order_ne K
  simp [pivotMean, pivotTick, sub_eq_zero, ite_and]
  field_simp


private theorem singular_sum (a d : K) :
    (∑ b : K, ∑ c : K, pivotTick (a*(d-a)-b*c = 0)) =
      (Fintype.card K : ℚ) + ((Fintype.card K : ℚ) * pivotTick (a*(d-a) = 0) - 1) := by
  have hc (b : K) : (∑ c : K, pivotTick (a*(d-a)-b*c = 0)) =
      1 + if b = 0 then (Fintype.card K : ℚ) * pivotTick (a*(d-a) = 0) - 1 else 0 := by
    by_cases h : b = 0
    · subst b
      simp
    · have e (c : K) : a*(d-a)-b*c = 0 ↔ c = a*(d-a)/b := by
        rw [sub_eq_zero, eq_div_iff h, mul_comm c b, eq_comm]
      simp [pivotTick, e, h]
  simp only [hc, sum_add_distrib]
  simp

theorem pivotMean_singular (d : K) :
    pivotMean (fun a b c => pivotTick (a*(d-a)-b*c = 0)) =
        (Fintype.card K : ℚ)⁻¹ + ((Fintype.card K : ℚ)⁻¹)^2 -
        ((Fintype.card K : ℚ)⁻¹)^2 * pivotTick (d = 0) := by
  have h := order_ne K
  have e (a : K) : pivotTick (a*(d-a) = 0) =
      pivotTick (a = 0) + pivotTick (a = d) - pivotTick (a = 0) * pivotTick (d = 0) := by
    by_cases ha : a = 0
    · subst a
      simp [pivotTick, eq_comm (a := (0:K))]
    · simp [pivotTick, ha, sub_eq_zero, eq_comm (a := d)]
  simp only [pivotMean, singular_sum, e, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum]
  by_cases hd : d = 0 <;> simp [pivotTick, hd] <;> field_simp <;> ring

/-- Orders of discrepancies, maintaining the internal order within each type. -/
inductive PivotOrder where
  | AAPP | APAP | APPA | PAAP | PAPA | PPAA

/-- A mixed pair has active index followed by passive index. -/
inductive PivotPair where
  | AA | AP11 | AP12 | AP21 | AP22 | PP
  deriving DecidableEq

open PivotPair PivotOrder

/-- Scan candidate pairs in lexicographic order of positions. A mixed
pair is independent exactly when the relevant active column is outside
the chosen coordinate line. The passive pair is always independent.
Pairs later than the passive pair do not need to be tested. -/
def greedyPivot (o : PivotOrder) (same : Bool) (d a b c : K) : PivotPair :=
  let AAok := a*(d-a)-b*c ≠ 0
  let A1P1 := ¬ pivotAligned same a c
  let A1P2 := ¬ pivotAligned (!same) a c
  let A2P1 := ¬ pivotAligned same b (d-a)
  let A2P2 := ¬ pivotAligned (!same) b (d-a)
  match o with
  | AAPP => if AAok then AA else if A1P1 then AP11 else if A1P2 then AP12
            else if A2P1 then AP21 else if A2P2 then AP22 else PP
  | APAP => if A1P1 then AP11 else if AAok then AA else if A1P2 then AP12
            else if A2P1 then AP21 else PP
  | APPA => if A1P1 then AP11 else if A1P2 then AP12 else if AAok then AA else PP
  | PAAP => if A1P1 then AP11 else if A2P1 then AP21 else PP
  | PAPA => if A1P1 then AP11 else PP
  | PPAA => PP

/-- Section 5 transition table, applied to any rational continuation value. -/
def pivotTable (o : PivotOrder) (same : Bool) (d : K) (F : PivotPair → ℚ) : ℚ :=
  let t := (Fintype.card K : ℚ)⁻¹
  let p := 1-t-t^2 + t^2*pivotTick (d = 0)
  let z := t^3 * pivotTick (d = 0)
  let e := if same then (t^2-t^3) * pivotTick (d = 0) else t^3 * pivotTick (d ≠ 0)
  let f := t^2-e-z
  match o with
  | AAPP => p*F AA + (1-p-t^2-f)*F AP11 + f*F AP12 + f*F AP21 + e*F AP22 + z*F PP
  | APAP => (t-t^2-f)*F AA + (1-t)*F AP11 + f*F AP12 + f*F AP21 + (e+z)*F PP
  | APPA => (1-t)*F AP11 + (t-t^2)*F AP12 + t^2*F PP
  | PAAP => (1-t)*F AP11 + (t-t^2)*F AP21 + t^2*F PP
  | PAPA => (1-t)*F AP11 + t*F PP
  | PPAA => F PP


end Anzis.Joint
