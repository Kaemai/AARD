import JointDual
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Initial lengths of the repeated-pair experiment

These counts use all inputs in the actual window model, without assumptions
on the transition probabilities or on the characteristic of the field.
-/

noncomputable section
open Matrix
open scoped Classical
namespace Anzis.Joint

/-- Probability for the first n paired starts, with b free entries in
the first row and d independent positive coefficients. -/
def prob (K : Type*) [Field K] [Fintype K] (n b d : ℕ) : ℚ :=
  (Nat.card {x : Fin d → K // (windows n b x).det ≠ 0} : ℚ) /
    (Fintype.card K : ℚ)^d

/-- Independent square benchmark, indexed by size. -/
def B (q : ℚ) : ℕ → ℚ
  | 0 => 1
  | n+1 => B q n * (1 - 1 / q^(n+1))

theorem B_pos (q : ℚ) (hq : 1 < q) (n : ℕ) : 0 < B q n := by
  induction n with
  | zero => exact zero_lt_one
  | succ n ih =>
    have hp : 0 < q := by linarith
    rw [B]
    have hpow := one_lt_pow₀ hq (Nat.succ_ne_zero n)
    exact mul_pos ih (sub_pos.mpr ((div_lt_one (by positivity)).mpr hpow))

theorem B_step (q : ℚ) (hq : 1 < q) (n : ℕ) : B q (n+1) < B q n := by
  have hp : 0 < q := by linarith
  rw [B]
  exact mul_lt_of_lt_one_right (B_pos _ hq _) (sub_lt_self _ (by positivity))

variable (K : Type*) [Field K] [Fintype K]

/-- Exact equality of the probabilities at complementary prescriptions. -/
theorem prob_complementary (r : ℕ) :
    prob K (2*r+2) 1 (4*r+2) = prob K (2*r+1) 2 (4*r+2) := by
  unfold prob
  rw [complementary_count]

private def goodPair : {M : Matrix (Fin 2) (Fin 2) K // M.det ≠ 0} ≃
    GL (Fin 2) K where
  toFun m := GeneralLinearGroup.mk'' m.val (isUnit_iff_ne_zero.mpr m.property)
  invFun u := ⟨u.val, ((isUnit_iff_isUnit_det _).mp u.isUnit).ne_zero⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Units.ext rfl

/-- At width three, eliminate with the prescribed unit. The remaining
two by two matrix is uniform and two coefficients are unused. -/
private def eliminate : (Fin 6 → K) ≃ Matrix (Fin 2) (Fin 2) K × (K × K) where
  toFun x :=
    (!![x 2 - x 1 * x 0, x 1 - x 0 * x 0; x 5 - x 1 * x 3, x 4 - x 0 * x 3],x 0,x 3)
  invFun t :=
    let a := t.2.1
    let b := t.1 0 1 + a * a
    let d := t.2.2
    ![a,b,t.1 0 0 + b*a,d,t.1 1 1 + a*d,t.1 1 0 + b*d]
  left_inv x := by funext i; fin_cases i <;> simp
  right_inv t := by
    rcases t with ⟨M,a,d⟩
    apply Prod.ext
    · ext i j
      fin_cases i <;> fin_cases j <;> simp
    · rfl

/-- Exact count at width three, with no condition on the field characteristic. -/
theorem three_count :
    Nat.card {x : Fin 6 → K // (windows 3 2 x).det ≠ 0} =
      ((Fintype.card K)^2 - 1) * ((Fintype.card K)^2 - Fintype.card K) *
        (Fintype.card K * Fintype.card K) := by
  have h (x : Fin 6 → K) : (windows 3 2 x).det ≠ 0 ↔ ((eliminate K x).1).det ≠ 0 := by
    have eq : (windows 3 2 x).det = ((eliminate K x).1).det := by
      rw [det_fin_three, det_fin_two]
      change x 1 * x 1 * x 3 - x 1 * x 0 * x 4 - x 0 * x 2 * x 3 +
        x 0 * x 0 * x 5 + 1 * x 2 * x 4 - 1 * x 1 * x 5 =
        (x 2 - x 1 * x 0) * (x 4 - x 0 * x 3) - (x 1 - x 0 * x 0) * (x 5 - x 1 * x 3)
      ring
    rw [eq]
  let map := Equiv.subtypeEquiv (p := fun x => (windows 3 2 x).det ≠ 0)
    (q := fun t => t.1.det ≠ 0) (eliminate K) h
  rw [Nat.card_congr (map.trans (Equiv.prodSubtypeFstEquivSubtypeProd (p := fun M : Matrix (Fin 2) (Fin 2) K => M.det ≠ 0) (β := K × K))),
    Nat.card_prod, Nat.card_congr (goodPair K), Matrix.card_GL_field, Fin.prod_univ_two,
    Nat.card_prod, Nat.card_eq_fintype_card]
  simp

theorem three_exact : prob K 3 2 6 = B (Fintype.card K) 2 := by
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  have hq2 : Fintype.card K ≤ Fintype.card K ^ 2 := by nlinarith
  have h1 : 1 ≤ Fintype.card K ^ 2 := by omega
  unfold prob
  rw [three_count, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h1,
    Nat.cast_sub hq2, Nat.cast_pow, Nat.cast_one]
  have hne : (Fintype.card K : ℚ) ≠ 0 := by positivity
  simp only [B, one_mul, pow_one]
  field_simp
  ring

theorem four_exact : prob K 4 1 6 = B (Fintype.card K) 2 :=
  (prob_complementary K 1).trans (three_exact K)

end Anzis.Joint
