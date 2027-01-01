import JointDual
import Mathlib.Data.Fintype.Units
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases

namespace Anzis.Joint

variable {K : Type*} [Field K]

theorem singleton_count :
    Nat.card {x : Fin 2 → K // (windows 1 2 x).det ≠ 0} =
      Nat.card K * (Nat.card K - 1) := by
  have h : ∀ x : Fin 2 → K, (windows 1 2 x).det = x 1 := by
    intro x
    rw [Matrix.det_fin_one]
    rfl
  let e : {x : Fin 2 → K // (windows 1 2 x).det ≠ 0} ≃ K × Kˣ :=
    { toFun := fun x => (x.val 0, Units.mk0 (x.val 1) (by rw [← h x.val]; exact x.property))
      invFun := fun y => ⟨(finTwoArrowEquiv K).symm (y.1, y.2.val), by
        rw [h]
        exact Units.ne_zero y.2⟩
      left_inv := fun x => Subtype.ext ((finTwoArrowEquiv K).symm_apply_apply x.val)
      right_inv := fun y => Prod.ext rfl (Units.ext rfl) }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_units]

/-- At width two, one free digit gives q(q-1) successful tapes out of q². -/
theorem width_two_count :
    Nat.card {x : Fin 2 → K // (windows 2 1 x).det ≠ 0} =
      Nat.card K * (Nat.card K - 1) :=
  (complementary_count (K := K) 0).trans singleton_count

private theorem square_det (x : Fin 3 → K) :
    (windows 2 2 x).det = x 1 * x 1 - x 0 * x 2 := by
  rw [Matrix.det_fin_two]
  rfl

/-- The singular tapes at width two and no prescription are parametrized
by a field pair. If the leading digit vanishes, the middle digit must vanish.
Otherwise the leading two digits determine the last one. -/
theorem free_two_singular :
    Nat.card {x : Fin 3 → K // (windows 2 2 x).det = 0} = Nat.card K ^ 2 := by
  classical
  let e : {x : Fin 3 → K // (windows 2 2 x).det = 0} ≃ K × K :=
    { toFun := fun x => (x.val 0, if x.val 0 = 0 then x.val 2 else x.val 1)
      invFun := fun y =>
        ⟨if y.1 = 0 then ![0, 0, y.2] else ![y.1, y.2, y.2 * y.2 / y.1], by
          rw [square_det]
          split
          · simp
          · rename_i h
            simp [mul_div_cancel₀ _ h]⟩
      left_inv := by
        intro x
        have hx := x.property
        rw [square_det, sub_eq_zero] at hx
        apply Subtype.ext
        dsimp
        by_cases h : x.val 0 = 0
        · have h1 : x.val 1 = 0 := by simpa [h] using hx
          funext i
          fin_cases i <;> simp [h, h1]
        · funext i
          fin_cases i <;> simp [h, hx, mul_div_cancel_left₀ _ h]
      right_inv := by
        intro y
        by_cases h : y.1 = 0 <;> apply Prod.ext <;> simp [h] }
  rw [Nat.card_congr e, Nat.card_prod, pow_two]

/-- With the two free digits of Theorem 1(i), the smallest even width
has exactly q³ - q² successful inputs. -/
theorem free_two_count [Finite K] :
    Nat.card {x : Fin 3 → K // (windows 2 2 x).det ≠ 0} =
      Nat.card K ^ 3 - Nat.card K ^ 2 := by
  classical
  letI := Fintype.ofFinite K
  rw [← free_two_singular (K := K)]
  simp only [Nat.card_eq_fintype_card, ne_eq]
  rw [Fintype.card_subtype_compl, Fintype.card_fun, Fintype.card_fin]

end Anzis.Joint
