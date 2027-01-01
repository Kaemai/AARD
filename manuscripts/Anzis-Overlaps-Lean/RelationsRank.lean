import RelationsCharacters
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Counts and dimensions for the polynomial test spaces

All formulas use the field cardinality and natural-number counts.
The free count identifies the exponent as the dimension of the product
space. The prescribed count detects inconsistency by the impulse
functional on the projected multiplication kernel.
-/

open Polynomial Finset Module
noncomputable section

namespace Anzis.Relations

variable {K : Type*} [Field K] {m r n L : ℕ}

/-- The image consists precisely of polynomial combinations of the tested
rows with arbitrary column factors of width n. -/
def productMap (s : Fin m → ℕ) (U : Fin r → Fin m → K) (n : ℕ) :
    (Fin r × Fin n → K) →ₗ[K] K[X] where
  toFun := output s U
  map_add' a b := by
    ext k
    simp only [coeff_add, output_coeff, Pi.add_apply, add_mul]
    simp_rw [ite_add_zero, Finset.sum_add_distrib]
  map_smul' c v := by
    ext k
    simp only [RingHom.id_apply, coeff_smul, smul_eq_mul, output_coeff, Pi.smul_apply,
      Finset.mul_sum, mul_ite, mul_zero, mul_assoc]

/-- Ignore all output positions below p, the coordinates with prescribed digits. -/
def projectedMap (s : Fin m → ℕ) (U : Fin r → Fin m → K) (p n L : ℕ) :
    (Fin r × Fin n → K) →ₗ[K] (Fin L → K) where
  toFun v := high p (productMap s U n v)
  map_add' a b := by
    funext k
    simp only [high, map_add, coeff_add, Pi.add_apply]
    split <;> simp
  map_smul' c a := by
    funext k
    simp only [high, map_smul, coeff_smul, Pi.smul_apply, RingHom.id_apply]
    split <;> simp

variable [Fintype K] [DecidableEq K]

omit [DecidableEq K] in
private lemma char_ne_zero :
    AddChar.FiniteField.primitiveChar_to_Complex K ≠ 0 := by
  have h := AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive K one_ne_zero
  rw [AddChar.mulShift_one] at h
  exact h

/-- Exact value without a chosen character. A tensor contributes one if its
polynomial product is zero, regardless of the overlap pattern. -/
theorem free_count (s : Fin m → ℕ) (hL : ∀ i, s i + n ≤ L) (U : Fin r → Fin m → K) :
    countTests s hL U 0 * Fintype.card K ^ (r*n) =
      Fintype.card K ^ L * countKer s U n :=
  free_count_of_char _ char_ne_zero s hL U

/-- The number of relations is exactly the field size to the nullity power. -/
theorem relations_by_nullity (s : Fin m → ℕ) (U : Fin r → Fin m → K) (n : ℕ) :
    countKer s U n = Fintype.card K ^ finrank K (LinearMap.ker (productMap s U n)) := by
  classical
  let M := productMap s U n
  change #{v | M v = 0} = _
  rw [← Module.card_eq_pow_finrank]
  rw [← Fintype.card_subtype]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ => LinearMap.mem_ker.symm)

/-- Section 2.1, probability q to the negative dimension of the product
space. The equality is cleared of denominators. -/
theorem free_by_rank (s : Fin m → ℕ) (hL : ∀ i, s i + n ≤ L)
    (U : Fin r → Fin m → K) :
    countTests s hL U 0 * Fintype.card K ^ finrank K (LinearMap.range (productMap s U n)) =
      Fintype.card K ^ L := by
  have h := free_count s hL U
  have hdim := (productMap s U n).finrank_range_add_finrank_ker
  rw [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hdim
  rw [relations_by_nullity, ← hdim, pow_add, ← mul_assoc] at h
  exact Nat.eq_of_mul_eq_mul_right (pow_pos Fintype.card_pos _) h

/-- The impulse obstruction vanishes on every relation surviving projection. -/
def Compatible (s : Fin m → ℕ) (U : Fin r → Fin m → K) (n p : ℕ) : Prop :=
  ∀ v : Fin r × Fin n → K, (∀ k : ℕ, p ≤ k → (output s U v).coeff k = 0) →
    impulse p (output s U v) = 0

omit [Fintype K] [DecidableEq K] in
theorem compatible_of_solution (s : Fin m → ℕ) (hL : ∀ i, s i + n ≤ L)
    (U : Fin r → Fin m → K) (p : ℕ) (hp : p ≤ L)
    (x : Fin L → K) (hx : test s hL U p x = 0) : Compatible s U n p := by
  intro v hv
  have he := pairing s hL U p x v
  rw [split_tape p hp, (high_eq_zero_iff s hL U v p).mpr hv, hx] at he
  simpa using he.symm

/-- Prescribed case of the dimension formula, conditional only on consistency
of the fixed part with the full multiplication kernel after projection. -/
theorem prescribed_by_rank (s : Fin m → ℕ) (hL : ∀ i, s i + n ≤ L)
    (U : Fin r → Fin m → K) (p : ℕ) (hp : p ≤ L) (hc : Compatible s U n p) :
    countTests s hL U p *
      Fintype.card K ^ finrank K (LinearMap.range (projectedMap s U p n L)) =
        Fintype.card K ^ L := by
  classical
  let M := projectedMap s U p n L
  let ψ := AddChar.FiniteField.primitiveChar_to_Complex K
  have hw (v : Fin r × Fin n → K) : weight ψ p (output s U v) =
      if M v = 0 then 1 else 0 := by
    have hm : M v = 0 ↔ ∀ k : ℕ, p ≤ k → (output s U v).coeff k = 0 :=
      high_eq_zero_iff s hL U v p
    unfold weight
    rw [if_congr hm rfl rfl]
    split_ifs with h
    · rw [hc v h, AddChar.map_zero_eq_one]
    · rfl
  have h := prescribed_count ψ char_ne_zero s hL U p hp
  simp only [hw, Finset.sum_boole] at h
  have hq : countTests s hL U p * Fintype.card K ^ (r*n) =
      Fintype.card K ^ L * #{v | M v = 0} := by exact_mod_cast h
  have hk : #{v | M v = 0} = Fintype.card K ^ finrank K (LinearMap.ker M) := by
    rw [← Module.card_eq_pow_finrank]
    rw [← Fintype.card_subtype]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ => LinearMap.mem_ker.symm)
  have hdim := M.finrank_range_add_finrank_ker
  rw [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hdim
  rw [hk, ← hdim, pow_add, ← mul_assoc] at hq
  exact Nat.eq_of_mul_eq_mul_right (pow_pos Fintype.card_pos _) hq

/-- The impulse obstruction is a complete test of feasibility. This handles
both the positive and the zero branch of the character sum. -/
theorem count_pos_iff (s : Fin m → ℕ) (hL : ∀ i, s i + n ≤ L)
    (U : Fin r → Fin m → K) (p : ℕ) (hp : p ≤ L) :
    0 < countTests s hL U p ↔ Compatible s U n p := by
  constructor
  · intro h
    obtain ⟨x,hx⟩ := Finset.card_pos.mp h
    exact compatible_of_solution s hL U p hp x (Finset.mem_filter.mp hx).2
  · intro hc
    have h := prescribed_by_rank s hL U p hp hc
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz, zero_mul] at h
    exact (pow_pos (Fintype.card_pos (α := K)) L).ne h

end Anzis.Relations
