import RelationsModel

/-!
# Exact character formula for prescribed polynomial relations

The identity is stated after clearing the denominators of both averages.
-/

open Polynomial Finset

noncomputable section
namespace Anzis.Relations

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {m r n L : ℕ}
variable {R : Type*} [CommRing R] [IsDomain R]

/-- Character orthogonality on a finite family of coordinates. -/
theorem orthogonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : AddChar K R) (hψ : ψ ≠ 0) (y : ι → K) :
    ∑ x : ι → K, ψ (∑ i, x i * y i) =
      if y = 0 then (Fintype.card K : R) ^ Fintype.card ι else 0 := by
  classical
  split_ifs with hy
  · simp [hy, Fintype.card_fun]
  obtain ⟨z,hz⟩ := AddChar.ne_one_iff.mp hψ
  obtain ⟨j,hj⟩ : ∃ j, y j ≠ 0 := by
    by_contra! hn
    exact hy (funext hn)
  let v : ι → K := fun i => if i = j then z / y j else 0
  have hv : ∑ i, v i * y i = z := by
    simp [v, ite_mul, div_mul_cancel₀ _ hj]
  apply eq_zero_of_mul_eq_self_left hz
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.addLeft v) _ _ ?_
  intro x
  simp [add_mul, Finset.sum_add_distrib, hv, AddChar.map_add_eq_mul]

/-- Count the tapes on which all the row combinations vanish. -/
def countTests (s : Fin m → ℕ) (hL : ∀ i, s i + n ≤ L)
    (U : Fin r → Fin m → K) (p : ℕ) : ℕ :=
  #{x : Fin L → K | test s hL U p x = 0}

/-- Surviving tensors receive the character of the fixed coefficient. -/
def weight (ψ : AddChar K R) (p : ℕ) (P : K[X]) : R :=
  open Classical in
    if ∀ k : ℕ, p ≤ k → P.coeff k = 0 then ψ (impulse p P) else 0

/-- Average first over the tape. Terms with an output coefficient in a free
position vanish, independent of the prescribed coefficient. -/
theorem tape_sum (ψ : AddChar K R) (hψ : ψ ≠ 0) (s : Fin m → ℕ)
    (hL : ∀ i, s i + n ≤ L) (U : Fin r → Fin m → K)
    (p : ℕ) (hp : p ≤ L) (v : Fin r × Fin n → K) :
    ∑ x : Fin L → K, ψ (∑ b, v b * test s hL U p x b) =
      (Fintype.card K : R)^L * weight ψ p (output s U v) := by
  classical
  simp_rw [pairing s hL U p _ v, split_tape p hp, AddChar.map_add_eq_mul]
  rw [← Finset.mul_sum, orthogonal ψ hψ, Fintype.card_fin, if_congr
    (high_eq_zero_iff s hL U v p) rfl rfl]
  unfold weight
  split_ifs <;> simp [mul_comm]

/-- Section 3, the prescribed-prefix orthogonality formula. No independence
hypothesis on the tests is needed. For independent rows of U the products
index the tensor space of the tested subspace with the width-n polynomials. -/
theorem prescribed_count (ψ : AddChar K R) (hψ : ψ ≠ 0) (s : Fin m → ℕ)
    (hL : ∀ i, s i + n ≤ L) (U : Fin r → Fin m → K)
    (p : ℕ) (hp : p ≤ L) :
    (countTests s hL U p : R) * (Fintype.card K : R)^(r*n) =
      (Fintype.card K : R)^L * ∑ v : Fin r × Fin n → K, weight ψ p (output s U v) := by
  classical
  let f := fun (x : Fin L → K) (v : Fin r × Fin n → K) =>
    ψ (∑ b, v b * test s hL U p x b)
  calc
    _ = ∑ x, ∑ v, f x v := by
      simp only [f, orthogonal ψ hψ, Fintype.card_prod, Fintype.card_fin]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rfl
    _ = _ := by
      rw [Finset.sum_comm, Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ => tape_sum ψ hψ s hL U p hp v

omit [Fintype K] [IsDomain R] in
/-- A free tape retains exactly the multiplication kernel. -/
theorem weight_zero (ψ : AddChar K R) (P : K[X]) :
    weight ψ 0 P = if P = 0 then 1 else 0 := by
  classical
  have h : (∀ k : ℕ, 0 ≤ k → P.coeff k = 0) ↔ P = 0 := by
    constructor
    · intro hall
      ext k
      exact (hall k (Nat.zero_le _)).trans (coeff_zero _).symm
    · simp_all
  unfold weight
  rw [if_congr h rfl rfl]
  simp [impulse]

/-- Number of degree-bounded polynomial relations among the test rows. -/
def countKer (s : Fin m → ℕ) (U : Fin r → Fin m → K) (n : ℕ) : ℕ :=
  #{v : Fin r × Fin n → K | output s U v = 0}

/-- Section 2.1, free formula with a chosen nontrivial character. -/
theorem free_count_of_char [CharZero R] (ψ : AddChar K R) (hψ : ψ ≠ 0)
    (s : Fin m → ℕ) (hL : ∀ i, s i + n ≤ L) (U : Fin r → Fin m → K) :
    countTests s hL U 0 * Fintype.card K ^ (r*n) =
      Fintype.card K ^ L * countKer s U n := by
  have h := prescribed_count ψ hψ s hL U 0 (Nat.zero_le L)
  simp only [weight_zero, Finset.sum_boole] at h
  unfold countKer
  exact_mod_cast h

end Anzis.Relations
