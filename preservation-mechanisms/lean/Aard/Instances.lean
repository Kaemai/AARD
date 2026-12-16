/-
AARD mechanism analysis -- two explicit instances.

R61: every alternating 3 × 3 matrix is singular, and the blow-up of the alternating space by the
2 × 2 matrices I, E₁₂ and E₂₁ is invertible over every commutative ring.
R79: the two counts behind the return probabilities of the family `x ↦ a x`.

Produced using Claude to execute and run the generator architecture built by Kareem Ibrahem.
-/
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.RingTheory.IntegralDomain
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

namespace Aard

section BlowUp

/-- **R61.** An alternating 3 × 3 matrix has determinant `0`, over every commutative ring. -/
theorem alternating_three_det {R : Type*} [CommRing R] (a b c : R) :
    (!![0, a, b; -a, 0, c; -b, -c, 0] : Matrix (Fin 3) (Fin 3) R).det = 0 := by
  rw [Matrix.det_fin_three]
  simp
  ring

/-- The alternating pattern `!![0, a, b; -a, 0, c; -b, -c, 0]` with the three coordinates replaced
by the 2 × 2 matrices `a = I`, `b = E₁₂` and `c = E₂₁`, written out as a 6 × 6 matrix. -/
def blowUp (R : Type*) [CommRing R] : Matrix (Fin 6) (Fin 6) R :=
  !![0, 0, 1, 0, 0, 1;
     0, 0, 0, 1, 0, 0;
     -1, 0, 0, 0, 0, 0;
     0, -1, 0, 0, 1, 0;
     0, -1, 0, 0, 0, 0;
     0, 0, -1, 0, 0, 0]

/-- The inverse of the blow-up. -/
def blowUpInv (R : Type*) [CommRing R] : Matrix (Fin 6) (Fin 6) R :=
  !![0, 0, -1, 0, 0, 0;
     0, 0, 0, 0, -1, 0;
     0, 0, 0, 0, 0, -1;
     0, 1, 0, 0, 0, 0;
     0, 0, 0, 1, -1, 0;
     1, 0, 0, 0, 0, 1]

theorem blowUp_mul_inv (R : Type*) [CommRing R] : blowUp R * blowUpInv R = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [blowUp, blowUpInv, Matrix.mul_apply, Fin.sum_univ_succ]

/-- **R61.** The blow-up is invertible over every commutative ring, so it has rank 6 over every
field, although every member of the alternating space is singular. -/
theorem blowUp_isUnit_det (R : Type*) [CommRing R] : IsUnit (blowUp R).det :=
  Matrix.isUnit_det_of_right_inverse (blowUp_mul_inv R)

end BlowUp

section Returns

/-- **R79, one parameter.** In a finite field with `q` elements the equation `a^k = 1`, for
`k ≥ 1`, has `gcd(q - 1, k)` solutions. So with one uniform parameter `a` the state `a^k` of the
family `x ↦ a x` returns to `1` with probability `gcd(k, q - 1)/q`. -/
theorem return_shared_count {F : Type*} [Field F] [Finite F] (k : ℕ) (hk : 0 < k) :
    Nat.card {a : F // a ^ k = 1} = Nat.gcd (Nat.card F - 1) k := by
  rw [← Nat.card_units F, ← IsCyclic.card_powMonoidHom_ker (G := Fˣ) k]
  refine Nat.card_congr ?_
  exact
    { toFun := fun a => ⟨Units.mk0 a.1 (by
          intro h0
          have h := a.2
          rw [h0, zero_pow hk.ne'] at h
          exact zero_ne_one h), by
          rw [MonoidHom.mem_ker, powMonoidHom_apply]
          ext
          simp [a.2]⟩
      invFun := fun u => ⟨(u.1 : F), by
          have h := u.2
          rw [MonoidHom.mem_ker, powMonoidHom_apply] at h
          have h' := congrArg (fun x : Fˣ => (x : F)) h
          simpa using h'⟩
      left_inv := fun a => by ext; simp
      right_inv := fun u => by ext; simp }

/-- **R79, fresh parameters.** In a finite commutative group `G` the `k`-tuples with product `1`,
for `k ≥ 1`, are `|G|^(k-1)` in number. For the units of a field with `q` elements: with a fresh
uniform parameter at each step the state returns to `1` after `k` steps with probability
`(q - 1)^(k-1)/q^k`. -/
theorem return_fresh_count {G : Type*} [CommGroup G] [Finite G] (k : ℕ) (hk : 0 < k) :
    Nat.card {f : Fin k → G // ∏ i, f i = 1} * Nat.card G = Nat.card G ^ k := by
  let P : (Fin k → G) →* G :=
    { toFun := fun f => ∏ i, f i
      map_one' := by simp
      map_mul' := fun f g => by simp [Finset.prod_mul_distrib] }
  have hsurj : Function.Surjective P := by
    intro g
    refine ⟨fun i => if i = ⟨0, hk⟩ then g else 1, ?_⟩
    show ∏ i, (if i = (⟨0, hk⟩ : Fin k) then g else 1) = g
    simp
  have h1 := Subgroup.card_mul_index P.ker
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hsurj, Subgroup.card_top, Nat.card_fun,
    Nat.card_fin] at h1
  have e : {f : Fin k → G // ∏ i, f i = 1} ≃ P.ker :=
    Equiv.subtypeEquivRight (fun f => by rw [MonoidHom.mem_ker]; rfl)
  rw [Nat.card_congr e]
  exact h1

end Returns

end Aard
