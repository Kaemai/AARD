/-
AARD mechanism analysis -- steps of R96, R97 and R101.

R96 (roots of unity as quotients of two roots): the reduction to a prime power, the witness
`(1 + ζ) = ζ (1 + ζ⁻¹)`, the commutator of two affine maps, the iterates of one affine map, and the
lift of the order of an element through a quotient.
R97: a form `x^(q) A x` with `A` alternating vanishes at every point of `F_q^n`.
R101: the defect of a subspace under a combination of three maps.

Produced using Claude to execute and run the generator architecture built by Kareem Ibrahem.
-/
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

open Module

namespace Aard

section RootsOfUnity

/-- **R96, the witness.** In a field, `1 + ζ = ζ (1 + ζ⁻¹)`: the two roots `1 + ζ` and `1 + ζ⁻¹`
of the polynomial `Φ_m(x - 1)` have the quotient `ζ`. -/
theorem quotient_witness {F : Type*} [Field F] (ζ : F) (hζ : ζ ≠ 0) :
    1 + ζ = ζ * (1 + ζ⁻¹) := by
  rw [mul_add, mul_one, mul_inv_cancel₀ hζ, add_comm]

/-- **R96, equality for roots that are not conjugate.** If `i² = -1` and `r² = 2`, the quotient
of `1 + i` by `r` has fourth power `-1`, so it is a root of unity of order 8 when `-1 ≠ 1`. The
two numbers are roots of `(x² - 2x + 2)(x² - 2)`, of degree 4, and `φ(8) = 4`. -/
theorem order_eight_witness {F : Type*} [Field F] (i r : F) (hi : i * i = -1) (hr : r * r = 2)
    (h2 : (2 : F) ≠ 0) : ((1 + i) / r) ^ 4 = -1 := by
  have hr0 : r ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hr
    exact h2 hr.symm
  have h1 : (1 + i) ^ 4 = -4 := by
    have e : (1 + i) ^ 4 = (1 + 2 * i + i * i) * (1 + 2 * i + i * i) := by ring
    rw [e, hi]
    have e2 : (1 + 2 * i + -1) * (1 + 2 * i + -1) = 4 * (i * i) := by ring
    rw [e2, hi]; ring
  have h3 : r ^ 4 = 4 := by
    have e : r ^ 4 = (r * r) * (r * r) := by ring
    rw [e, hr]; ring
  rw [div_pow, h1, h3]
  have h4 : (4 : F) ≠ 0 := by
    have e : (4 : F) = 2 * 2 := by ring
    rw [e]; exact mul_ne_zero h2 h2
  rw [neg_div, div_self h4]

/-- **R96, reduction to a prime power.** If `ζ` has order `q r'`, then `ζ^r'` has order `q`. With
`α = ζ β` this gives `α^r' = ζ^r' β^r'`, so the `r'`-th powers of the two roots have a quotient of
order exactly `q`. -/
theorem orderOf_pow_part {G : Type*} [Monoid G] (ζ : G) (q r' : ℕ) (hr : 0 < r')
    (h : orderOf ζ = q * r') : orderOf (ζ ^ r') = q := by
  rw [orderOf_pow' (x := ζ) hr.ne', h, Nat.gcd_mul_left_left, Nat.mul_div_cancel _ hr]

theorem power_reduction {F : Type*} [Field F] (α β ζ : F) (q r' : ℕ) (hr : 0 < r')
    (h : α = ζ * β) (hord : orderOf ζ = q * r') :
    α ^ r' = ζ ^ r' * β ^ r' ∧ orderOf (ζ ^ r') = q :=
  ⟨by rw [h, mul_pow], orderOf_pow_part ζ q r' hr hord⟩

/-- **R96, the commutator of two affine maps.** The maps `x ↦ a x + b` and `x ↦ a' x + b'` of a
commutative ring commute up to the translation by `(a - 1) b' - (a' - 1) b`. -/
theorem affine_commutator {R : Type*} [CommRing R] (a b a' b' x : R) :
    a * (a' * x + b') + b = (a' * (a * x + b) + b') + ((a - 1) * b' - (a' - 1) * b) := by
  ring

/-- **R96, the iterates of one affine map.** `τ^k x - x = (1 + a + ⋯ + a^(k-1)) ((a - 1) x + b)`
for `τ x = a x + b`. -/
theorem affine_iterate {R : Type*} [CommRing R] (a b x : R) (k : ℕ) :
    (fun y => a * y + b)^[k] x = x + (∑ i ∈ Finset.range k, a ^ i) * ((a - 1) * x + b) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Finset.sum_range_succ]
    linear_combination ((a - 1) * x + b) * geom_sum_mul a k

/-- **R96, cyclic quotients lift.** The order of the image of an element divides its order. So a
group that maps onto a cyclic group of order `m` contains an element whose order is a multiple of
`m`; for a group of permutations of `n` points this bounds `m`. -/
theorem order_lift {G H : Type*} [Group G] [Group H] (f : G →* H)
    (hf : Function.Surjective f) (h : H) : ∃ g : G, orderOf h ∣ orderOf g := by
  obtain ⟨g, rfl⟩ := hf h
  exact ⟨g, orderOf_map_dvd f g⟩

end RootsOfUnity

section SpaceFilling

/-- **R97, step 1 (the direction that needs no ideal theory).** Over a finite field with `q`
elements, a form `x^(q) A x` with `A` alternating vanishes at every point. -/
theorem spaceFilling_vanishes {K : Type*} [Field K] [Fintype K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (hA : ∀ i j, A i j + A j i = 0) (hd : ∀ i, A i i = 0)
    (x : Fin n → K) :
    ∑ i, ∑ j, A i j * x i ^ Fintype.card K * x j = 0 := by
  simp only [FiniteField.pow_card]
  rw [← Fintype.sum_prod_type' (f := fun i j => A i j * x i * x j)]
  refine Finset.sum_involution (fun p _ => p.swap) ?_ ?_ ?_ ?_
  · intro p _
    have h := hA p.1 p.2
    simp only [Prod.fst_swap, Prod.snd_swap]
    linear_combination (x p.1 * x p.2) * h
  · intro p _ hne heq
    apply hne
    have h12 : p.2 = p.1 := by
      have h := congrArg Prod.fst heq
      simpa using h
    have hz : A p.1 p.2 = 0 := by rw [h12]; exact hd _
    simp only [hz, zero_mul]
  · intro p _
    exact Finset.mem_univ _
  · intro p _
    exact Prod.swap_swap p

/-- **R97, the form over F₂.** `a b (a + b) = 0` for all `a`, `b` in `F₂`: the failure form
`h(0) h(1) (h(0) + h(1))` vanishes at every seed. -/
theorem f2_form_vanishes (a b : ZMod 2) : a * b * (a + b) = 0 := by
  revert a b
  decide

end SpaceFilling

section Defect

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- **R101, step 2.** If `g` is a linear combination of three maps, the defect
`dim (S + g S) - dim S` of a subspace `S` under `g` is at most the sum of its defects under the
three maps. With every square matrix a combination of three idempotents, a subspace whose defect
under every projection is at most `c` has defect at most `3 c` under every linear map. -/
theorem defect_three [FiniteDimensional K V] (S : Submodule K V) (P₁ P₂ P₃ g : Module.End K V)
    (a b c : K) (hg : g = a • P₁ + b • P₂ + c • P₃) :
    finrank K ↥(S ⊔ S.map g) + 2 * finrank K S
      ≤ finrank K ↥(S ⊔ S.map P₁) + finrank K ↥(S ⊔ S.map P₂) + finrank K ↥(S ⊔ S.map P₃) := by
  have hle : S ⊔ S.map g ≤ (S ⊔ S.map P₁) ⊔ (S ⊔ S.map P₂) ⊔ (S ⊔ S.map P₃) := by
    refine sup_le (le_sup_of_le_right le_sup_left) ?_
    rintro _ ⟨x, hx, rfl⟩
    subst hg
    have l1 : S.map P₁ ≤ (S ⊔ S.map P₁) ⊔ (S ⊔ S.map P₂) ⊔ (S ⊔ S.map P₃) :=
      le_sup_of_le_left (le_sup_of_le_left le_sup_right)
    have l2 : S.map P₂ ≤ (S ⊔ S.map P₁) ⊔ (S ⊔ S.map P₂) ⊔ (S ⊔ S.map P₃) :=
      le_sup_of_le_left (le_sup_of_le_right le_sup_right)
    have l3 : S.map P₃ ≤ (S ⊔ S.map P₁) ⊔ (S ⊔ S.map P₂) ⊔ (S ⊔ S.map P₃) :=
      le_sup_of_le_right le_sup_right
    have m1 := l1 (Submodule.mem_map_of_mem (f := P₁) hx)
    have m2 := l2 (Submodule.mem_map_of_mem (f := P₂) hx)
    have m3 := l3 (Submodule.mem_map_of_mem (f := P₃) hx)
    simp only [LinearMap.add_apply, LinearMap.smul_apply]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ a m1)
      (Submodule.smul_mem _ b m2)) (Submodule.smul_mem _ c m3)
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (S ⊔ S.map P₁) (S ⊔ S.map P₂)
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq ((S ⊔ S.map P₁) ⊔ (S ⊔ S.map P₂))
    (S ⊔ S.map P₃)
  have hS1 : finrank K S ≤ finrank K ↥((S ⊔ S.map P₁) ⊓ (S ⊔ S.map P₂)) :=
    Submodule.finrank_mono (le_inf le_sup_left le_sup_left)
  have hS2 : finrank K S
      ≤ finrank K ↥(((S ⊔ S.map P₁) ⊔ (S ⊔ S.map P₂)) ⊓ (S ⊔ S.map P₃)) :=
    Submodule.finrank_mono (le_inf (le_sup_of_le_left le_sup_left) le_sup_left)
  have h3 := Submodule.finrank_mono hle
  omega

end Defect

end Aard
