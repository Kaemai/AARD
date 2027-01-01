import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Finite incidence inversion and counts of solutions to affine systems. -/

namespace Anzis.Joint

open Finset Module

noncomputable section

section Poset

variable {α : Type*} [PartialOrder α] [OrderTop α] [Finite α]

/-- Sum the Möbius-inverted upper counts over a chosen event. All weights
are integers. The input may be a product of finite subspace lattices. -/
def inverted (upper : α → ℕ) (event : α → Prop) : ℤ := by
  classical
  letI := Fintype.ofFinite α
  letI : LocallyFiniteOrder α := LocallyFiniteOrder.ofFiniteIcc (fun _ _ => Set.toFinite _)
  exact ∑ a ∈ univ.filter event, ∑ b ∈ Ici a, IncidenceAlgebra.mu ℤ a b * (upper b : ℤ)

theorem inverted_count {Ω : Type*} [Finite Ω] (label : Ω → α)
    (upper : α → ℕ) (event : α → Prop)
    (h : ∀ a, upper a = Nat.card {x // a ≤ label x}) :
    (Nat.card {x // event (label x)} : ℤ) = inverted upper event := by
  classical
  letI := Fintype.ofFinite α
  letI := Fintype.ofFinite Ω
  letI : LocallyFiniteOrder α := LocallyFiniteOrder.ofFiniteIcc (fun _ _ => Set.toFinite _)
  let point := fun a => ((univ.filter fun x => label x = a).card : ℤ)
  have mass (a : α) : (upper a : ℤ) = ∑ b ∈ Ici a, point b := by
    rw [h, Nat.card_eq_fintype_card, Fintype.card_subtype]
    unfold point
    rw [← Nat.cast_sum, sum_card_fiberwise_eq_card_filter _ _ label]
    simp only [mem_Ici]
  have exactCount : (Nat.card {x // event (label x)} : ℤ) =
      ∑ a ∈ univ.filter event, point a := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    unfold point
    rw [← Nat.cast_sum, sum_card_fiberwise_eq_card_filter _ _ label]
    simp
  rw [exactCount]
  unfold inverted
  exact Finset.sum_congr rfl fun a _ =>
    IncidenceAlgebra.moebius_inversion_top point (fun b => (upper b : ℤ)) mass a

end Poset

section Linear

variable {K X Y : Type*} [Field K] [AddCommGroup X] [Module K X] [Module.Finite K X]
    [AddCommGroup Y] [Module K Y]

/-- An inconsistent affine system has no solutions. In the consistent
case each independent equation removes one free coordinate. -/
def solutionNumber (f : X →ₗ[K] Y) (y : Y) : ℕ := by
  classical
  exact if y ∈ LinearMap.range f then
    Nat.card K ^ (finrank K X - finrank K (LinearMap.range f)) else 0

theorem solutionNumber_eq (f : X →ₗ[K] Y) (y : Y) :
    solutionNumber f y = Nat.card {x // f x = y} := by
  classical
  unfold solutionNumber
  split
  · rename_i h
    obtain ⟨x₀, rfl⟩ := h
    let e : {x // f x = f x₀} ≃ LinearMap.ker f :=
      { toFun := fun x => ⟨x.val - x₀, by rw [LinearMap.mem_ker, map_sub, x.property, sub_self]⟩
        invFun := fun v => ⟨v.val + x₀, by
          rw [map_add, LinearMap.mem_ker.mp v.property, zero_add]⟩
        left_inv := fun x => Subtype.ext (sub_add_cancel x.val x₀)
        right_inv := fun v => Subtype.ext (add_sub_cancel_right v.val x₀) }
    rw [Nat.card_congr e, Module.natCard_eq_pow_finrank (K := K) (V := LinearMap.ker f)]
    congr 1
    have := f.finrank_range_add_finrank_ker
    omega
  · rename_i h
    letI : IsEmpty {x // f x = y} := ⟨fun x => h ⟨x.val, x.property⟩⟩
    simp

end Linear

end

end Anzis.Joint
