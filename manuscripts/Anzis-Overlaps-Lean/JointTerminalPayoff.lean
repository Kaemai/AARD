import JointTerminal
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # Terminal payoff for a family of linear tests at odd width -/

noncomputable section
namespace Anzis.Joint
open Module Submodule
open scoped Classical

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K V]

/-- Given a nonzero member of the kernel, an extra test succeeds iff the
kernel has dimension exactly one and the test detects that member. -/
theorem terminal_injective_iff (F : V →ₗ[K] W) (φ : V →ₗ[K] K)
    (v : V) (hv : v ≠ 0) (hz : F v = 0) :
    Function.Injective (F.prod φ) ↔ finrank K (LinearMap.ker F) = 1 ∧ φ v ≠ 0 := by
  have hl : span K {v} ≤ LinearMap.ker F :=
    (span_singleton_le_iff_mem v _).mpr (LinearMap.mem_ker.mpr hz)
  constructor
  · intro hi
    have hφ : φ v ≠ 0 := fun he => hv (hi (by simp [hz,he]))
    have hk : LinearMap.ker F = span K {v} := by
      apply le_antisymm _ hl
      intro x hx
      have hx' := LinearMap.mem_ker.mp hx
      rw [mem_span_singleton]
      refine ⟨φ x / φ v, hi ?_⟩
      simp [map_smul, hz, hx', div_mul_cancel₀ _ hφ]
    exact ⟨hk.symm ▸ finrank_span_singleton hv,hφ⟩
  · rintro ⟨hF,hφ⟩
    have hk := Submodule.eq_of_le_of_finrank_eq hl ((finrank_span_singleton hv).trans hF.symm)
    exact (terminal_extension F φ v hv hk.symm).mpr hφ

variable [Fintype K]

/-- The terminal payoff conditional on the centered-degree dimension
formula and the discrepancy of a fixed shortest column. The other
values of the final functionals are arbitrary. -/
theorem terminal_payoff (F : V →ₗ[K] W) (φ : K → K → K → V →ₗ[K] K)
    (v : V) (hv : v ≠ 0) (hz : F v = 0)
    (i j k l : ℤ) (hij : i < j) (hjk : j < k) (hkl : k < l)
    (hs : i+j+k+l = 6)
    (hr : i%4 ≠ j%4 ∧ i%4 ≠ k%4 ∧ i%4 ≠ l%4 ∧
      j%4 ≠ k%4 ∧ j%4 ≠ l%4 ∧ k%4 ≠ l%4)
    (hdim : (finrank K (LinearMap.ker F) : ℤ) =
      terminalMultiplicity i + terminalMultiplicity j + terminalMultiplicity k +
      terminalMultiplicity l)
    (d e f x y : K) (hm : e ≠ 0 ∨ f ≠ 0) (hu : x ≠ 0 ∨ y ≠ 0)
    (active : Bool)
    (hφ : ∀ a b c, φ a b c v =
      if active then e*(a*x+b*y)+f*(c*x+(d-a)*y) else e*x+f*y) :
    pivotMean (fun a b c => pivotTick (Function.Injective (F.prod (φ a b c)))) =
      if terminalEligible i j k l then
        if active then 1-(Fintype.card K : ℚ)⁻¹ else pivotTick (e*x+f*y ≠ 0)
      else 0 := by
  have hrank : finrank K (LinearMap.ker F) = 1 ↔ terminalEligible i j k l := by
    rw [← terminal_eligible_iff i j k l hij hjk hkl hs hr, ← hdim]
    omega
  simp only [fun a b c => terminal_injective_iff F (φ a b c) v hv hz, hrank, hφ]
  by_cases he : terminalEligible i j k l
  · simp only [he, true_and, if_true]
    cases active
    · simp only [Bool.false_eq_true, if_false, pivotMean_const]
    · simp only [if_true]
      exact terminal_active d e f x y hm hu
  · simp [he, pivotTick, pivotMean_const]

end Anzis.Joint

