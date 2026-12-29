import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Soundness of an evaluated residual certificate. The field K can be the
rational function field or a specialization at which the hypotheses hold.
The input space X allows one or several input columns. -/
namespace Edmonds.Calibration
open LinearMap

variable {K V E G X : Type} [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup E] [Module K E]
  [AddCommGroup G] [Module K G] [AddCommGroup X] [Module K X]

/-- The certificate takes any trial kernel vector to a full kernel vector. -/
theorem certificate_kernel (A : V →ₗ[K] G) (U : V →ₗ[K] E)
    (P : G →ₗ[K] E) {H : K} (nonzero : H ≠ 0)
    (certificate : H • U = P.comp A) : ker A ≤ ker U := by
  intro z hz
  have h : H • U z = 0 := by
    rw [← LinearMap.smul_apply, certificate, LinearMap.comp_apply,
      mem_ker.mp hz, map_zero]
  exact mem_ker.mpr ((smul_eq_zero.mp h).resolve_left nonzero)

/-- The residual of a trial state g and input x is D(Lg) − Tx. -/
def residual (D : E →ₗ[K] E) (L : G →ₗ[K] E) (T : X →ₗ[K] E) :
    G × X →ₗ[K] E :=
  (D.comp L).comp (fst K G X) - T.comp (snd K G X)

/-- If the selected equations hold and a full solution is given, uniqueness
identifies it with the lifted trial. This step requires only injectivity. -/
theorem solution_in_range (D : E →ₗ[K] E) (L : G →ₗ[K] E)
    (T : X →ₗ[K] E) (R : E →ₗ[K] G) (P : G →ₗ[K] E)
    {H : K} (nonzero : H ≠ 0)
    (certificate : H • residual D L T = P.comp (R.comp (residual D L T)))
    (unique : Function.Injective D) {g : G} {x : X} {f : E}
    (trial : R (D (L g)) = R (T x)) (full : D f = T x) :
    f = L g ∧ f ∈ range L := by
  have selected : (g, x) ∈ ker (R.comp (residual D L T)) := by
    rw [mem_ker]
    change R (D (L g) - T x) = 0
    rw [map_sub, trial, sub_self]
  have exactTrial : D (L g) - T x = 0 :=
    mem_ker.mp (certificate_kernel _ _ P nonzero certificate selected)
  have same := unique (full.trans (sub_eq_zero.mp exactTrial).symm)
  exact ⟨same, g, same.symm⟩

/-- For invertible full and compressed systems the certificate gives the
response formula simultaneously for all input vectors. -/
theorem certified_response (D : E ≃ₗ[K] E) (B : G ≃ₗ[K] G)
    (L : G →ₗ[K] E) (T : X →ₗ[K] E) (R : E →ₗ[K] G) (P : G →ₗ[K] E)
    {H : K} (nonzero : H ≠ 0)
    (compressed : ∀ g, B g = R (D (L g)))
    (certificate : H • residual D.toLinearMap L T =
      P.comp (R.comp (residual D.toLinearMap L T))) (x : X) :
    D.symm (T x) = L (B.symm (R (T x))) ∧ D.symm (T x) ∈ range L := by
  apply solution_in_range D.toLinearMap L T R P nonzero certificate D.injective
    (x := x)
  · change R (D (L (B.symm (R (T x))))) = R (T x)
    rw [← compressed, B.apply_symm_apply]
  · exact D.apply_symm_apply (T x)

end Edmonds.Calibration

#print axioms Edmonds.Calibration.certificate_kernel
#print axioms Edmonds.Calibration.solution_in_range
#print axioms Edmonds.Calibration.certified_response
