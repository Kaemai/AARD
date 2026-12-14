/-
Reusing one Toeplitz seed: the general principle (Theorem 9, second half).

For a family built from an algebra `A`, statistical dependence among outputs is exactly a space
of algebraic relations among the inputs, with coefficients in the span of `b₀, …, b_(k-1)`.

Produced using Claude Mythos 5.2 (Anthropic) to execute and run the generator architecture built by
Kareem Ibrahem, within his AARD protocol (Arithmetic Abstraction and Relational Discovery).
-/
import ToeplitzExtra
import Mathlib.LinearAlgebra.Dual

namespace Toeplitz

variable {F : Type*} [Field F] {A : Type*} [Ring A] [Algebra F A] {k d : ℕ}

/-- The outputs of an algebra-built family. The seed is a linear functional `t` on a subspace
`W` of `A` that contains all products `b i * u l`, and the `i`-th output symbol on the input
`u l` is `t (b i * u l)`. -/
def algOut (W : Submodule F A) (b : Fin k → A) (u : Fin d → A) (hW : ∀ i l, b i * u l ∈ W) :
    Module.Dual F W →ₗ[F] (Fin d × Fin k → F) where
  toFun t := fun p => t ⟨b p.2 * u p.1, hW p.2 p.1⟩
  map_add' s t := by
    funext p
    simp
  map_smul' c t := by
    funext p
    simp

/-- **Theorem 9, second half.** A vector of coefficients `lam` is a linear equation among the
output symbols that holds for every seed exactly when `∑ f_l u_l = 0` in `A`, where
`f_l = ∑ i, lam (l, i) • b i` lies in the span of the `b i`. -/
theorem algebra_dictionary (W : Submodule F A) (b : Fin k → A) (u : Fin d → A)
    (hW : ∀ i l, b i * u l ∈ W) (lam : Fin d × Fin k → F) :
    (∀ t : Module.Dual F W, ∑ p : Fin d × Fin k, lam p * algOut W b u hW t p = 0) ↔
      ∑ l, (∑ i, lam (l, i) • b i) * u l = 0 := by
  have hw : ∀ t : Module.Dual F W, ∑ p : Fin d × Fin k, lam p * algOut W b u hW t p =
      t (∑ p : Fin d × Fin k, lam p • (⟨b p.2 * u p.1, hW p.2 p.1⟩ : W)) := by
    intro t
    rw [map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_smul, smul_eq_mul]
    rfl
  have hval : ((∑ p : Fin d × Fin k, lam p • (⟨b p.2 * u p.1, hW p.2 p.1⟩ : W) : W) : A) =
      ∑ l, (∑ i, lam (l, i) • b i) * u l := by
    rw [Submodule.coe_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Submodule.coe_smul, smul_mul_assoc]
  simp_rw [hw]
  rw [Module.forall_dual_apply_eq_zero_iff, ← hval]
  exact ⟨fun h => by rw [h]; rfl, fun h => Subtype.ext h⟩

/-- If the `b i` are linearly independent, distinct coefficient vectors give distinct tuples
`f`, so the equations among the outputs correspond one to one to the relations among the inputs
with coefficients in the span of the `b i`. -/
theorem coefficients_injective (b : Fin k → A) (hb : LinearIndependent F b) :
    Function.Injective fun (lam : Fin d × Fin k → F) (l : Fin d) => ∑ i, lam (l, i) • b i := by
  intro lam lam' h
  funext p
  obtain ⟨l, i⟩ := p
  have hl := congrFun h l
  have hsub : ∑ i, (lam (l, i) - lam' (l, i)) • b i = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr hl
  have := Fintype.linearIndependent_iff.mp hb (fun i => lam (l, i) - lam' (l, i)) hsub i
  exact sub_eq_zero.mp this

end Toeplitz
