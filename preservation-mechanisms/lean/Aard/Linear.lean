/-
AARD mechanism analysis -- machine-checked linear-algebra statements.

* `duality_index`, `duality_fail_iff`: the inversion duality R9 (A19(iv) is a special case),
  for any nondegenerate bilinear form and any pair of automorphisms adjoint for it.
* `two_sided_rank`, `two_sided_matrix_rank`: the two-sided rank event is the conjunction of the
  two one-sided events (the algebraic half of A15(iv) / R21).

Produced using Claude to execute and run the generator architecture built by Kareem Ibrahem.
-/
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank

open Module Submodule

namespace Aard

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-! ## Orthogonal complements under an adjoint pair -/

/-- `(u C)^⊥ = u'⁻¹ (C^⊥)` when `B (u x) y = B x (u' y)`.
In a Frobenius algebra with form `B x y = λ(xy)`, `u` is left multiplication by a unit `h`
and `u'` is right multiplication by `h`; in the commutative case `u = u'`. -/
theorem orthogonal_map_of_adjoint (B : LinearMap.BilinForm K V) (u u' : V ≃ₗ[K] V)
    (hadj : ∀ x y, B (u x) y = B x (u' y)) (C : Submodule K V) :
    B.orthogonal (C.map (u : V →ₗ[K] V)) = (B.orthogonal C).map (u'.symm : V →ₗ[K] V) := by
  ext x
  constructor
  · intro h
    have h' := LinearMap.BilinForm.mem_orthogonal_iff.mp h
    refine Submodule.mem_map.mpr ⟨u' x, ?_, by simp⟩
    refine LinearMap.BilinForm.mem_orthogonal_iff.mpr (fun c hc => ?_)
    have h1 : B (u c) x = 0 := h' (u c) (Submodule.mem_map_of_mem hc)
    show B c (u' x) = 0
    rw [← hadj]
    exact h1
  · intro h
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp h
    have hy' := LinearMap.BilinForm.mem_orthogonal_iff.mp hy
    refine LinearMap.BilinForm.mem_orthogonal_iff.mpr (fun n hn => ?_)
    obtain ⟨c, hc, rfl⟩ := Submodule.mem_map.mp hn
    have h1 : B c y = 0 := hy' c hc
    show B (u c) (u'.symm y) = 0
    rw [hadj]
    simpa using h1

/-- The orthogonal of a sum is the intersection of the orthogonals. -/
theorem orthogonal_sup (B : LinearMap.BilinForm K V) (A N : Submodule K V) :
    B.orthogonal (A ⊔ N) = B.orthogonal A ⊓ B.orthogonal N := by
  apply le_antisymm
  · exact le_inf (LinearMap.BilinForm.orthogonal_le le_sup_left)
      (LinearMap.BilinForm.orthogonal_le le_sup_right)
  · intro x hx
    refine LinearMap.BilinForm.mem_orthogonal_iff.mpr (fun n hn => ?_)
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hn
    have h1 : B a x = 0 := (LinearMap.BilinForm.mem_orthogonal_iff.mp hx.1) a ha
    have h2 : B b x = 0 := (LinearMap.BilinForm.mem_orthogonal_iff.mp hx.2) b hb
    show B (a + b) x = 0
    rw [map_add, LinearMap.add_apply, h1, h2, add_zero]

/-! ## The index formula and the duality -/

variable [FiniteDimensional K V]

/-- `dim (A ∩ N) + dim V = dim (A^⊥ ∩ N^⊥) + dim A + dim N` for a nondegenerate form. -/
theorem index_formula (B : LinearMap.BilinForm K V) (hB : B.Nondegenerate)
    (A N : Submodule K V) :
    finrank K ↥(A ⊓ N) + finrank K V
      = finrank K ↥(B.orthogonal A ⊓ B.orthogonal N) + finrank K A + finrank K N := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq A N
  have h2 := LinearMap.BilinForm.finrank_orthogonal hB (A ⊔ N)
  have h3 : finrank K ↥(A ⊔ N) ≤ finrank K V := Submodule.finrank_le _
  rw [← orthogonal_sup, h2]
  omega

/-- **R9, duality in index form.**
`dim (uC ∩ N) + dim V = dim (u'⁻¹ C^⊥ ∩ N^⊥) + dim C + dim N`. -/
theorem duality_index (B : LinearMap.BilinForm K V) (hB : B.Nondegenerate)
    (u u' : V ≃ₗ[K] V) (hadj : ∀ x y, B (u x) y = B x (u' y)) (C N : Submodule K V) :
    finrank K ↥(C.map (u : V →ₗ[K] V) ⊓ N) + finrank K V
      = finrank K ↥((B.orthogonal C).map (u'.symm : V →ₗ[K] V) ⊓ B.orthogonal N)
        + finrank K C + finrank K N := by
  have h := index_formula B hB (C.map (u : V →ₗ[K] V)) N
  rw [orthogonal_map_of_adjoint B u u' hadj C] at h
  rw [h, LinearEquiv.finrank_map_eq]

/-- **A19(iv) in general form.** For complementary dimensions, `u` fails on `(C, N)` exactly when
the inverse of its adjoint fails on `(C^⊥, N^⊥)`. -/
theorem duality_fail_iff (B : LinearMap.BilinForm K V) (hB : B.Nondegenerate)
    (u u' : V ≃ₗ[K] V) (hadj : ∀ x y, B (u x) y = B x (u' y)) (C N : Submodule K V)
    (hdim : finrank K C + finrank K N = finrank K V) :
    C.map (u : V →ₗ[K] V) ⊓ N = ⊥ ↔
      (B.orthogonal C).map (u'.symm : V →ₗ[K] V) ⊓ B.orthogonal N = ⊥ := by
  have h := duality_index B hB u u' hadj C N
  rw [← Submodule.finrank_eq_zero, ← Submodule.finrank_eq_zero]
  omega

/-! ## Two-sided rank preservation -/

variable {U W X : Type*} [AddCommGroup U] [Module K U] [AddCommGroup W] [Module K W]
  [AddCommGroup X] [Module K X]

/-- If composing with `f` on the right keeps the rank of `g`, it keeps the range of `h ∘ g`. -/
theorem range_comp_eq_of_finrank_eq (h : W →ₗ[K] X) (g : V →ₗ[K] W) (f : U →ₗ[K] V)
    (hr : finrank K (LinearMap.range (g ∘ₗ f)) = finrank K (LinearMap.range g)) :
    LinearMap.range (h ∘ₗ g ∘ₗ f) = LinearMap.range (h ∘ₗ g) := by
  have hle : LinearMap.range (g ∘ₗ f) ≤ LinearMap.range g := LinearMap.range_comp_le_range f g
  have heq : LinearMap.range (g ∘ₗ f) = LinearMap.range g :=
    Submodule.eq_of_le_of_finrank_eq hle hr
  rw [LinearMap.range_comp, heq, ← LinearMap.range_comp]

/-- **R21.** With `g` playing the matrix `A`, `h` the left sketch and `f` the right sketch:
`rank (h g f) = rank g` exactly when `rank (h g) = rank g` and `rank (g f) = rank g`. -/
theorem two_sided_rank [FiniteDimensional K W] (h : W →ₗ[K] X) (g : V →ₗ[K] W)
    (f : U →ₗ[K] V) :
    finrank K (LinearMap.range (h ∘ₗ g ∘ₗ f)) = finrank K (LinearMap.range g) ↔
      finrank K (LinearMap.range (h ∘ₗ g)) = finrank K (LinearMap.range g) ∧
      finrank K (LinearMap.range (g ∘ₗ f)) = finrank K (LinearMap.range g) := by
  constructor
  · intro hrk
    have h1 : finrank K (LinearMap.range (h ∘ₗ g ∘ₗ f))
        ≤ finrank K (LinearMap.range (h ∘ₗ g)) := by
      apply Submodule.finrank_mono
      rw [← LinearMap.comp_assoc]
      exact LinearMap.range_comp_le_range f (h ∘ₗ g)
    have h2 : finrank K (LinearMap.range (h ∘ₗ g)) ≤ finrank K (LinearMap.range g) := by
      rw [LinearMap.range_comp]
      exact Submodule.finrank_map_le h _
    have h3 : finrank K (LinearMap.range (h ∘ₗ g ∘ₗ f))
        ≤ finrank K (LinearMap.range (g ∘ₗ f)) := by
      rw [LinearMap.range_comp]
      exact Submodule.finrank_map_le h _
    have h4 : finrank K (LinearMap.range (g ∘ₗ f)) ≤ finrank K (LinearMap.range g) :=
      Submodule.finrank_mono (LinearMap.range_comp_le_range f g)
    omega
  · rintro ⟨h1, h2⟩
    rw [range_comp_eq_of_finrank_eq h g f h2, h1]

/-- **R21 for matrices.** `rank (L A R) = rank A` exactly when `rank (L A) = rank A` and
`rank (A R) = rank A`. -/
theorem two_sided_matrix_rank {m n o p : Type*} [Fintype m] [Fintype n] [Fintype o] [Fintype p]
    [DecidableEq n] [DecidableEq o] [DecidableEq p]
    (L : Matrix m n K) (A : Matrix n o K) (R : Matrix o p K) :
    (L * A * R).rank = A.rank ↔ (L * A).rank = A.rank ∧ (A * R).rank = A.rank := by
  have h1 : (L * A * R).mulVecLin = L.mulVecLin ∘ₗ A.mulVecLin ∘ₗ R.mulVecLin := by
    rw [Matrix.mul_assoc, Matrix.mulVecLin_mul, Matrix.mulVecLin_mul]
  have h2 : (L * A).mulVecLin = L.mulVecLin ∘ₗ A.mulVecLin := Matrix.mulVecLin_mul L A
  have h3 : (A * R).mulVecLin = A.mulVecLin ∘ₗ R.mulVecLin := Matrix.mulVecLin_mul A R
  simp only [Matrix.rank]
  rw [h1, h2, h3]
  exact two_sided_rank L.mulVecLin A.mulVecLin R.mulVecLin

end Aard
