import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
Complementary singularity by transporting a kernel vector. The two
complementary indexings need not be increasing.
-/

namespace Anzis.Joint

open Matrix

variable {K : Type*} [Field K] {D m n : ℕ}

/-- Two lists of indices that cover the ambient coordinates exactly once. -/
structure Split (a : Fin m → Fin D) (b : Fin n → Fin D) : Prop where
  inj : Function.Injective a
  inj' : Function.Injective b
  apart : ∀ i j, a i ≠ b j
  cover : ∀ k, (∃ i, a i = k) ∨ (∃ j, b j = k)

theorem Split.swap {a : Fin m → Fin D} {b : Fin n → Fin D}
    (s : Split a b) : Split b a :=
  ⟨s.inj', s.inj, fun j i => (s.apart i j).symm, fun k => (s.cover k).symm⟩

private theorem mul_support (A : Matrix (Fin D) (Fin D) K)
    (a b : Fin m → Fin D) (hb : Function.Injective b)
    (v : Fin D → K) (hv : ∀ k, (¬∃ j, b j = k) → v k = 0) :
    (A.submatrix a b) *ᵥ (v ∘ b) = (A *ᵥ v) ∘ a := by
  funext i
  change (∑ j, A (a i) (b j) * v (b j)) = ∑ k, A (a i) k * v k
  rw [← Finset.sum_image (f := fun k => A (a i) k * v k) hb.injOn]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro k _ hk
  simp only [Finset.mem_image, Finset.mem_univ, true_and] at hk
  rw [hv k hk, mul_zero]

private theorem transport_null {A B : Matrix (Fin D) (Fin D) K} (h : B * A = 1)
    {a b : Fin m → Fin D} {ac bc : Fin n → Fin D}
    (rows : Split a ac) (cols : Split b bc)
    (hz : (A.submatrix a b).det = 0) : (B.submatrix bc ac).det = 0 := by
  obtain ⟨u, hu, hu'⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  let v := Function.extend b u (0 : Fin D → K)
  have hrest : v ∘ b = u := funext fun i => cols.inj.extend_apply _ _ i
  have hv : ∀ k, (¬∃ j, b j = k) → v k = 0 :=
    fun k hk => Function.extend_apply' _ _ _ hk
  have hzero : (A *ᵥ v) ∘ a = 0 := by
    rw [← mul_support A a b cols.inj v hv, hrest, hu']
  have hw : ∀ k, (¬∃ i, ac i = k) → (A *ᵥ v) k = 0 := by
    intro k hk
    obtain ⟨i, rfl⟩ := (rows.cover k).resolve_right hk
    exact congrFun hzero i
  have cancel : B *ᵥ (A *ᵥ v) = v := by rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec]
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨(A *ᵥ v) ∘ ac, ?_, ?_⟩
  · intro e
    have hfull : A *ᵥ v = 0 := by
      funext k
      rcases rows.cover k with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · exact congrFun hzero i
      · exact congrFun e j
    rw [hfull, Matrix.mulVec_zero] at cancel
    apply hu
    rw [← hrest, ← cancel]
    rfl
  · rw [mul_support B bc ac rows.inj' _ hw, cancel]
    funext k
    exact hv (bc k) (by rintro ⟨j, hj⟩; exact cols.apart j k hj)

/-- Singularity of a square minor is equivalent to singularity of the
complementary minor of the inverse with rows and columns interchanged. -/
theorem complementary_minor {A B : Matrix (Fin D) (Fin D) K} (h : A * B = 1)
    {a b : Fin m → Fin D} {ac bc : Fin n → Fin D}
    (rows : Split a ac) (cols : Split b bc) :
    (A.submatrix a b).det = 0 ↔ (B.submatrix bc ac).det = 0 :=
  ⟨transport_null (Matrix.mul_eq_one_comm.mp h) rows cols,
    transport_null h cols.swap rows.swap⟩

end Anzis.Joint
