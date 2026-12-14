/-
AARD mechanisms, addendum: inheritance of success and failure (R30) and two steps of the level law (R32).
Produced using Claude to execute and run the generator architecture built by Kareem Ibrahem.

A sketch `S` is "injective on `U`" when `U` meets `ker S` only in `0`, written `Disjoint U (ker S)`.

* `failure_inherits`        a failure of `T` is a failure of every subspace that contains `T`;
* `extension_preserved_iff` if `S` is injective on `T` and `y ∉ T`, then `S` is injective on `T + ⟨y⟩`
                            exactly when `y ∉ T + ker S` (the failing extensions form a subspace);
* `det_pencil`              the determinant is affine along a pencil;
* `pencil_two_failures`, `pencil_rest_preserved`
                            two failures on a pencil force all; a failure and a success leave the rest preserved;
* `shadow_energy_le`        if `g = M δ`, `a = Mᵀ g` and `M a = λ g` with `λ ≥ 0`, then `Σ g² ≤ λ Σ δ²` (the energy of a shadow);
* `cov_sign_pos`, `cov_sign_neg`
                            the sign of `p (φ - p) ∓ c v` from `v ≤ p (1 - p)` and a comparison of `c (1 - p)` with the gap.
-/
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

namespace Aard

open Submodule

section Star

variable {K V Y : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup Y] [Module K Y]

/-- Failure is inherited upward. -/
theorem failure_inherits (S : V →ₗ[K] Y) {T U : Submodule K V} (hTU : T ≤ U)
    (hT : ¬ Disjoint T (LinearMap.ker S)) : ¬ Disjoint U (LinearMap.ker S) :=
  fun h => hT (h.mono_left hTU)

/-- Extension rule of the star law: the extensions of a preserved subspace `T` that fail are exactly
those by a vector of `T ⊔ ker S`. -/
theorem extension_preserved_iff (S : V →ₗ[K] Y) (T : Submodule K V) (y : V)
    (hT : Disjoint T (LinearMap.ker S)) (hy : y ∉ T) :
    Disjoint (T ⊔ span K {y}) (LinearMap.ker S) ↔ y ∉ T ⊔ LinearMap.ker S := by
  constructor
  · intro h hmem
    obtain ⟨t, ht, κ, hκ, rfl⟩ := Submodule.mem_sup.mp hmem
    have h1 : t + κ ∈ T ⊔ span K {t + κ} := mem_sup_right (subset_span (Set.mem_singleton _))
    have h2 : t ∈ T ⊔ span K {t + κ} := mem_sup_left ht
    have hκ' : κ ∈ T ⊔ span K {t + κ} := by
      have h3 := sub_mem h1 h2
      rwa [add_sub_cancel_left] at h3
    have hzero : κ = 0 := (Submodule.disjoint_def.mp h) κ hκ' hκ
    apply hy
    rw [hzero, add_zero]; exact ht
  · intro h
    rw [Submodule.disjoint_def]
    intro x hx hxk
    obtain ⟨t, ht, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hz
    by_cases ha : a = 0
    · subst ha
      have ht0 : t = 0 := by
        apply (Submodule.disjoint_def.mp hT) t ht
        simpa using hxk
      simp [ht0]
    · exfalso
      apply h
      have hy' : y = a⁻¹ • (t + a • y) - a⁻¹ • t := by
        rw [smul_add, smul_smul, inv_mul_cancel₀ ha, one_smul]; abel
      rw [hy']
      exact sub_mem (mem_sup_right (smul_mem _ _ hxk)) (mem_sup_left (smul_mem _ _ ht))

end Star

section Pencil

/-- The determinant is affine along a pencil: one column replaced by `u + a • v`. -/
theorem det_pencil {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]
    (M : Matrix n n R) (j : n) (u v : n → R) (a : R) :
    (M.updateCol j (u + a • v)).det = (M.updateCol j u).det + a * (M.updateCol j v).det := by
  rw [Matrix.det_updateCol_add, Matrix.det_updateCol_smul]

/-- Two failures on a pencil force all: an affine function with two distinct zeros vanishes identically. -/
theorem pencil_two_failures {F : Type*} [Field F] (d0 d1 a b : F) (hab : a ≠ b)
    (ha : d0 + a * d1 = 0) (hb : d0 + b * d1 = 0) : d0 = 0 ∧ d1 = 0 := by
  have h : (a - b) * d1 = 0 := by
    have e : (a - b) * d1 = (d0 + a * d1) - (d0 + b * d1) := by ring
    rw [e, ha, hb, sub_zero]
  have hd1 : d1 = 0 := by
    rcases mul_eq_zero.mp h with h' | h'
    · exact absurd (sub_eq_zero.mp h') hab
    · exact h'
  refine ⟨?_, hd1⟩
  rw [hd1] at ha
  simpa using ha

/-- A failure and a success on a pencil: every other member is preserved. -/
theorem pencil_rest_preserved {F : Type*} [Field F] (d0 d1 a b c : F)
    (ha : d0 + a * d1 = 0) (hb : d0 + b * d1 ≠ 0) (hca : c ≠ a) : d0 + c * d1 ≠ 0 := by
  intro hc
  obtain ⟨h0, h1⟩ := pencil_two_failures d0 d1 a c (Ne.symm hca) ha hc
  apply hb
  rw [h0, h1]; simp

end Pencil

section Shadow

open Finset

/-- Energy of a shadow.  `g = M δ` is the shadow of `δ`, `a = Mᵀ g`; if `M a = lam • g` with `lam ≥ 0`,
then `Σ g² ≤ lam Σ δ²`.  (In the report `M` is the incidence of planes in 3-spaces and `lam = q² [n-4]`.) -/
theorem shadow_energy_le {P T : Type*} [Fintype P] [Fintype T] (M : T → P → ℚ) (δ a : P → ℚ) (g : T → ℚ)
    (lam : ℚ) (hlam : 0 ≤ lam) (hg : ∀ t, g t = ∑ u, M t u * δ u) (ha : ∀ u, a u = ∑ t, M t u * g t)
    (h : ∀ t, ∑ u, M t u * a u = lam * g t) : ∑ t, g t ^ 2 ≤ lam * ∑ u, δ u ^ 2 := by
  have h1 : ∑ t, g t ^ 2 = ∑ u, δ u * a u := by
    calc ∑ t, g t ^ 2 = ∑ t, ∑ u, g t * (M t u * δ u) := by
          refine Finset.sum_congr rfl (fun t _ => ?_)
          rw [sq, ← Finset.mul_sum, ← hg t]
      _ = ∑ u, ∑ t, g t * (M t u * δ u) := Finset.sum_comm
      _ = ∑ u, δ u * a u := by
          refine Finset.sum_congr rfl (fun u _ => ?_)
          rw [ha u, Finset.mul_sum]
          exact Finset.sum_congr rfl (fun t _ => by ring)
  have h2 : ∑ u, a u ^ 2 = lam * ∑ t, g t ^ 2 := by
    calc ∑ u, a u ^ 2 = ∑ u, ∑ t, a u * (M t u * g t) := by
          refine Finset.sum_congr rfl (fun u _ => ?_)
          rw [sq, ← Finset.mul_sum, ← ha u]
      _ = ∑ t, ∑ u, a u * (M t u * g t) := Finset.sum_comm
      _ = ∑ t, g t * (lam * g t) := by
          refine Finset.sum_congr rfl (fun t _ => ?_)
          rw [← h t, Finset.mul_sum]
          exact Finset.sum_congr rfl (fun u _ => by ring)
      _ = lam * ∑ t, g t ^ 2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun t _ => by ring)
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ δ a
  rw [← h1, h2] at cs
  have hG : 0 ≤ ∑ t, g t ^ 2 := Finset.sum_nonneg (fun t _ => sq_nonneg _)
  have hD : 0 ≤ ∑ u, δ u ^ 2 := Finset.sum_nonneg (fun u _ => sq_nonneg _)
  rcases hG.eq_or_lt with h0 | hpos
  · rw [← h0]; exact mul_nonneg hlam hD
  · have h5 : (∑ t, g t ^ 2) * (∑ t, g t ^ 2) ≤ (∑ t, g t ^ 2) * (lam * ∑ u, δ u ^ 2) := by
      nlinarith [cs]
    exact le_of_mul_le_mul_left h5 hpos

end Shadow

section Signs

/-- A positive main term beats the correction: `0 < p (φ - p) - c v` when `v ≤ p (1 - p)` and `c (1 - p) < φ - p`. -/
theorem cov_sign_pos (p phi c v : ℚ) (hp : 0 < p) (hv : v ≤ p * (1 - p)) (hc : 0 ≤ c)
    (h : c * (1 - p) < phi - p) : 0 < p * (phi - p) - c * v := by
  have h1 : c * v ≤ c * (p * (1 - p)) := mul_le_mul_of_nonneg_left hv hc
  have h2 : p * (c * (1 - p)) < p * (phi - p) := mul_lt_mul_of_pos_left h hp
  nlinarith [h1, h2]

/-- A negative main term beats the correction: `p (φ - p) + c v < 0` when `v ≤ p (1 - p)` and `c (1 - p) < p - φ`. -/
theorem cov_sign_neg (p phi c v : ℚ) (hp : 0 < p) (hv : v ≤ p * (1 - p)) (hc : 0 ≤ c)
    (h : c * (1 - p) < p - phi) : p * (phi - p) + c * v < 0 := by
  have h1 : c * v ≤ c * (p * (1 - p)) := mul_le_mul_of_nonneg_left hv hc
  have h2 : p * (c * (1 - p)) < p * (p - phi) := mul_lt_mul_of_pos_left h hp
  nlinarith [h1, h2]

end Signs

end Aard
