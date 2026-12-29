import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
Monotonicity of balanced block counts under inclusion of trial spaces.

The input certificates give the capacity min-max equalities at every threshold.
The exchange algorithm constructing these certificates is a manuscript argument.
-/
namespace Edmonds.Profile

open Module

variable {ι : Type} [Fintype ι]

/-- Total number of selected rows above the per-block capacity r. -/
def excess (c : ι → ℕ) (r : ℕ) : ℕ := ∑ i, (c i - r)

/-- Number of blocks with more than r selected rows. -/
def tail (c : ι → ℕ) (r : ℕ) : ℕ := (Finset.univ.filter fun i => r < c i).card

/-- The excess at every capacity equals the maximum of dim(A) minus r times |A|.
We state the equality without signed subtraction. -/
def Balanced (dim : Finset ι → ℕ) (c : ι → ℕ) : Prop :=
  ∀ r : ℕ, (∀ A, dim A ≤ excess c r + r * A.card) ∧
    ∃ A, dim A = excess c r + r * A.card

theorem excess_step (c : ι → ℕ) (r : ℕ) :
    excess c r = excess c (r + 1) + tail c r := by
  unfold excess tail
  rw [Finset.card_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  split <;> omega

variable [DecidableEq ι]

/-- Compare maximizers for the smaller space at r and the larger space at r+1.
Their intersection and union give the two missing bounds. -/
theorem tail_mono {u v : Finset ι → ℕ} {a b : ι → ℕ}
    (mix : ∀ I J, u I + v J ≤ v (I ∪ J) + u (I ∩ J))
    (ha : Balanced u a) (hb : Balanced v b) (r : ℕ) :
    tail a r ≤ tail b r := by
  obtain ⟨I, hI⟩ := (ha r).2
  obtain ⟨J, hJ⟩ := (hb (r + 1)).2
  have hm := mix I J
  have hU := (hb r).1 (I ∪ J)
  have hD := (ha (r + 1)).1 (I ∩ J)
  have hc := congrArg (fun k : ℕ => r * k) (Finset.card_union_add_card_inter I J)
  have hsub : (I ∩ J).card ≤ J.card := Finset.card_le_card Finset.inter_subset_right
  simp only [Nat.add_mul, Nat.one_mul] at hD hJ
  simp only [Nat.mul_add] at hc
  have h₁ := excess_step a r
  have h₂ := excess_step b r
  omega

section
variable {K E : Type} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]

/-- Dimension of the part of U supported in the blocks A. -/
noncomputable def supportedDim (W : Finset ι → Submodule K E) (U : Submodule K E)
    (A : Finset ι) : ℕ := finrank K ↥(U ⊓ W A)

omit [Fintype ι] in
/-- The support spaces W must be monotone and preserve intersections. -/
theorem mixed_dim (W : Finset ι → Submodule K E)
    (mono : Monotone W) (meet : ∀ I J, W I ⊓ W J ≤ W (I ∩ J))
    {U V : Submodule K E} (h : U ≤ V) (I J : Finset ι) :
    supportedDim W U I + supportedDim W V J ≤
      supportedDim W V (I ∪ J) + supportedDim W U (I ∩ J) := by
  have hs : (U ⊓ W I) ⊔ (V ⊓ W J) ≤ V ⊓ W (I ∪ J) :=
    sup_le (inf_le_inf h (mono Finset.subset_union_left))
      (inf_le_inf le_rfl (mono Finset.subset_union_right))
  have hi : (U ⊓ W I) ⊓ (V ⊓ W J) ≤ U ⊓ W (I ∩ J) :=
    le_inf (inf_le_left.trans inf_le_left)
      ((le_inf (inf_le_left.trans inf_le_right)
        (inf_le_right.trans inf_le_right)).trans (meet I J))
  unfold supportedDim
  rw [← Submodule.finrank_sup_add_finrank_inf_eq]
  exact Nat.add_le_add (Submodule.finrank_mono hs) (Submodule.finrank_mono hi)

/-- For nested spaces, the number of over-capacity blocks cannot decrease. -/
theorem counts_mono (W : Finset ι → Submodule K E)
    (mono : Monotone W) (meet : ∀ I J, W I ⊓ W J ≤ W (I ∩ J))
    {U V : Submodule K E} (h : U ≤ V) {a b : ι → ℕ}
    (ha : Balanced (supportedDim W U) a) (hb : Balanced (supportedDim W V) b)
    (r : ℕ) : tail a r ≤ tail b r :=
  tail_mono (mixed_dim W mono meet h) ha hb r
end

end Edmonds.Profile

#print axioms Edmonds.Profile.counts_mono
