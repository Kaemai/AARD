/-
AARD mechanisms, addendum: the cost of recovery by stacking (R36).
Produced using Claude to execute and run the generator architecture built by Kareem Ibrahem.

A stack of members recovers `W` when their kernels on `W` have intersection `0`. Write `A` for the common
kernel of a set of members and `L` for the kernel of one more member; the gain of adding it is
`dim A - dim (A ⊓ L)`.

* `stack_gain_antitone`  the gain of a member can only fall as the stack grows: for `B ≤ A`,
                         `dim B - dim (B ⊓ L) ≤ dim A - dim (A ⊓ L)`, written without subtraction. This is the
                         submodularity of `f(S) = dim W - dim (common kernel of S)`.
* `price_bound`          if every member of a set costs at least `π` per unit of rank and the ranks add up
                         to at least `k`, the set costs at least `π k`.
-/
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace Aard

open Module

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- **Diminishing gains.** For subspaces `B ≤ A` and `L`, the drop in dimension on meeting `L` is at
least as large for `A` as for `B`. With `A`, `B` the common kernels of a stack and of a larger stack,
and `L` the kernel of a further member, this is the submodularity of the rank of a stack. -/
theorem stack_gain_antitone (A B L : Submodule K V) (h : B ≤ A) :
    finrank K B + finrank K (A ⊓ L : Submodule K V) ≤ finrank K A + finrank K (B ⊓ L : Submodule K V) := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq A L
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq B L
  have h3 : finrank K (B ⊔ L : Submodule K V) ≤ finrank K (A ⊔ L : Submodule K V) :=
    Submodule.finrank_mono (sup_le_sup_right h L)
  omega

/-- **Price bound.** If each member `i` of a finite set costs at least `π` times its rank `r i`, and the
ranks add up to at least `k`, then the set costs at least `π * k`. -/
theorem price_bound {ι : Type*} (s : Finset ι) (c : ι → ℚ) (r : ι → ℕ) (π : ℚ) (k : ℕ)
    (hπ : 0 ≤ π) (hc : ∀ i ∈ s, π * (r i : ℚ) ≤ c i) (hk : k ≤ ∑ i ∈ s, r i) :
    π * (k : ℚ) ≤ ∑ i ∈ s, c i := by
  have hcast : ((∑ i ∈ s, r i : ℕ) : ℚ) = ∑ i ∈ s, (r i : ℚ) := Nat.cast_sum s r
  have hk' : (k : ℚ) ≤ ∑ i ∈ s, (r i : ℚ) := by
    rw [← hcast]; exact_mod_cast hk
  calc π * (k : ℚ) ≤ π * ∑ i ∈ s, (r i : ℚ) := mul_le_mul_of_nonneg_left hk' hπ
    _ = ∑ i ∈ s, π * (r i : ℚ) := by rw [Finset.mul_sum]
    _ ≤ ∑ i ∈ s, c i := Finset.sum_le_sum hc

end Aard
