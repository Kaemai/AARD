import WeightedEndpoint

/-! Theorem 1 and the exact criterion for the Anzis comparison. -/

noncomputable section
open Finset Matrix
namespace Anzis.Weighted

variable (K : Type) [Field K] [Fintype K] (S : Finset ℕ) (k p y : ℕ)

def B (K : Type) [Fintype K] (k : ℕ) : ℚ :=
  ∏ j ∈ range k, (1 - (order K)⁻¹ ^ (j+1))

/-- Theorem 1 in rectangular form, retaining the finite geometric correction. -/
theorem endpoint (δ : ℕ) (hd : 0 < δ) (hg : ∀ i ∈ S, i+δ ≤ y)
    (hp : p ≤ y) (hm : S.card < k) (hpw : p ≤ k) :
    max 0 ((order K)⁻¹ ^ (k-S.card) * (1-P K S k p y) -
      (order K)⁻¹ ^ (1 + min (k-p) δ) + (order K)⁻¹ ^ (k+1)) ≤ J K S k p y := by
  have hS : ∀ i ∈ S, i < y := fun i hi => by have := hg i hi; omega
  have loss := insertion_loss K S k p y δ hd hg hp hm hpw
  rw [weighted_identity S k p y K hS hp hm.le] at loss
  exact max_le (J_nonneg S k p y K) (by linarith)

/-- All three conclusions for the square experiment. The new row may be at
any distance at least δ from all previous starts. Thus δ can be the actual gap.
There is no assumption on the successful prefixes or on their distribution. -/
theorem theorem1 (δ : ℕ) (hd : 0 < δ) (hg : ∀ i ∈ S, i+δ ≤ y)
    (hm : S.card+1 = k) (hp : p < k) :
    Q K S k p y = P K S k p y - (order K)⁻¹ + J K S k p y ∧
    max 0 ((order K)⁻¹ * (1-P K S k p y) -
      (order K)⁻¹ ^ (1 + min (k-p) δ)) ≤ J K S k p y ∧
    (B K k ≤ Q K S k p y ↔ B K k - P K S k p y + (order K)⁻¹ ≤ J K S k p y) := by
  have hS : ∀ i ∈ S, i < y := fun i hi => by have := hg i hi; omega
  have hpy : p ≤ y := by
    have hsub : S ⊆ range y := fun i hi => mem_range.mpr (hS i hi)
    have hb := card_le_card hsub
    rw [card_range] at hb
    omega
  have e := weighted_identity S k p y K hS hpy (by omega)
  have r := endpoint K S k p y δ hd hg hpy (by omega) hp.le
  rw [show k-S.card = 1 by omega, pow_one] at e r
  refine ⟨e, ?_, ?_⟩
  · apply le_trans _ r
    exact max_le_max le_rfl (le_add_of_nonneg_right
      (pow_nonneg (inv_nonneg.mpr (order_pos K).le) _))
  · constructor <;> intro h <;> linarith

end Anzis.Weighted
