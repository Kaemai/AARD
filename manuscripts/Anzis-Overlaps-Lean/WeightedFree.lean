import WeightedLabels

/-! The homogeneous equations for the remaining labels have at most two
windows of outputs. Their rank may be smaller, which only improves the count. -/

noncomputable section
open Finset Matrix
open scoped Classical
namespace Anzis.Weighted

variable {K : Type} [Field K] {S : Finset ℕ} {k p y n : ℕ} {i : ↥S} {f : ↥S → K}

def freeRow (K : Type) [Field K] (k n b : ℕ) :
    Tape K n →ₗ[K] (Fin k → K) :=
  LinearMap.pi fun j : Fin k =>
    if h : b+j.val < n then LinearMap.proj ⟨b+j.val,h⟩ else 0

lemma freeRow_eq {b : ℕ} (hb : p ≤ b) (x : Tape K n) :
    freeRow K k n b x = lastRow k p b x := by
  funext j
  by_cases h : b+j.val < n
  · simp [freeRow, lastRow, read, h, show ¬ b+j.val+1 < p by omega,
      show b+j.val+1 ≠ p by omega]
  simp [freeRow, lastRow, read, h, show ¬ b+j.val+1 < p by omega,
    show b+j.val+1 ≠ p by omega]

variable [Fintype K]

lemma linear_cost (L : Tape K n →ₗ[K] ((Fin k → K) × (Fin k → K))) :
    (order K)⁻¹ ^ (2*k) ≤ avg (fun x => bit (L x = 0)) := by
  have h := count_linear_fiber L 0
  rw [bit_true (zero_mem _), mul_one] at h
  let r := Module.finrank K (LinearMap.range L)
  let d := Module.finrank K (LinearMap.ker L)
  have dim : r+d = n := by
    have e := L.finrank_range_add_finrank_ker
    rw [Module.finrank_pi, Fintype.card_fin] at e
    exact e
  have upper : r ≤ 2*k := by
    have e := (LinearMap.range L).finrank_le
    rw [Module.finrank_prod, Module.finrank_pi, Fintype.card_fin, ← two_mul] at e
    exact e
  have hq := order_pos K
  have hq' := one_lt_order K
  have card : (Fintype.card (Tape K n) : ℚ) = (order K)^n := by
    simp [Tape, order, Fintype.card_fun]
  rw [avg, h, card]
  refine le_trans (pow_le_pow_of_le_one (inv_nonneg.mpr hq.le)
    (inv_le_one_of_one_le₀ hq'.le) upper) ?_
  apply le_of_eq
  change (order K)⁻¹ ^ r = (order K)^d / (order K)^n
  rw [← dim, pow_add, eq_div_iff (mul_pos (pow_pos hq r) (pow_pos hq d)).ne',
    ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hq.ne', one_pow, one_mul]

lemma free_cost (k : ℕ) (hiy : i.val < y) (hp : p ≤ i.val)
    (hf : f ∈ labels K i (earlier p i)) :
    (order K)⁻¹ ^ (2*k) ≤ avg (coupled (k:=k) p y f) := by
  let old := ∑ j : ↥S, f j • freeRow K k (y+k) j.val
  let L := old.prod (freeRow K k (y+k) y)
  refine le_trans (linear_cost L) ?_
  apply avg_mono
  intro x
  have e : old x = (rows S k p x).vecMulLinear f := by
    unfold old
    rw [LinearMap.sum_apply, Matrix.vecMulLinear_apply, Matrix.vecMul_eq_sum]
    apply sum_congr rfl
    intro j _
    rw [LinearMap.smul_apply]
    by_cases hj : p ≤ j.val
    · rw [freeRow_eq hj]
      rfl
    have hne : j ≠ i := by intro h; subst j; contradiction
    have hnot : j ∉ earlier p i := fun h => hj (mem_filter.mp h).2.2
    rw [(mem_labels.mp hf).2 j hne hnot, zero_smul, zero_smul]
  by_cases h : L x = 0
  · have hz := congrArg Prod.fst h
    have hy := congrArg Prod.snd h
    change old x = 0 at hz
    change freeRow K k (y+k) y x = 0 at hy
    rw [e] at hz
    rw [freeRow_eq (hp.trans hiy.le)] at hy
    have hd : dep (rows S k p x) (lastRow k p y x) := by
      rw [hy]
      exact zero_mem _
    rw [bit_true h, coupled, bit_true (And.intro hz hd)]
  rw [bit_false h]
  exact bit_nonneg _

end Anzis.Weighted
