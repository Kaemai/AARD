import WeightedCutoff

/-! Two disjoint families of monic relations and their weights. -/

noncomputable section
open Finset Matrix
open scoped Classical
namespace Anzis.Weighted

variable {S : Finset ℕ} {k : ℕ}

def partners (y : ℕ) (i : ↥S) : Finset (↥S) :=
  univ.filter fun j => j < i ∧ j.val + (y-i.val) ∈ S

def earlier (p : ℕ) (i : ↥S) : Finset (↥S) :=
  univ.filter fun j => j < i ∧ p ≤ j.val

def labels (K : Type) [Field K] [Fintype K] (i : ↥S) (T : Finset (↥S)) :
    Finset (↥S → K) :=
  univ.filter fun f => f i = 1 ∧ ∀ j, j ≠ i → j ∉ T → f j = 0

variable {K : Type} [Field K] [Fintype K] {i : ↥S} {T : Finset (↥S)}

lemma mem_labels {f : ↥S → K} :
    f ∈ labels K i T ↔ f i = 1 ∧ ∀ j, j ≠ i → j ∉ T → f j = 0 := by
  simp [labels]

lemma label_monic {f : ↥S → K} (hf : f ∈ labels K i T) (ht : ∀ j ∈ T, j < i) :
    monicAt i f := by
  obtain ⟨h1,h0⟩ := mem_labels.mp hf
  exact ⟨h1, fun j hj => h0 j hj.ne' fun h => (ht j h).asymm hj⟩

lemma labels_card (K : Type) [Field K] [Fintype K] (hi : i ∉ T) :
    ((labels K i T).card : ℚ) = order K ^ T.card := by
  let e : ↥(labels K i T) ≃ (↥T → K) := {
    toFun := fun f j => f.val j
    invFun := fun a => ⟨(fun j => if h : j ∈ T then a ⟨j,h⟩ else if j = i then 1 else 0),
      mem_labels.mpr ⟨by simp [hi], fun j hj hn => by simp [hn,hj]⟩⟩
    left_inv := by
      intro f
      obtain ⟨h1,h0⟩ := mem_labels.mp f.property
      apply Subtype.ext
      funext j
      by_cases h : j ∈ T
      · simp [h]
      by_cases he : j = i
      · subst j; simp [h1,hi]
      simp [h,he,h0 j he h]
    right_inv := by
      intro a
      funext j
      simp [j.property]
  }
  have h := Fintype.card_congr e
  rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_coe] at h
  rw [h, Nat.cast_pow, order]

lemma leftover_card (K : Type) [Field K] [Fintype K] (i : ↥S) (T U : Finset (↥S))
    (hu : i ∉ U) :
    ((labels K i U \ labels K i T).card : ℚ) =
      order K ^ U.card - order K ^ (U ∩ T).card := by
  have inter : labels K i U ∩ labels K i T = labels K i (U ∩ T) := by
    ext f
    simp only [mem_inter, mem_labels]
    constructor
    · rintro ⟨⟨h1,h0⟩,⟨_,h0'⟩⟩
      refine ⟨h1, fun j hj h => ?_⟩
      by_cases hh : j ∈ U
      · exact h0' j hj fun ht => h ⟨hh,ht⟩
      exact h0 j hj hh
    · rintro ⟨h1,h0⟩
      exact ⟨⟨h1, fun j hj h => h0 j hj fun hc => h hc.1⟩,
             ⟨h1, fun j hj h => h0 j hj fun hc => h hc.2⟩⟩
  have e := card_sdiff_add_card_inter (labels K i U) (labels K i T)
  rw [inter] at e
  have hint : i ∉ U ∩ T := fun h => hu (mem_inter.mp h).1
  rw [← labels_card K hu, ← labels_card K hint, eq_sub_iff_add_eq, ← Nat.cast_add, e]


def coupled (p y : ℕ) (f : ↥S → K) (x : Inputs K k y) : ℚ :=
  bit ((rows S k p x).vecMulLinear f = 0 ∧ dep (rows S k p x) (lastRow k p y x))

lemma dominated (A : Matrix (↥S) (Fin k) K) (Y : Fin k → K) (i : ↥S)
    (D : Finset (↥S → K)) (h : ∀ f ∈ D, monicAt i f) :
    ∑ f ∈ D, bit (A.vecMulLinear f = 0 ∧ dep A Y) ≤ hits A Y i := by
  have hs : D.filter (fun f => A.vecMulLinear f = 0) ⊆ lines A i := by
    intro f hf
    obtain ⟨hf,he⟩ := mem_filter.mp hf
    exact mem_lines.mpr ⟨h f hf, he⟩
  have hb : (∑ f ∈ D, bit (A.vecMulLinear f = 0)) ≤ ((lines A i).card : ℚ) := by
    have hw (f : ↥S → K) : bit (A.vecMulLinear f = 0) =
        (if A.vecMulLinear f = 0 then (1 : ℚ) else 0) := by
      by_cases e : A.vecMulLinear f = 0 <;> simp only [e, bit, if_true, if_false]
    rw [sum_congr rfl (fun f _ => hw f), sum_boole]
    exact_mod_cast card_le_card hs
  simp only [bit_and, ← sum_mul, hits]
  exact mul_le_mul_of_nonneg_right hb (bit_nonneg _)

def w (K : Type) [Fintype K] (k p y : ℕ) (i : ↥S) : ℚ :=
  order K ^ (partners y i).card * (order K)⁻¹ ^ (k + min k (y-i.val)) +
  (order K ^ (earlier p i).card - order K ^ (earlier p i ∩ partners y i).card) *
    (order K)⁻¹ ^ (2*k)

end Anzis.Weighted
