import WeightedPositive

/-! Counting monic kernel lines at a fixed cutoff by translation. The maps
use every leading coefficient at the cutoff, and nonzero ones above it. -/

noncomputable section
open Finset Matrix
open scoped Classical
namespace Anzis.Weighted

variable {K : Type} [Field K] [Fintype K] {S : Finset ℕ} {k : ℕ}

def monicAt (i : ↥S) (f : ↥S → K) : Prop :=
  f i = 1 ∧ ∀ j : ↥S, i < j → f j = 0

def lines (A : Matrix (↥S) (Fin k) K) (i : ↥S) : Finset (↥S → K) :=
  univ.filter fun f => monicAt i f ∧ A.vecMulLinear f = 0

lemma mem_lines {A : Matrix (↥S) (Fin k) K} {i : ↥S} {f : ↥S → K} :
    f ∈ lines A i ↔ monicAt i f ∧ A.vecMulLinear f = 0 := by
  simp [lines]

def hits (A : Matrix (↥S) (Fin k) K) (Y : Fin k → K) (i : ↥S) : ℚ :=
  (lines A i).card * bit (dep A Y)

def later (u : ↥S) : Finset (↥S) := univ.filter fun i => u < i

lemma line_packing (A : Matrix (↥S) (Fin k) K) (u : ↥S) :
    Fintype.card K * (lines A u).card +
      (Fintype.card K - 1) * ∑ i ∈ later u, (lines A i).card ≤
      (univ.filter fun f => A.vecMulLinear f = 0).card := by
  let C := fun i : ↥S => if i = u then (univ : Finset K) else univ.erase 0
  let w := fun i => if h : (lines A i).Nonempty then h.choose else 0
  have hw (i : ↥S) (f : ↥S → K) (hf : f ∈ lines A i) : w i ∈ lines A i := by
    have hn : (lines A i).Nonempty := ⟨f,hf⟩
    simpa only [w, dif_pos hn] using hn.choose_spec
  let T := fun (i : ↥S) (a : K × (↥S → K)) => a.2 + (a.1-1) • w i
  let F := fun i => ((C i) ×ˢ (lines A i)).image (T i)
  have top (i : ↥S) (a : K × (↥S → K)) (ha : a.2 ∈ lines A i) : T i a i = a.1 := by
    have hf := (mem_lines.mp ha).1.1
    have hg := (mem_lines.mp (hw i a.2 ha)).1.1
    simp only [T, Pi.add_apply, Pi.smul_apply, hf, hg, smul_eq_mul]
    ring
  have cc (i : ↥S) : (F i).card = (C i).card * (lines A i).card := by
    unfold F
    rw [← card_product]
    apply card_image_iff.mpr
    intro a ha b hb e
    have he := congrFun e i
    rw [top i a (mem_product.mp ha).2, top i b (mem_product.mp hb).2] at he
    refine Prod.ext he ?_
    dsimp [T] at e
    rw [he] at e
    exact add_right_cancel e
  let R := insert u (later u)
  have dis (i j : ↥S) (hi : i ∈ R) (hij : i < j) : Disjoint (F i) (F j) := by
    have hju : j ≠ u := by
      intro e
      subst j
      rcases mem_insert.mp hi with hi | hi
      · exact hij.ne hi
      · exact not_le.mpr (mem_filter.mp hi).2 hij.le
    apply disjoint_left.mpr
    intro g hg hg'
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hg
    obtain ⟨b, hb, e⟩ := mem_image.mp hg'
    obtain ⟨_, ha⟩ := mem_product.mp ha
    obtain ⟨hb0, hb⟩ := mem_product.mp hb
    have zero : T i a j = 0 := by
      have hf := (mem_lines.mp ha).1.2 j hij
      have hg := (mem_lines.mp (hw i a.2 ha)).1.2 j hij
      simp [T,hf,hg]
    have eq := congrFun e j
    rw [top _ _ hb, zero] at eq
    simp [C,hju,eq] at hb0
  have pair : (↑R : Set (↥S)).PairwiseDisjoint F := by
    intro i hi j hj hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact dis i j hi hlt
    · exact (dis j i hj hlt).symm
  have sub : R.biUnion F ⊆ univ.filter fun f => A.vecMulLinear f = 0 := by
    apply biUnion_subset.mpr
    intro i _ g hg
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hg
    have hf := (mem_product.mp ha).2
    have he := (mem_lines.mp hf).2
    have he' := (mem_lines.mp (hw i a.2 hf)).2
    apply mem_filter.mpr
    exact ⟨mem_univ _, by unfold T; rw [map_add, map_smul, he, he',
      smul_zero, add_zero]⟩
  have bound := card_le_card sub
  have hu : u ∉ later u := by simp [later]
  rw [card_biUnion pair, show R = insert u (later u) from rfl, sum_insert hu, cc,
    show (C u).card = Fintype.card K by simp [C]] at bound
  refine le_trans (le_of_eq ?_) bound
  rw [mul_sum]
  congr 1
  apply sum_congr rfl
  intro i hi
  have hn : i ≠ u := (mem_filter.mp hi).2.ne'
  rw [cc, show (C i).card = Fintype.card K - 1 by simp [C,hn]]


lemma point_cutoff (A : Matrix (↥S) (Fin k) K) (Y : Fin k → K) (u : ↥S) :
    order K * hits A Y u + (order K - 1) * (∑ i ∈ later u, hits A Y i) ≤
      weight A Y := by
  by_cases hd : dep A Y
  · by_cases hf : full A
    · have h0 (i : ↥S) : lines A i = ∅ := by
        apply eq_empty_iff_forall_not_mem.mpr
        intro f h
        obtain ⟨⟨ht,_⟩,hz⟩ := mem_lines.mp h
        have hinj : Function.Injective A.vecMulLinear := Matrix.vecMul_injective_iff.mpr hf
        have hzero : f = 0 := hinj (hz.trans (map_zero _).symm)
        simp [hzero] at ht
      simp [hits,h0,weight,hf]
    have h := Nat.cast_le (α := ℚ) |>.mpr (line_packing A u)
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub Fintype.card_pos,
      Nat.cast_one, Nat.cast_sum] at h
    have count := count_representations A 0
    have hd0 : dep A 0 := zero_mem _
    rw [full_after, bit_false hf, bit_false (fun hc => hf hc.1), weight,
      bit_true (And.intro hf hd0), mul_one, sub_self, zero_add] at count
    rw [← sum_boole] at h
    have branch (f : ↥S → K) : (if A.vecMulLinear f = 0 then (1 : ℚ) else 0) =
        bit (A.vecMulLinear f = 0) := by by_cases e : A.vecMulLinear f = 0 <;> simp only [e, bit, if_true, if_false]
    rw [sum_congr rfl (fun f _ => branch f), count] at h
    simpa only [hits, weight, bit_true hd, bit_true (And.intro hf hd), mul_one, order] using h
  · simp [hits, weight,hd]

end Anzis.Weighted
