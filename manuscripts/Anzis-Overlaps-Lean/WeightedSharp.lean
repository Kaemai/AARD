import WeightedRun

/-! The exact weighted correction for a run. -/

noncomputable section
open Finset Matrix
open scoped Classical
namespace Anzis.Weighted

variable {K : Type} [Field K] [Fintype K] {m k p : ℕ}

lemma top_bound (A : Matrix (↥(initial m)) (Fin k) K)
    (ne : (lines A (terminal m)).Nonempty) :
    order K^(Fintype.card (↥(initial m)) - A.rank) ≤
      order K * (lines A (terminal m)).card := by
  let t := terminal m
  obtain ⟨f,hf⟩ := ne
  obtain ⟨⟨ht,_⟩,hz⟩ := mem_lines.mp hf
  let W := LinearMap.ker A.vecMulLinear
  let g (v : W) := v.val + (1-v.val t) • f
  have hg (v : W) : g v ∈ lines A t := by
    apply mem_lines.mpr
    refine ⟨⟨?_,fun j hj => False.elim (not_lt.mpr (old_max j) hj)⟩,?_⟩
    · simp only [g, t, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ht]
      ring
    · have he : A.vecMulLinear v.val = 0 := v.property
      unfold g
      rw [map_add,map_smul,he,hz,smul_zero,add_zero]
  let emb (v : W) : K × ↥(lines A t) := (v.val t,⟨g v,hg v⟩)
  have inj : Function.Injective emb := by
    intro a b e
    have h1 : a.val t = b.val t := congrArg Prod.fst e
    have h2 : g a = g b := congrArg (fun z => z.2.val) e
    apply Subtype.ext
    unfold g at h2
    rw [h1] at h2
    exact add_right_cancel h2
  have hb := Fintype.card_le_of_injective emb inj
  have dim : Module.finrank K W = Fintype.card (↥(initial m)) - A.rank := by
    have h := A.vecMulLinear.finrank_range_add_finrank_ker
    rw [Module.finrank_pi, ← Matrix.mulVecLin_transpose, ← Matrix.rank,
      Matrix.rank_transpose, Matrix.mulVecLin_transpose] at h
    unfold W
    omega
  rw [Module.card_eq_pow_finrank (K:=K) (V:=W), dim, Fintype.card_prod, Fintype.card_coe (lines A t)] at hb
  unfold order
  exact_mod_cast hb


lemma all_partners (m : ℕ) :
    partners (m+1) (terminal m) = univ.erase (terminal m) := by
  ext j
  have hj : j.val ≤ m := old_le j
  have hne : j ≠ terminal m ↔ j.val < m := by
    refine ⟨fun h => lt_of_le_of_ne hj (fun he => h (Subtype.ext he)), ?_⟩
    intro h e
    exact h.ne (congrArg Subtype.val e)
  simp only [partners, mem_filter, mem_univ, true_and, mem_erase, and_true, hne]
  change (j.val < m ∧ j.val + (m+1-m) ∈ range (m+1)) ↔ j.val < m
  rw [mem_range]
  omega

lemma run_point (hk : m+1 ≤ k) (x : Inputs K k (m+1)) :
    weight (rows (initial m) k p x) (lastRow k p (m+1) x) ≤
      order K * ∑ f ∈ labels K (terminal m) (univ.erase (terminal m)),
        bit (∀ l ∈ range (k+1), output p f l x = 0) := by
  let A := rows (initial m) k p x
  let Y := lastRow k p (m+1) x
  let t := terminal m
  let T := labels K t (univ.erase t)
  let test := fun f : ↥(initial m) → K => ∀ l ∈ range (k+1), output p f l x = 0
  change weight A Y ≤ order K * ∑ f ∈ T, bit (test f)
  by_cases h : ¬full A ∧ dep A Y
  · rw [weight, bit_true h, mul_one]
    have sub : lines A t ⊆ T.filter test := by
      intro f hf
      obtain ⟨⟨he,_⟩,hf'⟩ := mem_lines.mp hf
      refine mem_filter.mpr ⟨mem_labels.mpr ⟨he,?_⟩,?_⟩
      · exact fun j hj h' => False.elim (h' (mem_erase.mpr ⟨hj,mem_univ _⟩))
      · exact fun l hl => extends_one hk x h.2 f hf' l (Nat.le_of_lt_succ (mem_range.mp hl))
    refine le_trans (top_bound A (terminal_exists hk x h.2 h.1)) ?_
    apply mul_le_mul_of_nonneg_left _ (order_pos K).le
    have br (f : ↥(initial m) → K) : bit (test f) =
        (if test f then (1:ℚ) else 0) := by
      by_cases ht : test f <;> simp only [ht,bit,if_true,if_false]
    rw [sum_congr rfl (fun f _ => br f), sum_boole]
    exact_mod_cast card_le_card sub
  rw [weight, bit_false h, mul_zero]
  exact mul_nonneg (order_pos K).le (sum_nonneg (fun _ _ => bit_nonneg _))

lemma consecutive_upper (K : Type) [Field K] [Fintype K] (m k p : ℕ)
    (hk : m+1 ≤ k) (hp : p ≤ m) :
    J K (initial m) k p (m+1) ≤ order K * (order K ^ m * (order K)⁻¹ ^ (k+1)) := by
  let t := terminal m
  let T := labels K t (univ.erase t)
  let g := fun (f : ↥(initial m) → K) (x : Inputs K k (m+1)) =>
    bit (∀ l ∈ range (k+1), output p f l x = 0)
  have cost (f : ↥(initial m) → K) (hf : f ∈ T) :
      avg (g f) = (order K)⁻¹ ^ (k+1) := by
    have hm := label_monic hf (fun j hj => lt_of_le_of_ne (old_max j) (mem_erase.mp hj).1)
    have e := triangular (range (k+1)) (output (n:=m+1+k) p f) (fun l a => bump (m+l) a)
      (by
        intro l hl x a
        rw [mem_range] at hl
        apply fresh_output hm x a hp
        change m+l < m+1+k
        omega)
      (fun _ _ _ _ hlt x a => previous_output hm x a hlt)
    rw [card_range] at e
    exact e
  have c : (T.card : ℚ) = order K ^ m := by
    rw [show (T.card : ℚ) = _ from labels_card K (not_mem_erase t univ)]
    simp [initial]
  have h := avg_mono _ _ (fun x : Inputs K k (m+1) => run_point (p:=p) hk x)
  rw [avg_smul] at h
  have a := sum_avg T g
  rw [sum_congr rfl cost, sum_const, nsmul_eq_mul, c] at a
  rw [a]
  exact h


/-- Sharpness at the end of a run, including rectangular windows. -/
theorem consecutive (K : Type) [Field K] [Fintype K] (m k p : ℕ)
    (hk : m+1 ≤ k) (hp : p ≤ m) :
    J K (initial m) k p (m+1) = (order K)⁻¹ ^ (k-m) := by
  have hs : ∀ i ∈ initial m, i < m+1 := fun _ h => mem_range.mp h
  have h := shifted_cutoff K k p (m+1) hs (terminal m) hp
  have low : (order K)^(m+1) * (order K)⁻¹ ^ (k+1) ≤ J K (initial m) k p (m+1) := by
    have hi : earlier p (terminal m) ⊆ partners (m+1) (terminal m) := by
      rw [all_partners]
      intro j hj
      exact mem_erase.mpr ⟨(mem_filter.mp hj).2.1.ne, mem_univ _⟩
    have hc : (partners (m+1) (terminal m)).card = m := by
      rw [all_partners]
      simp [initial]
    have hl : later (terminal m) = ∅ := by
      apply eq_empty_iff_forall_not_mem.mpr
      intro i h
      exact not_lt.mpr (old_max i) (mem_filter.mp h).2
    rw [cutoff, hl, sum_empty, mul_zero, add_zero, w, inter_eq_left.mpr hi,
      sub_self, zero_mul, add_zero, hc,
      show min k (m+1-(terminal m).val) = 1 by change min k (m+1-m) = 1; omega,
      ← mul_assoc, ← pow_succ'] at h
    exact h
  have ub := consecutive_upper K m k p hk hp
  rw [← mul_assoc, ← pow_succ'] at ub
  rw [le_antisymm ub low]
  conv_lhs => rhs; rw [show k+1 = m+1+(k-m) by omega, pow_add]
  rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ (order_pos K).ne', one_pow, one_mul]

/-- In the square case the last eligible cutoff gives exactly t². -/
theorem consecutive_square (K : Type) [Field K] [Fintype K] (m p : ℕ) (hp : p ≤ m) :
    J K (initial m) (m+2) p (m+1) = (order K)⁻¹ ^ 2 := by
  rw [consecutive K m (m+2) p (by omega) hp, show m+2-m = 2 by omega]

end Anzis.Weighted
