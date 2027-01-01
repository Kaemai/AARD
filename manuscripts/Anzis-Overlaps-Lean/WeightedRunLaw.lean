import WeightedSharp

/-! From the exact dependent mass to the two full-rank probabilities. -/

noncomputable section
open Finset Matrix
namespace Anzis.Weighted

variable {K : Type} [Field K] [Fintype K]

omit [Fintype K] in
private lemma runExtend (m k p : ℕ) (x : Inputs K k m) :
    full (rows (range (m+1)) k p x) ↔
    full (after (rows (range m) k p x) (lastRow k p m x)) := by
  let f : Option ↥(range m) → ↥(range (m+1))
    | none => ⟨m, mem_range.mpr (by omega)⟩
    | some i => ⟨i.val,mem_range.mpr (by have := mem_range.mp i.property; omega)⟩
  have bij : Function.Bijective f := by
    constructor
    · intro a b e
      have he := congrArg Subtype.val e
      cases a <;> cases b <;> simp only [f] at he
      · rfl
      · rename_i b
        have := mem_range.mp b.property
        omega
      · rename_i a
        have := mem_range.mp a.property
        omega
      · exact congrArg some (Subtype.ext he)
    · rintro ⟨i,hi⟩
      rw [mem_range] at hi
      by_cases e : i = m
      · subst i; exact ⟨none,rfl⟩
      exact ⟨some ⟨i,mem_range.mpr (by omega)⟩,rfl⟩
  let e := Equiv.ofBijective f bij
  unfold full
  rw [← linearIndependent_equiv e]
  have he : (rows (range (m+1)) k p x).row ∘ e =
      (after (rows (range m) k p x) (lastRow k p m x)).row := by
    funext i
    cases i <;> rfl
  rw [he]

private lemma drop_last {n : ℕ} (F : Tape K n → ℚ) :
    avg (fun x : Tape K (n+1) => F (fun i => x i.castSucc)) = avg F := by
  let e := Fin.snocEquiv (fun _ : Fin (n+1) => K)
  let G := fun x : Tape K (n+1) => F (fun i => x i.castSucc)
  have h (a : K) (v : Tape K n) : G (e (a,v)) = F v := by
    change F (fun i : Fin n => Fin.snoc (α:=fun _ => K) v a i.castSucc) = F v
    simp
  change avg G = avg F
  unfold avg
  rw [← Equiv.sum_comp e G, Fintype.sum_prod_type]
  simp_rw [h]
  rw [sum_const, card_univ, nsmul_eq_mul]
  simp only [Tape, Fintype.card_fun, Fintype.card_fin, pow_succ, Nat.cast_mul]
  have hc : (Fintype.card K : ℚ) ≠ 0 := (order_pos K).ne'
  field_simp
  ring

lemma run_prefix (K : Type) [Field K] [Fintype K] (m k p : ℕ) :
    P K (range (m+1)) k p (m+1) = Q K (range m) k p m := by
  unfold P Q Inputs
  rw [Nat.succ_add]
  conv_rhs => rw [← drop_last]
  apply avg_congr
  intro x
  let v := fun i : Fin (m+k) => x i.castSucc
  have e : rows (range (m+1)) k p x = rows (range (m+1)) k p v := by
    funext i j
    have hi := mem_range.mp i.property
    have h : i.val+j.val < m+k := by omega
    have h' : i.val+j.val < m+k+1 := by omega
    simp only [rows, read, dif_pos h, dif_pos h', v]
    rfl
  rw [e, runExtend]

lemma run_probability (K : Type) [Field K] [Fintype K] (m k p : ℕ)
    (hm : m ≤ k) (hp : p ≤ m) :
    Q K (range m) k p m = 1 - (order K)⁻¹ ^ (k-m) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have hs : ∀ i ∈ range m, i < m := fun _ h => mem_range.mp h
    rw [weighted_identity _ _ _ _ K hs hp (by simpa using hm), card_range]
    by_cases e : p = m
    · have ha : P K (range m) k p m = 1 := by
        have point (x : Inputs K k m) : bit (full (rows (range m) k p x)) = 1 :=
          bit_true (prescribed_full (hp.trans hm) (by rw [e]; exact hs) x)
        exact (avg_congr _ _ point).trans (avg_const 1)
      have hj : J K (range m) k p m = 0 := by
        apply le_antisymm _ (J_nonneg _ _ _ _ _)
        apply le_of_not_gt
        intro hpos
        obtain ⟨i,hi,hpi⟩ := (positive_iff K _ k p m (hp.trans hm) hs).mp hpos
        have := hs i hi
        omega
      rw [ha,hj,add_zero]
    cases m with
    | zero => omega
    | succ m =>
      have hpm : p ≤ m := by omega
      rw [run_prefix, ih m (by omega) (by omega) hpm, ← show initial m = range (m+1) by rfl,
        consecutive K m k p hm hpm]
      ring

theorem run_square (K : Type) [Field K] [Fintype K] (m p : ℕ) (hp : p ≤ m) :
    P K (initial m) (m+2) p (m+1) = 1 - (order K)⁻¹ ^ 2 ∧
    Q K (initial m) (m+2) p (m+1) = 1 - (order K)⁻¹ ∧
    J K (initial m) (m+2) p (m+1) = (order K)⁻¹ ^ 2 := by
  refine ⟨?_,?_,consecutive_square K m p hp⟩
  · rw [initial, run_prefix, run_probability K m (m+2) p (by omega) hp,
      show m+2-m = 2 by omega]
  · rw [initial, run_probability K (m+1) (m+2) p (by omega) (by omega),
      show m+2-(m+1) = 1 by omega, pow_one]

end Anzis.Weighted
