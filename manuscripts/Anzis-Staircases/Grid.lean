import ARV
noncomputable section
open scoped Classical
open Fintype
namespace Anzis
variable {K : Type} [Field K] [Fintype K] {k : ℕ}
variable (T : Aug K k →ₗ[K] Aug K k) (B : Finset (Fin k)) (j : Fin k)

omit [Fintype K] in
theorem splitDom : domainOf K (insert j B) = domainOf K B ⊓ LinearMap.ker (col K j) := by
  ext x
  change (x.2 = 0 ∧ ∀ i ∈ insert j B, x.1 i = 0) ↔
    (x.2 = 0 ∧ ∀ i ∈ B, x.1 i = 0) ∧ x.1 j = 0
  simp [and_assoc, and_comm,and_left_comm]

omit [Fintype K] in
theorem witness (hj : j ∉ B) : ∃ x ∈ domainOf K B, col K j x = 1 := by
  refine ⟨(Pi.single j 1,0), ⟨rfl,?_⟩,Pi.single_eq_same _ _⟩
  intro i hi
  exact Pi.single_eq_of_ne (fun h : i = j => hj (h ▸ hi)) _

theorem domainCard : card (domainOf K B) = card K ^ (k - B.card) := by
  induction B using Finset.induction_on with
  | empty =>
    have ee : domainOf K (∅ : Finset (Fin k)) ≃ E K k :=
      { toFun := fun v => v.val.1
        invFun := fun x => ⟨(x,0),rfl, by simp⟩
        left_inv := fun v => Subtype.ext (Prod.ext rfl v.property.1.symm)
        right_inv := fun _ => rfl }
    rw [card_congr ee, card_fun]
    simp
  | @insert j B hj ih =>
    obtain ⟨e,he,hc⟩ := witness (K := K) B j hj
    have eq := card_X (domainOf K B) (col K j) ⟨e,he,hc⟩
    have aux : card (X (domainOf K B) (col K j)) = card (domainOf K (insert j B)) := by
      rw [splitDom]
      apply card_congr
      refine {
        toFun := fun x => ⟨x.val - e, (domainOf K B).sub_mem x.property.1 he, ?_⟩
        invFun := fun v => ⟨v.val + e, (domainOf K B).add_mem v.property.1 he, ?_⟩
        left_inv := fun _ => Subtype.ext (sub_add_cancel _ _)
        right_inv := fun _ => Subtype.ext (add_sub_cancel_right _ _) }
      · change col K j (x.val - e) = 0
        simp only [map_sub, hc,x.property.2,sub_self]
      · have h0 : col K j v.val = 0 := v.property.2
        simp [hc,h0]
    rw [ih,aux] at eq
    apply Nat.eq_of_mul_eq_mul_right (card_pos (α := K))
    have le := Finset.card_le_univ (insert j B)
    rw [Finset.card_insert_of_not_mem hj,card_fin] at le
    rw [← eq, ← pow_succ, Finset.card_insert_of_not_mem hj]
    congr 1
    omega

theorem sum_card {L : Type} [Fintype L] (p : L → Prop) [DecidablePred p] :
    (∑ x, if p x then 1 else 0) = card {x : L // p x} := by
  rw [Finset.sum_boole, Nat.cast_id, card_subtype]

theorem rotate {α β : Type} [DecidableEq α] [Fintype α] [Fintype β]
    (p : (α → β) → ℕ) (i : α) :
    card β * (∑ x, p x) = ∑ z : β, ∑ x, p (Function.update x i z) := by
  let f : β × (α → β) → β × (α → β) := fun t => (t.2 i,Function.update t.2 i t.1)
  let e : β × (α → β) ≃ β × (α → β) :=
    { toFun := f
      invFun := f
      left_inv := by intro t; simp [f]
      right_inv := by intro t; simp [f] }
  have eq := Equiv.sum_comp e (fun t => p t.2)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at eq
  simpa [e,f] using eq.symm

def countGood := card {y : Tape K k // ¬Bad (domainOf K (∅ : Finset (Fin k))) (filled T B y)}

theorem countGood_insert (hj : j ∉ B) :
    card (Aug K k) * countGood T (insert j B) =
    ∑ z, countGood (T + (col K j).smulRight z) B := by
  unfold countGood
  simp_rw [← sum_card]
  rw [rotate _ j]
  have h (z : Aug K k) (x : Tape K k) :
      filled T (insert j B) (Function.update x j z) = filled (T + (col K j).smulRight z) B x := by
    unfold filled
    rw [Finset.sum_insert hj,Function.update_self, ←add_assoc]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [Function.update_of_ne (fun p : i = j => hj (p ▸ hi))]
  simp_rw [h]

theorem count_zero (h : Bad (domainOf K B) T) : countGood T B = 0 := by
  unfold countGood
  rw [← sum_card]
  apply Finset.sum_eq_zero
  intro y _
  have hb : Bad (domainOf K (∅ : Finset (Fin k))) (filled T B y) := by
    refine (Bad.congr h (B := filled T B y) ?_).mono ?_
    · intro x hx
      simp only [filled,LinearMap.add_apply,LinearMap.sum_apply,LinearMap.smulRight_apply]
      rw [Finset.sum_eq_zero,add_zero]
      intro i hi
      have h0 : col K i x = 0 := hx.2 i hi
      rw [h0,zero_smul]
    · exact fun x hx => ⟨hx.1, by simp⟩
  simp [hb]

theorem count_formula (h : ¬Bad (domainOf K B) T) :
    countGood T B * card (Aug K k) ^ B.card =
       card (Tape K k) * ∏ i ∈ Finset.range B.card, (card (Aug K k) - card K ^ (k-i)) := by
  induction B using Finset.induction_on generalizing T with
  | empty => simp [countGood, ← sum_card, filled,h]
  | @insert j B hj ih =>
    rw [splitDom] at h
    have cc := extension K (Aug K k) (domainOf K B) T (col K j) (witness B j hj) h
    rw [domainCard] at cc
    rw [Finset.card_insert_of_not_mem hj, Finset.prod_range_succ, pow_succ,
        ← mul_assoc, mul_comm _ (card (Aug K k)), ← mul_assoc, countGood_insert T B j hj,
        Finset.sum_mul]
    let m := card (Tape K k) * ∏ i ∈ Finset.range B.card, (card (Aug K k) - card K ^ (k-i))
    have aux (z : Aug K k) :
        countGood (T + (col K j).smulRight z) B * card (Aug K k) ^ B.card =
        (if ¬ BadImage (domainOf K B) T (col K j) z then 1 else 0) * m := by
      by_cases hz : BadImage (domainOf K B) T (col K j) z
      · simp only [if_neg (not_not.mpr hz), zero_mul]
        rw [count_zero _ B hz, zero_mul]
      · rw [if_pos hz, one_mul]
        exact ih _ hz
    simp_rw [aux]
    rw [← Finset.sum_mul,sum_card,card_subtype_compl,cc]
    change _ * m = _
    rw [mul_comm _ m, ← mul_assoc]
end Anzis
