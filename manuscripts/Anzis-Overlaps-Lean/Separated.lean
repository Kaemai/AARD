import WeightedIdentity
import JointCases

/-!
# Insertion of an independent window

Section 1.1 of Polynomial Relations and the singleton case of Theorem 4.
All starts here use the same uniform tape. Full independence of the earlier
rows is not an assumption in the insertion law.
-/
noncomputable section
open scoped Classical
open Finset Matrix
namespace Anzis.Weighted

variable {K : Type} [Field K] [Fintype K] {k n : ℕ}

def success (K : Type) [Field K] [Fintype K] (S : Finset ℕ) (k p n : ℕ) : ℚ :=
  avg fun x : Tape K n => bit (full (rows S k p x))

omit [Fintype K] in
theorem full_insert (S : Finset ℕ) {y : ℕ} (hy : y ∉ S)
    (p : ℕ) (x : Tape K n) :
    full (rows (insert y S) k p x) ↔ full (after (rows S k p x) (lastRow k p y x)) := by
  let f : Option ↥S → ↥(insert y S : Finset ℕ)
    | none => ⟨y,mem_insert_self ..⟩
    | some i => ⟨i.val,mem_insert_of_mem i.property⟩
  have bij : Function.Bijective f := by
    constructor
    · intro i j e
      have ee := congrArg Subtype.val e
      cases i <;> cases j <;> simp only [f] at ee
      · rfl
      · rename_i j
        exact (hy (ee.symm ▸ j.property)).elim
      · rename_i i
        exact (hy (ee ▸ i.property)).elim
      · exact congrArg some (Subtype.ext ee)
    · rintro ⟨i,hi⟩
      rcases mem_insert.mp hi with rfl | h
      · exact ⟨none,rfl⟩
      · exact ⟨some ⟨i,h⟩,rfl⟩
  let e := Equiv.ofBijective f bij
  unfold full
  rw [← linearIndependent_equiv e]
  have eq : (rows (insert y S) k p x).row ∘ e = (after (rows S k p x) (lastRow k p y x)).row := by
    funext i
    cases i <;> rfl
  rw [eq]

private theorem free_row {I : Type} [Fintype I] (A : Matrix I (Fin k) K)
    (hm : Fintype.card I ≤ k) :
    avg (fun v => bit (full (after A v))) =
      bit (full A) * (1 - 1 / (order K)^(k-Fintype.card I)) := by
  by_cases h : full A
  · have hprob : avg (fun v => bit (dep A v)) =
        1 / (order K)^(k-Fintype.card I) := by
      have hd : Module.finrank K (LinearMap.range A.vecMulLinear) = Fintype.card I := by
        rw [← mulVecLin_transpose, ← Matrix.rank, rank_transpose]
        exact (full_rank _).mp h
      have he : (∑ v, bit (dep A v)) = (order K)^(Fintype.card I) := by
        have hc := Module.card_eq_pow_finrank (K := K)
          (V := ↥(LinearMap.range A.vecMulLinear))
        rw [hd] at hc
        rw [order, ← Nat.cast_pow, ← hc]
        simp [bit, dep, Fintype.card_subtype]
      unfold avg
      rw [he, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
      change _ / (order K)^k = _
      conv_lhs => rhs; rw [← Nat.add_sub_of_le hm, pow_add]
      rw [div_mul_eq_div_div, div_self (pow_ne_zero _ (order_pos K).ne')]
    have eq (v : Fin k → K) : bit (full (after A v)) = 1 - bit (dep A v) := by
      by_cases hv : dep A v <;> simp [full_after,h,hv]
    simp_rw [eq]
    rw [avg_sub, avg_const, hprob, bit_true h, one_mul]
  · simp [full_after,h,avg_const]

theorem avg_swap {α β : Type} [Fintype α] [Fintype β]
    (f : α → β → ℚ) :
    avg (fun x => avg (f x)) = avg (fun y => avg fun x => f x y) := by
  simp only [avg, div_eq_mul_inv, ← Finset.sum_mul]
  rw [sum_comm, mul_right_comm]

/-- A new window disjoint from all preceding windows has exactly the uniform
row cost, even if the earlier windows have arbitrary intersections. -/
theorem separated_step (K : Type) [Field K] [Fintype K] (S : Finset ℕ) (k p y n : ℕ)
    (hm : S.card < k) (hp : p ≤ y) (hn : y+k ≤ n) (hs : ∀ i ∈ S, i+k ≤ y) :
    success K (insert y S) k p n =
      (1 - 1 / order K ^ (k-S.card)) * success K S k p n := by
  let t (v : Fin k → K) : Tape K n := fun i =>
    if h : y ≤ i.val ∧ i.val < y+k then v ⟨i.val-y,by omega⟩ else 0
  have hy : y ∉ S := fun h => by have := hs y h; omega
  have a (x : Tape K n) (v : Fin k → K) :
      rows S k p (x+t v) = rows S k p x := by
    ext i j
    have hi := hs i i.property
    have hlt : i.val+j.val < y := by omega
    simp [rows,read,t,not_le.mpr hlt]
  have b (x : Tape K n) (v : Fin k → K) :
      lastRow k p y (x+t v) = lastRow k p y x + v := by
    funext j
    have hj : y+j.val < n := by omega
    simp [lastRow,read,t,hj,show ¬ y+j.val+1 < p by omega,
      show y+j.val+1 ≠ p by omega, j.isLt]
  let f (x : Tape K n) := bit (full (rows (insert y S) k p x))
  have shift (v : Fin k → K) : avg (fun x => f (x+t v)) = avg f := by
    unfold avg
    rw [show (∑ x, f (x + t v)) = ∑ x, f x from Equiv.sum_comp (Equiv.addRight (t v)) f]
  have one (x : Tape K n) :
      avg (fun v => f (x+t v)) =
      (1 - 1 / order K^(k-S.card)) * bit (full (rows S k p x)) := by
    have eql (v : Fin k → K) : f (x+t v) =
        bit (full (after (rows S k p x) (lastRow k p y x + v))) := by
      unfold f
      rw [full_insert S hy, a, b]
    simp_rw [eql]
    let g (v : Fin k → K) := bit (full (after (rows S k p x) v))
    have aux : avg (fun v => g (lastRow k p y x + v)) = avg g := by
      unfold avg
      rw [show (∑ v, g (lastRow k p y x + v)) = ∑ v, g v from
        Equiv.sum_comp (Equiv.addLeft (lastRow k p y x)) g]
    rw [aux, free_row _ (by simpa using hm.le), Fintype.card_coe, mul_comm]
  have hx := avg_swap (fun x v => f (x+t v))
  simp_rw [one,shift] at hx
  rw [avg_const,avg_smul] at hx
  exact hx.symm


open Anzis.Joint (B B_step)

theorem empty_success (K : Type) [Field K] [Fintype K] (k p n : ℕ) :
    success K ∅ k p n = 1 := by
  have ht (x : Tape K n) : full (rows ∅ k p x) := by
    unfold full
    exact linearIndependent_empty_type
  simp [success,ht,avg_const]

private theorem pivot_success (K : Type) [Field K] [Fintype K]
    (k p n : ℕ) (hp : 0 < p) (hw : p < k) :
    success K {0} k p n = 1 := by
  have ht (x : Tape K n) : full (rows {0} k p x) := by
    rw [full,linearIndependent_unique_iff]
    intro e
    have h0 : (default : ↥({0} : Finset ℕ)).val = 0 := by simp
    have he := congrFun e ⟨p-1,by omega⟩
    change read p x ((default : ↥({0} : Finset ℕ)).val + (p-1)) = 0 at he
    simp [read,h0,Nat.sub_add_cancel hp] at he
  simp [success,ht,avg_const]

/-- Rectangular law. Multiplying by the missing independent factors
avoids a quotient and includes the square case. -/
theorem separated_rect (K : Type) [Field K] [Fintype K] (S : Finset ℕ)
    (k p n : ℕ) (hm : S.card ≤ k) (hp : p < k)
    (hz : S.Nonempty → 0 ∈ S) (hn : ∀ i ∈ S, i+k ≤ n)
    (hs : ∀ i ∈ S, ∀ j ∈ S, i < j → i+k ≤ j) :
    success K S k p n * B (order K) (k-S.card) =
      if p = 0 ∨ S = ∅ then B (order K) k else B (order K) (k-1) := by
  induction S using Finset.induction_on_max with
  | h0 => simp [empty_success]
  | step y T hlt ih =>
    have ny : y ∉ T := fun h => lt_irrefl y (hlt y h)
    rw [card_insert_of_not_mem ny] at hm ⊢
    have sep (i : ℕ) (hi : i ∈ T) : i+k ≤ y :=
      hs i (mem_insert_of_mem hi) y (mem_insert_self ..) (hlt i hi)
    have z : 0 ∈ insert y T := hz (insert_nonempty ..)
    have zT (ht : T.Nonempty) : 0 ∈ T := by
      rcases mem_insert.mp z with he | h
      · obtain ⟨i,hi⟩ := ht
        have := hlt i hi
        omega
      exact h
    by_cases he : p ≠ 0 ∧ T = ∅
    · obtain ⟨hpos,rfl⟩ := he
      have hy : y = 0 := by simpa [eq_comm] using z
      subst y
      simp [pivot_success K k p n (by omega) hp, hpos]
    have hpy : p ≤ y := by
      by_cases ht : T = ∅
      · have hp0 : p = 0 := by by_contra hh; exact he ⟨hh,ht⟩
        omega
      obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr ht
      have := sep i hi
      omega
    have old := ih (by omega) zT (fun i hi => hn i (mem_insert_of_mem hi))
      (fun i hi j hj => hs i (mem_insert_of_mem hi) j (mem_insert_of_mem hj))
    rw [separated_step K T k p y n hm hpy (hn y (mem_insert_self ..)) sep]
    have hk : k-T.card = k-(T.card+1)+1 := by omega
    rw [hk, B] at old
    have iff : p = 0 ∨ T = ∅ ↔ p = 0 := by tauto
    simp only [iff] at old
    simp only [insert_ne_empty, or_false]
    rw [hk]
    convert old using 1
    ring

/-- Exact singleton-group case of the independent-groups theorem, without
its lower threshold on the width. -/
theorem separated_square (K : Type) [Field K] [Fintype K] (S : Finset ℕ)
    (k p n : ℕ) (hm : S.card = k) (hp : p < k)
    (hz : 0 ∈ S) (hn : ∀ i ∈ S, i+k ≤ n)
    (hs : ∀ i ∈ S, ∀ j ∈ S, i < j → i+k ≤ j) :
    success K S k p n = if p = 0 then B (order K) k else B (order K) (k-1) := by
  have h := separated_rect K S k p n hm.le hp (fun _ => hz) hn hs
  have ne : S ≠ ∅ := nonempty_iff_ne_empty.mp ⟨0,hz⟩
  simpa [hm,ne,B] using h

end Anzis.Weighted
