import RelationsComparison
import Mathlib.LinearAlgebra.Dimension.DivisionRing

/-!
# The two-row group comparison stated for the physical window matrix

The set of row starts is a finite set of natural numbers. Success means
linear independence of the row vectors on the original single tape.
-/

open Finset Module Submodule

noncomputable section
namespace Anzis.Relations

variable {K : Type*} [Field K] {n L : ℕ}

/-- The starts are a together with a+d for each positive d. -/
def starts : List (ℕ × ℕ) → Finset ℕ
  | [] => ∅
  | (a,d) :: gs => insert a (insert (a+d) (starts gs))

/-- The window row beginning at i. -/
def window (n : ℕ) (x : Fin L → K) (i : ℕ) (j : Fin n) : K :=
  if h : i + (j : ℕ) < L then x ⟨i+j,h⟩ else 0

/-- Physical matrix experiment. Set the first p digits and test row
independence on the common tape. -/
def matrixQ (K : Type*) [Field K] [Fintype K] (n L p : ℕ) (S : Finset ℕ) : ℚ :=
  prob fun x : Fin L → K => LinearIndependent K (fun i : ↥S => window n (tape p x) i)

theorem origin (gs : List (ℕ × ℕ)) (i : ℕ) (hi : i ∈ starts gs) :
    ∃ t ∈ gs, i = t.1 ∨ i = t.1 + t.2 := by
  induction gs with
  | nil => simp [starts] at hi
  | cons t gs ih =>
    obtain ⟨a,d⟩ := t
    simp only [starts, Finset.mem_insert] at hi
    rcases hi with h|h|h
    · exact ⟨(a,d), List.mem_cons_self, Or.inl h⟩
    · exact ⟨(a,d), List.mem_cons_self, Or.inr h⟩
    · obtain ⟨b,hb,e⟩ := ih h
      exact ⟨b, List.mem_cons_of_mem _ hb,e⟩

/-- The tape padding in the definition of a window is never used. -/
theorem windows_fit (gs : List (ℕ × ℕ)) (h : separated n L gs) :
    ∀ i ∈ starts gs, i+n ≤ L := by
  induction gs with
  | nil => simp [starts]
  | cons t gs ih =>
    obtain ⟨a,d⟩ := t
    obtain ⟨hb,_,ht⟩ := h
    intro i hi
    simp only [starts, Finset.mem_insert] at hi
    rcases hi with h|h|h
    · omega
    · omega
    · exact ih ht i h

theorem starts_card (gs : List (ℕ × ℕ)) (h : separated n L gs) (hn : 0 < n) :
    (starts gs).card = rows (sizes gs) := by
  induction gs with
  | nil => simp [starts, rows, sizes]
  | cons t gs ih =>
    obtain ⟨a,d⟩ := t
    obtain ⟨_,ha,ht⟩ := h
    have hlt (i : ℕ) (hi : i ∈ starts gs) : a+d < i := by
      obtain ⟨b,hb,e⟩ := origin gs i hi
      have := ha b hb
      omega
    have h1 : a ∉ starts gs := fun h' => by have := hlt _ h'; omega
    have h2 : a+d ∉ starts gs := fun h' => by have := hlt _ h'; omega
    change (insert a (insert (a+d) (starts gs))).card = rows (d :: sizes gs)
    rw [rows]
    by_cases hd : d = 0
    · rw [if_pos hd, hd, add_zero, Finset.insert_idem, card_insert_of_not_mem h1, ih ht, add_comm]
    · have h3 : a ∉ insert (a+d) (starts gs) := by simp [h1,hd]
      rw [if_neg hd, card_insert_of_not_mem h3, card_insert_of_not_mem h2, ih ht, add_comm 2]

theorem first_read (x : Fin L → K) (a d : ℕ) :
    first K n d (readBlock n a d x) = window n x a := rfl

theorem second_read (x : Fin L → K) (a d : ℕ) :
    second K n d (readBlock n a d x) = window n x (a+d) := by
  funext j
  simp [second, readBlock, window, Nat.add_assoc]

theorem insertRow_le (W P : Submodule K (Fin n → K)) (u : Fin n → K) :
    insertRow W u ≤ P ↔ W ≤ P ∧ u ∈ P := by
  rw [insertRow, sup_le_iff, span_singleton_le_iff_mem]

theorem extendSpan_le (W P : Submodule K (Fin n → K)) (x : Fin L → K) (a d : ℕ) :
    extendSpan W d (readBlock n a d x) ≤ P ↔
      W ≤ P ∧ window n x a ∈ P ∧ window n x (a+d) ∈ P := by
  by_cases hd : d = 0
  · subst d
    simp only [extendSpan, if_true, insertRow_le, first_read, add_zero, and_self]
  · simp only [extendSpan, if_neg hd, insertRow_le, first_read, second_read, and_assoc]

theorem finish_le (gs : List (ℕ × ℕ)) (x : Fin L → K)
    (W P : Submodule K (Fin n → K)) :
    finish x gs W ≤ P ↔ W ≤ P ∧ ∀ i ∈ starts gs, window n x i ∈ P := by
  induction gs generalizing W with
  | nil => simp [finish, starts]
  | cons t gs ih =>
    obtain ⟨a,d⟩ := t
    rw [finish, ih, extendSpan_le]
    simp [starts, and_assoc]

theorem finish_span (gs : List (ℕ × ℕ)) (x : Fin L → K) :
    finish x gs (⊥ : Submodule K (Fin n → K)) =
      Submodule.span K (Set.range (fun i : ↥(starts gs) => window n x i)) := by
  apply le_antisymm
  · rw [finish_le]
    exact ⟨bot_le, fun i hi => Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩⟩
  · have h := (finish_le gs x (⊥ : Submodule K (Fin n → K))
        (finish x gs ⊥)).mp le_rfl
    rw [Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    exact h.2 i i.property

/-- Translate the final-span event back to independence of the actual
rows indexed by the finite set of starts. -/
theorem matrix_eq (K : Type*) [Field K] [Fintype K] (n L p : ℕ)
    (gs : List (ℕ × ℕ)) (h : separated n L gs) (hn : rows (sizes gs) = n) (hn' : 0 < n) :
    matrixQ K n L p (starts gs) = groupQ K n L p gs := by
  unfold matrixQ prob groupQ mean
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  apply congrArg bit
  dsimp only
  rw [finish_span, linearIndependent_iff_card_eq_finrank_span, Fintype.card_coe,
    starts_card gs h hn', hn]
  apply propext
  constructor
  · intro he
    apply Submodule.eq_top_of_finrank_eq
    simpa [Module.finrank_pi] using he.symm
  · intro he
    unfold Set.finrank
    rw [he, finrank_top, Module.finrank_pi, Fintype.card_fin]

/-- Theorem 4 with R = 2. The comparison and equality classification
hold for all widths, all finite fields and all proper prescriptions. -/
theorem independent_groups_two (K : Type*) [Field K] [Fintype K] (n L p d : ℕ)
    (gs : List (ℕ × ℕ)) (h : separated n L ((0,d) :: gs))
    (hn : rows (d :: sizes gs) = n) (hp : p < n)
    (hshort : ∀ e ∈ d :: sizes gs, e < n) :
    bench (Fintype.card K) n ≤ matrixQ K n L p (starts ((0,d) :: gs)) ∧
    (matrixQ K n L p (starts ((0,d) :: gs)) = bench (Fintype.card K) n ↔
      p = 0 ∧ ∀ e ∈ d :: sizes gs, e = 0) := by
  rw [matrix_eq K n L p _ h hn (by omega)]
  exact ⟨groups_bound K n L p d gs h hn hp.le, groups_equality K n L p d gs h hn hp.le hshort⟩

/-- Positive prescriptions in the same physical matrix model gain the
stronger B_(n-1) comparison. -/
theorem independent_groups_two_prescribed (K : Type*) [Field K] [Fintype K] (n L p d : ℕ)
    (gs : List (ℕ × ℕ)) (h : separated n L ((0,d) :: gs))
    (hn : rows (d :: sizes gs) = n) (hp : 0 < p) (hp' : p < n) :
    bench (Fintype.card K) (n-1) ≤ matrixQ K n L p (starts ((0,d) :: gs)) := by
  rw [matrix_eq K n L p _ h hn (by omega)]
  exact prescribed_groups K n L p d gs h hn hp hp'.le

end Anzis.Relations
