import RelationsSpan

/-!
# Reduction of the one-tape model to independent groups

Groups are pairs (start, distance). A distance of zero denotes one row,
a positive distance denotes two rows from one tape. The sampling theorem
is proved by translating the tape on one block and exchanging finite sums.
-/

open Finset Module Submodule

noncomputable section
namespace Anzis.Relations

variable {K : Type*} [Field K] {n L b d : ℕ}

/-- Read a piece of the source tape, with padding outside its extent.
All uses in the probability theorems are inside the tape. -/
def readBlock (n b d : ℕ) (x : Fin L → K) (j : Fin (n+d)) : K :=
  if h : b + (j : ℕ) < L then x ⟨b+j,h⟩ else 0

/-- Insert an increment supported on the group interval. -/
def plant (L n b d : ℕ) (y : Fin (n+d) → K) (k : Fin L) : K :=
  if h : b ≤ k.val ∧ k.val < b+n+d then y ⟨k.val-b,by omega⟩ else 0

theorem read_plant (hb : b+n+d ≤ L) (x : Fin L → K) (y : Fin (n+d) → K) :
    readBlock n b d (x + plant L n b d y) = readBlock n b d x + y := by
  funext j
  have hj : b + (j : ℕ) < L := by omega
  have hj' : b ≤ b + (j : ℕ) ∧ b + (j : ℕ) < b+n+d := by omega
  simp [readBlock,hj,plant,hj']

theorem read_away {a e : ℕ} (ha : b+n+d ≤ a)
    (x : Fin L → K) (y : Fin (n+d) → K) :
    readBlock n a e (x + plant L n b d y) = readBlock n a e x := by
  funext j
  have hj : ¬ (b ≤ a + (j : ℕ) ∧ a + (j : ℕ) < b+n+d) := by omega
  unfold readBlock
  split_ifs <;> simp [plant,hj]

theorem read_tape {p : ℕ} (hp : p ≤ b) (x : Fin L → K) :
    readBlock n b d (tape p x) = readBlock n b d x := by
  funext j
  have hj : b + (j : ℕ) + 1 ≠ p := by omega
  have hk : p ≤ b + (j : ℕ) := by omega
  unfold readBlock
  split_ifs <;> simp [tape,hj,hk]

theorem read_pivot (p : ℕ) (hb : 0+n+d ≤ L) (x : Fin L → K) :
    readBlock n 0 d (tape p x) = tape p (readBlock n 0 d x) := by
  funext j
  have hj : (j : ℕ) < L := by omega
  simp [readBlock, tape, hj]

/-- Consecutive groups are disjoint on this one tape. -/
def separated (n L : ℕ) : List (ℕ × ℕ) → Prop
  | [] => True
  | (a,d) :: gs => a+n+d ≤ L ∧ (∀ t ∈ gs, a+n+d ≤ t.1) ∧ separated n L gs

/-- Final row span. No early rejection and no independence assumption. -/
def finish (x : Fin L → K) : List (ℕ × ℕ) → Submodule K (Fin n → K) →
    Submodule K (Fin n → K)
  | [], W => W
  | (a,d) :: gs, W => finish x gs (extendSpan W d (readBlock n a d x))

theorem finish_away (x : Fin L → K) (y : Fin (n+d) → K) (gs : List (ℕ × ℕ))
    (W : Submodule K (Fin n → K)) (h : ∀ t ∈ gs, b+n+d ≤ t.1) :
    finish (x + plant L n b d y) gs W = finish x gs W := by
  induction gs generalizing W with
  | nil => rfl
  | cons t gs ih =>
    obtain ⟨a,e⟩ := t
    rw [finish, finish, read_away (a := a) (h _ List.mem_cons_self)]
    exact ih _ (fun t ht => h t (List.mem_cons_of_mem _ ht))

theorem finish_tape (p : ℕ) (x : Fin L → K) (gs : List (ℕ × ℕ))
    (W : Submodule K (Fin n → K)) (h : ∀ t ∈ gs, p ≤ t.1) :
    finish (tape p x) gs W = finish x gs W := by
  induction gs generalizing W with
  | nil => rfl
  | cons t gs ih =>
    obtain ⟨a,e⟩ := t
    rw [finish, finish, read_tape (b := a) (h _ List.mem_cons_self)]
    exact ih _ (fun t ht => h t (List.mem_cons_of_mem _ ht))

variable [Fintype K]

/-- Resampling one group does not affect the expected value of any test
that uses the remaining tape only outside this group. -/
theorem resample (hb : b+n+d ≤ L) (f : (Fin (n+d) → K) → (Fin L → K) → ℚ)
    (h : ∀ z x y, f z (x + plant L n b d y) = f z x) :
    mean (fun x : Fin L → K => f (readBlock n b d x) x) =
      mean (fun z => mean (f z)) := by
  let g (x : Fin L → K) := f (readBlock n b d x) x
  have hshift (y : Fin (n+d) → K) : mean (fun x => g (x + plant L n b d y)) = mean g := by
    unfold mean
    rw [show (∑ x, g (x + plant L n b d y)) = ∑ x, g x from
      Equiv.sum_comp (Equiv.addRight (plant L n b d y)) g]
  have hone (x : Fin L → K) : mean (fun y => g (x + plant L n b d y)) =
      mean (fun z => f z x) := by
    unfold g mean
    simp_rw [read_plant hb, h]
    rw [show (∑ y, f (readBlock n b d x + y) x) = ∑ z, f z x from
      Equiv.sum_comp (Equiv.addLeft (readBlock n b d x)) (fun z => f z x)]
  have he := mean_comm (fun y x => g (x + plant L n b d y))
  simp_rw [hshift, hone, mean_const] at he
  exact he.trans (mean_comm f).symm

/-- Exact equality with the separate-tape full-span probability. -/
theorem free_reduction (gs : List (ℕ × ℕ)) (h : separated n L gs)
    (W : Submodule K (Fin n → K)) :
    mean (fun x : Fin L → K => bit (finish x gs W = ⊤)) = attain (gs.map Prod.snd) W := by
  induction gs generalizing W with
  | nil => simp [finish, attain, mean_const]
  | cons t gs ih =>
    obtain ⟨a,e⟩ := t
    obtain ⟨hb,ha,ht⟩ := h
    let f (z : Fin (n+e) → K) (x : Fin L → K) :=
      bit (finish x gs (extendSpan W e z) = ⊤)
    have hf (z x y) : f z (x + plant L n a e y) = f z x := by
      unfold f
      rw [finish_away _ _ _ _ ha]
    change mean (fun x : Fin L → K => f (readBlock n a e x) x) = _
    rw [resample hb f hf, List.map_cons, attain]
    exact congrArg mean (funext fun z => ih ht (extendSpan W e z))

/-- The finite-tape nonsingularity probability in the group coordinates. -/
def groupQ (K : Type*) [Field K] [Fintype K] (n L p : ℕ) (gs : List (ℕ × ℕ)) : ℚ :=
  mean fun x : Fin L → K =>
    bit (finish (tape p x) gs (⊥ : Submodule K (Fin n → K)) = ⊤)

/-- The first tape retains the prescribed prefix. The other group tapes
are all free. Here the total row count is exactly n. -/
theorem prescribed_reduction (K : Type*) [Field K] [Fintype K] (n L p d : ℕ)
    (gs : List (ℕ × ℕ)) (h : separated n L ((0,d) :: gs))
    (hn : rows (d :: gs.map Prod.snd) = n) (hp : p ≤ n) :
    groupQ K n L p ((0,d) :: gs) = prescribed K n p d (gs.map Prod.snd) := by
  obtain ⟨hb,ha,ht⟩ := h
  let W : Submodule K (Fin n → K) := ⊥
  let f (z : Fin (n+d) → K) (x : Fin L → K) :=
    bit (finish x gs (extendSpan W d (tape p z)) = ⊤)
  have hf (z x y) : f z (x + plant L n 0 d y) = f z x := by
    unfold f
    rw [finish_away _ _ _ _ ha]
  have hp' : ∀ t ∈ gs, p ≤ t.1 := by
    intro t ht
    have := ha t ht
    omega
  have he : groupQ K n L p ((0,d) :: gs) =
      mean (fun x : Fin L → K => f (readBlock n 0 d x) x) := by
    unfold groupQ f
    simp_rw [finish, read_pivot p hb, finish_tape p _ gs _ hp']
    rfl
  rw [he, resample hb f hf]
  unfold mean prescribed
  congr 1
  apply Finset.sum_congr rfl
  intro z _
  change mean (f z) = bit (blockEvent W d (tape p z)) *
    completion (gs.map Prod.snd) (extendSpan W d (tape p z))
  unfold f
  rw [free_reduction gs ht]
  rw [rows] at hn
  by_cases hz : blockEvent W d (tape p z)
  · have hd := extend_dim W d (tape p z) hz
    rw [attain_eq _ _ (by rw [hd]; simpa [W] using hn)]
    simp [bit,hz]
  · have hd := extend_deficient W d (tape p z) hz
    simp only [W, finrank_bot, zero_add] at hd
    rw [attain_zero _ _ (by change finrank K (extendSpan ⊥ d (tape p z)) + _ < n; omega)]
    simp [bit,hz]

end Anzis.Relations
