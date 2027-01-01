import RelationsPair

/-!
# Incoming pair from a common finite tape

The two rows start at 0 and d. Both are restrictions of one function on
n+d coordinates. Arbitrary earlier successful rows are represented by
their span. The proof handles every quotient by such a span.
-/

open Finset Module Submodule
noncomputable section
namespace Anzis.Relations

variable {K : Type*} [Field K] {m n L : ℕ}

/-- A linear combination of overlapping free windows. -/
def combination (s : Fin m → ℕ) (hL : ∀ i, s i + n ≤ L) (u : Fin m → K) :
    (Fin L → K) →ₗ[K] (Fin n → K) where
  toFun x j := ∑ i, u i * x (pos s hL i j)
  map_add' x y := by
    funext j
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    funext j
    simp [Finset.mul_sum, mul_left_comm]

/-- A free nonzero combination of rows is surjective. This uses the
rank-one exclusion and the exact polynomial test count. -/
theorem combination_surjective [Fintype K] (s : Fin m → ℕ) (hs : Function.Injective s)
    (hL : ∀ i, s i + n ≤ L) (u : Fin m → K) (hu : u ≠ 0) :
    Function.Surjective (combination s hL u) := by
  classical
  let M := combination s hL u
  have hi : ∃ i, 0 ≤ s i ∧ u i ≠ 0 := by
    by_contra! h
    exact hu (funext fun i => h i (Nat.zero_le _))
  have he (x : Fin L → K) : test s hL (line u) 0 x = 0 ↔ M x = 0 := by
    have h (a : Fin 1) (j : Fin n) : test s hL (line u) 0 x (a,j) = M x j := by
      simp [test, line, tape, M, combination]
    constructor
    · intro hz
      funext j
      exact (h 0 j).symm.trans (congrFun hz (0,j))
    · intro hz
      funext ⟨a,j⟩
      exact (h a j).trans (congrFun hz j)
  have hc : countTests s hL (line u) 0 = Fintype.card K ^ finrank K (LinearMap.ker M) := by
    unfold countTests
    have hfilter : ({x : Fin L → K | test s hL (line u) 0 x = 0} : Finset (Fin L → K)) =
        ({x | M x = 0} : Finset (Fin L → K)) := by
      ext x
      simp [he]
    rw [hfilter, ← Module.card_eq_pow_finrank, ← Fintype.card_subtype]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ => LinearMap.mem_ker.symm)
  have hk := line_count s hs hL u 0 (Nat.zero_le _) hi
  rw [hc, ← pow_add] at hk
  have hdim : finrank K (LinearMap.ker M) + n = L :=
    Nat.pow_right_injective (a := Fintype.card K) Fintype.one_lt_card hk
  have hr := M.finrank_range_add_finrank_ker
  rw [Module.finrank_pi, Fintype.card_fin] at hr
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  rw [Module.finrank_pi, Fintype.card_fin]
  change finrank K (LinearMap.range M) = n
  omega

/-- First window on the group tape. -/
def first (K : Type*) [Field K] (n d : ℕ) :
    (Fin (n+d) → K) →ₗ[K] (Fin n → K) where
  toFun x j := x ⟨j, by omega⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Window beginning at d on that same tape. -/
def second (K : Type*) [Field K] (n d : ℕ) :
    (Fin (n+d) → K) →ₗ[K] (Fin n → K) where
  toFun x j := x ⟨d + (j : ℕ), by omega⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem first_surjective (K : Type*) [Field K] (n d : ℕ) :
    Function.Surjective (first K n d) := by
  intro y
  refine ⟨fun i => if h : (i : ℕ) < n then y ⟨i,h⟩ else 0, ?_⟩
  funext j
  simp [first]

theorem difference_surjective [Fintype K] (n d : ℕ) (hd : 0 < d) (a : K) :
    Function.Surjective (second K n d - a • first K n d) := by
  let s : Fin 2 → ℕ := fun i => if i = 0 then 0 else d
  have hs : Function.Injective s := by
    intro i j hij
    dsimp [s] at hij
    split_ifs at hij <;> omega
  have hL : ∀ i, s i + n ≤ n + d := by
    intro i
    dsimp [s]
    split <;> omega
  let u : Fin 2 → K := fun i => if i = 0 then -a else 1
  have hu : u ≠ 0 := fun h => one_ne_zero (congrFun h 1)
  have he : second K n d - a • first K n d = combination s hL u := by
    apply LinearMap.ext
    intro x
    funext j
    change second K n d x j - a * first K n d x j =
      ∑ i, u i * x (pos s hL i j)
    rw [Fin.sum_univ_two]
    have h0 : pos s hL 0 j = (⟨j, by omega⟩ : Fin (n+d)) := Fin.ext (Nat.zero_add _)
    have h1 : pos s hL 1 j = (⟨d + (j : ℕ), by omega⟩ : Fin (n+d)) := rfl
    rw [h0, h1, show u 0 = -a by rfl, show u 1 = 1 by rfl, one_mul, neg_mul,
        sub_eq_add_neg, add_comm]
    rfl
  rw [he]
  exact combination_surjective s hs hL u hu

/-- Span after processing one more row. -/
def insertRow (W : Submodule K (Fin n → K)) (u : Fin n → K) : Submodule K (Fin n → K) :=
  W ⊔ K ∙ u

theorem insertRow_dim (W : Submodule K (Fin n → K)) (u : Fin n → K) (hu : u ∉ W) :
    finrank K (insertRow W u) = finrank K W + 1 := by
  have hn : u ≠ 0 := fun h => hu (h.symm ▸ W.zero_mem)
  have hd := W.finrank_sup_add_finrank_inf_eq (K ∙ u)
  rwa [Submodule.disjoint_span_singleton_of_not_mem hu |>.eq_bot,
    finrank_bot, add_zero, finrank_span_singleton hn] at hd

/-- Two quotient vectors are independent iff each incoming row increases
the span at its own turn. -/
theorem two_iff (W : Submodule K (Fin n → K)) (u v : Fin n → K) :
    two K (W.mkQ u) (W.mkQ v) ↔ u ∉ W ∧ v ∉ insertRow W u := by
  have hm (x : Fin n → K) : W.mkQ x = 0 ↔ x ∈ W := Submodule.Quotient.mk_eq_zero _
  unfold two
  simp only [ne_eq, hm, ← W.mkQ.map_smul, ← W.mkQ.map_sub]
  apply and_congr_right
  intro _
  constructor
  · intro h hv
    obtain ⟨w,hw,z,hz,he⟩ := Submodule.mem_sup.mp hv
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hz
    apply h a
    rwa [← he, add_sub_cancel_right]
  · intro h a ha
    apply h
    exact Submodule.mem_sup.mpr ⟨v - a • u, ha, a • u, Submodule.mem_span_singleton.mpr ⟨a,rfl⟩,
      sub_add_cancel _ _⟩

variable [Fintype K]

/-- The event that both rows increase rank. -/
def pairEvent (W : Submodule K (Fin n → K)) (d : ℕ) (x : Fin (n+d) → K) : Prop :=
  first K n d x ∉ W ∧ second K n d x ∉ insertRow W (first K n d x)

/-- The conditional comparison applies to every incoming span. -/
theorem windows_lower (W : Submodule K (Fin n → K)) (d : ℕ) (hd : 0 < d) :
    (1 - 1 / (Fintype.card K : ℚ)^finrank K ((Fin n → K) ⧸ W)) *
      (1 - (Fintype.card K : ℚ) / (Fintype.card K : ℚ)^finrank K ((Fin n → K) ⧸ W)) ≤
      prob (pairEvent W d) := by
  let A := W.mkQ.comp (first K n d)
  let B := W.mkQ.comp (second K n d)
  have ha : Function.Surjective A := W.mkQ_surjective.comp (first_surjective K n d)
  have hb (a : K) : Function.Surjective (B - a • A) := by
    rw [show B - a • A = W.mkQ.comp (second K n d - a • first K n d) by
      ext x; simp [A,B]]
    exact W.mkQ_surjective.comp (difference_surjective n d hd a)
  have he : pairEvent W d = fun x => two K (A x) (B x) := by
    funext x
    exact propext (two_iff W _ _).symm
  rw [he]
  exact pair_lower A B ha hb

/-- A genuine overlap in the initial pair gives a strict gain. -/
theorem windows_strict (K : Type*) [Field K] [Fintype K] (n d : ℕ)
    (hd : 0 < d) (hlt : d < n) :
    (1 - 1 / (Fintype.card K : ℚ)^n) *
      (1 - (Fintype.card K : ℚ) / (Fintype.card K : ℚ)^n) <
      prob (pairEvent (⊥ : Submodule K (Fin n → K)) d) := by
  let W : Submodule K (Fin n → K) := ⊥
  let A := W.mkQ.comp (first K n d)
  let B := W.mkQ.comp (second K n d)
  have ha : Function.Surjective A := W.mkQ_surjective.comp (first_surjective K n d)
  have hb (a : K) : Function.Surjective (B - a • A) := by
    rw [show B - a • A = W.mkQ.comp (second K n d - a • first K n d) by
      ext x; simp [A,B]]
    exact W.mkQ_surjective.comp (difference_surjective n d hd a)
  have he : pairEvent W d = fun x => two K (A x) (B x) := by
    funext x
    exact propext (two_iff W _ _).symm
  have hdim : finrank K ((Fin n → K) ⧸ W) = n := by
    simpa [W, Module.finrank_pi] using W.finrank_quotient_add_finrank
  have hdim' : finrank K (Fin (n+d) → K) <
      finrank K ((Fin n → K) ⧸ W) + finrank K ((Fin n → K) ⧸ W) := by
    rw [hdim, Module.finrank_pi, Fintype.card_fin]
    omega
  have h := pair_strict A B ha hb hdim'
  rwa [hdim, ← he] at h

end Anzis.Relations
