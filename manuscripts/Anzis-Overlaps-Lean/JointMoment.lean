import JointRanks

/-!
First moments of the left kernels. A relation whose last nonzero
coefficient is on a low index is impossible. The remaining relations
each eliminate exactly the width in positive coordinates.
-/
namespace Anzis.Joint

open Matrix Module Finset

noncomputable section
open scoped Classical

variable {K : Type*} [Field K] {m d n : ℕ}

/-- Row indices are the actual test indices, after the shift by b. -/
def sampled (n : ℕ) (σ : Fin m → ℕ) (x : Fin d → K) : Matrix (Fin m) (Fin n) K :=
  Matrix.of fun i j => if j.val ≤ σ i then tape x (σ i - j.val) else 0

private def shift (n d : ℕ) (σ : Fin m → ℕ) (a : Fin m → K) :
    (Fin d → K) →ₗ[K] (Fin n → K) where
  toFun x := fun j => ∑ i, a i *
    (if h : j.val < σ i ∧ σ i ≤ d then x ⟨σ i - j.val - 1, by omega⟩ else 0)
  map_add' x y := by
    funext j
    rw [Pi.add_apply, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    split <;> simp [mul_add]
  map_smul' c x := by
    funext j
    rw [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_sum]
    apply sum_congr rfl
    intro i _
    split <;> simp [mul_left_comm]

private theorem shift_apply (n : ℕ) (σ : Fin m → ℕ) (a : Fin m → K) (x : Fin d → K)
    (hb : ∀ i, σ i ≤ d) :
    shift n d σ a x = a ᵥ* sampled n σ x - a ᵥ* sampled n σ (0 : Fin d → K) := by
  funext j
  simp only [shift, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply, vecMul,
    dotProduct, ← sum_sub_distrib, sampled, Matrix.of_apply]
  apply sum_congr rfl
  intro i _
  by_cases h : j.val < σ i ∧ σ i ≤ d
  · rw [dif_pos h, if_pos h.1.le]
    simp [tape, show σ i - j.val ≠ 0 by omega,
      show σ i - j.val - 1 < d by omega]
  · rw [dif_neg h]
    by_cases h1 : j.val ≤ σ i
    · rw [if_pos h1, if_pos h1]
      by_cases eq : σ i = j.val
      · simp [eq, tape]
      · exfalso
        exact h ⟨by omega, hb i⟩
    · simp [h1]

private def spike (d pos : ℕ) (b : K) : Fin d → K :=
  fun i => if i.val + 1 = pos then b else 0

private theorem shift_spike (σ : Fin m → ℕ) (hs : StrictMono σ)
    (a : Fin m → K) (i : Fin m) (hlt : ∀ l, i < l → a l = 0)
    (high : n ≤ σ i) (bound : σ i ≤ d)
    (k j : Fin n) (hkj : k ≤ j) (b : K) :
    shift n d σ a (spike d (σ i - k.val) b) j =
      if j = k then a i * b else 0 := by
  simp only [shift, LinearMap.coe_mk, AddHom.coe_mk]
  rw [sum_eq_single_of_mem i (mem_univ i)]
  · rw [dif_pos (show j.val < σ i ∧ σ i ≤ d by omega)]
    unfold spike
    simp only [Fin.val_mk]
    split_ifs <;> first | rfl | omega | rw [mul_zero]
  · intro l _ hne
    rcases lt_or_gt_of_ne hne with hli | hil
    · have hσ := hs hli
      split
      · simp only [spike, Fin.val_mk]
        rw [if_neg (by omega), mul_zero]
      · rw [mul_zero]
    · rw [hlt l hil, zero_mul]

private theorem shift_onto (σ : Fin m → ℕ) (hs : StrictMono σ)
    (a : Fin m → K) (i : Fin m) (ha : a i ≠ 0) (hlt : ∀ l, i < l → a l = 0)
    (high : n ≤ σ i) (bound : σ i ≤ d) :
    Function.Surjective (shift n d σ a) := by
  intro y
  let P : ℕ → Prop := fun k =>
    ∃ x, ∀ j : Fin n, k ≤ j.val → shift n d σ a x j = y j
  have base : P n := ⟨0, fun j h => by omega⟩
  have step (k : ℕ) (hk : k < n) (_ : 0 ≤ k) (h : P (k+1)) : P k := by
    obtain ⟨x, hx⟩ := h
    let t : Fin n := ⟨k, hk⟩
    let b := (y t - shift n d σ a x t) / a i
    refine ⟨x + spike d (σ i - t.val) b, ?_⟩
    intro j hj
    rw [map_add, Pi.add_apply, shift_spike σ hs a i hlt high bound t j hj]
    by_cases e : j = t
    · rw [if_pos e, e]
      unfold b
      rw [mul_div_cancel₀ _ ha, add_sub_cancel]
    · rw [if_neg e, add_zero]
      exact hx j (by have : t.val = k := rfl; omega)
  obtain ⟨x, hx⟩ := Nat.decreasingInduction' (P := P) step (Nat.zero_le n) base
  exact ⟨x, funext fun j => hx j (Nat.zero_le _)⟩

private theorem low_not_relation (σ : Fin m → ℕ) (hs : StrictMono σ)
    (a : Fin m → K) (i : Fin m) (ha : a i ≠ 0) (hlt : ∀ l, i < l → a l = 0)
    (low : σ i < n) (x : Fin d → K) : a ᵥ* sampled n σ x ≠ 0 := by
  intro h
  have e := congrFun h ⟨σ i, low⟩
  simp only [vecMul, dotProduct, sampled, Matrix.of_apply, Pi.zero_apply] at e
  rw [sum_eq_single_of_mem i (mem_univ i)] at e
  · simp [tape, ha] at e
  · intro l _ hne
    rcases lt_or_gt_of_ne hne with hli | hil
    · rw [if_neg (not_le.mpr (hs hli)), mul_zero]
    · rw [hlt l hil, zero_mul]

/-- Low vectors vanish on all indices from e onwards. -/
def early (e : ℕ) (a : Fin m → K) : Prop := ∀ i, e ≤ i.val → a i = 0

private theorem early_card {e : ℕ} (he : e ≤ m) :
    Nat.card {a : Fin m → K // early e a} = Nat.card K ^ e := by
  let eq : {a : Fin m → K // early e a} ≃ (Fin e → K) :=
    { toFun := fun a i => a.val ⟨i.val, lt_of_lt_of_le i.isLt he⟩
      invFun := fun x => ⟨fun i => if h : i.val < e then x ⟨i.val, h⟩ else 0,
        fun i hi => dif_neg (not_lt.mpr hi)⟩
      left_inv := fun a => by
        apply Subtype.ext
        funext i
        dsimp
        split
        · rfl
        · rename_i h
          exact (a.property i (le_of_not_gt h)).symm
      right_inv := fun x => by
        funext i
        dsimp
        rw [if_pos i.isLt] }
  rw [Nat.card_congr eq, Nat.card_fun, Nat.card_eq_fintype_card (α := Fin e), Fintype.card_fin]

private theorem last_coeff (a : Fin m → K) (ha : a ≠ 0) :
    ∃ i, a i ≠ 0 ∧ ∀ j, i < j → a j = 0 := by
  let s := univ.filter (fun i => a i ≠ 0)
  have hn : s.Nonempty := by
    by_contra h
    exact ha (funext fun i => by
      by_contra e
      exact h ⟨i, mem_filter.mpr ⟨mem_univ _,e⟩⟩)
  refine ⟨s.max' hn, (mem_filter.mp (s.max'_mem hn)).2, ?_⟩
  intro j h
  by_contra e
  exact not_le.mpr h (s.le_max' j (mem_filter.mpr ⟨mem_univ _,e⟩))

private theorem count_left (σ : Fin m → ℕ) (hs : StrictMono σ) (hb : ∀ i, σ i ≤ d)
    {e : ℕ} (cut : ∀ i, σ i < n ↔ i.val < e) (a : Fin m → K) :
    Nat.card {x : Fin d → K // a ᵥ* sampled n σ x = 0} =
      (if a = 0 then Nat.card K ^ d else 0) +
      (if ¬early e a then Nat.card K ^ (d-n) else 0) := by
  by_cases h : a = 0
  · subst a
    have hz : early e (0 : Fin m → K) := fun _ _ => rfl
    simp [hz, Nat.card_fun]
  rw [if_neg h, zero_add]
  obtain ⟨i, hi, ht⟩ := last_coeff a h
  by_cases low : σ i < n
  · have hl : early e a := fun j hj => ht j (by have := (cut i).mp low; omega)
    rw [if_neg (not_not.mpr hl)]
    letI : IsEmpty {x : Fin d → K // a ᵥ* sampled n σ x = 0} :=
      ⟨fun x => low_not_relation σ hs a i hi ht low x.val x.property⟩
    simp
  · have ha : ¬early e a := fun h => hi (h i (le_of_not_gt (mt (cut i).mpr low)))
    rw [if_pos ha]
    let y := -(a ᵥ* sampled n σ (0 : Fin d → K))
    have eq (x : Fin d → K) : a ᵥ* sampled n σ x = 0 ↔ shift n d σ a x = y := by
      unfold y
      rw [shift_apply n σ a x hb, sub_eq_iff_eq_add, neg_add_cancel]
    have hr := LinearMap.range_eq_top.mpr (shift_onto σ hs a i hi ht (le_of_not_gt low) (hb i))
    rw [Nat.card_congr (Equiv.subtypeEquiv (q := fun x => shift n d σ a x = y) (Equiv.refl _) eq), ← solutionNumber_eq]
    unfold solutionNumber
    rw [hr, if_pos (Submodule.mem_top), finrank_top, Module.finrank_pi, Module.finrank_pi,
      Fintype.card_fin, Fintype.card_fin]

private theorem left_kernel_card (A : Matrix (Fin m) (Fin n) K) :
    Nat.card {a : Fin m → K // a ᵥ* A = 0} = Nat.card K ^ (m-A.rank) := by
  change Nat.card (LinearMap.ker A.vecMulLinear) = _
  rw [Module.natCard_eq_pow_finrank (K := K)]
  congr 1
  have hr := A.vecMulLinear.finrank_range_add_finrank_ker
  rw [Module.finrank_pi, Fintype.card_fin, ← Matrix.mulVecLin_transpose, ← Matrix.rank,
    Matrix.rank_transpose, Matrix.mulVecLin_transpose] at hr
  omega

private theorem cnt {A : Type*} [Fintype A] (q : A → Prop) : Nat.card {a // q a} = ∑ a, if q a then 1 else 0 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.sum_boole, Nat.cast_id]

private theorem sum_change {X A : Type*} [Fintype X] [Fintype A] (p : X → A → Prop) :
    ∑ x, Nat.card {a // p x a} = ∑ a, Nat.card {x // p x a} := by
  simp only [cnt]
  rw [Finset.sum_comm]

/-- Exact first moment for an arbitrary strictly increasing list of tests.
The count uses positive coefficients through degree d and width n. The low
indices, below n, occupy exactly the first e rows. -/
theorem sampled_moment (K : Type*) [Field K] [Fintype K]
    (σ : Fin m → ℕ) (hs : StrictMono σ) (hb : ∀ i, σ i ≤ d)
    {e : ℕ} (he : e ≤ m) (cut : ∀ i, σ i < n ↔ i.val < e) :
    ∑ x : Fin d → K, Nat.card K ^ (m-(sampled n σ x).rank) =
    Nat.card K ^ d + (Nat.card K ^ m - Nat.card K ^ e) * Nat.card K ^ (d-n) := by
  simp_rw [← left_kernel_card]
  rw [sum_change (fun (x : Fin d → K) a => a ᵥ* sampled n σ x = 0)]
  simp_rw [count_left σ hs hb cut]
  rw [sum_add_distrib]
  congr 1
  · simp
  · rw [← sum_filter, sum_const, smul_eq_mul, ← Fintype.card_subtype,
      Fintype.card_subtype_compl, ← Nat.card_eq_fintype_card (α := {a : Fin m → K // early e a}),
      early_card he, Fintype.card_fun, Fintype.card_fin, Nat.card_eq_fintype_card]

/-- The two marginal moments coincide at arbitrary length. -/
theorem marginal_moment (K : Type*) [Field K] [Fintype K] (r : ℕ) (j : Fin 4)
    (hj : j.val < 2) :
    ∑ x : Fin (4*r-1) → K, Nat.card K ^ (r-(tests r x j).rank) =
    Nat.card K ^ (4*r-1) + (Nat.card K ^ r - Nat.card K ^ (r/2)) *
      Nat.card K ^ (4*r-1-2*r) := by
  let σ : Fin (rows r j) → ℕ := fun i => pairStart (pick r j i).val + 2
  have hr : rows r j = r := if_pos hj
  have form (i : Fin (rows r j)) : σ i = 4*i.val+j.val+2 := by
    simp only [σ, pairStart, pick, if_pos hj]
    omega
  have hs : StrictMono σ := by
    intro i l h
    rw [form, form]
    omega
  have hb : ∀ i, σ i ≤ 4*r-1 := by intro i; rw [form]; omega
  have cut : ∀ i, σ i < 2*r ↔ i.val < r/2 := by intro i; rw [form]; omega
  have eq := sampled_moment K σ hs hb (by omega : r/2 ≤ rows r j) cut
  have hRank (x : Fin (4*r-1) → K) : (sampled (2*r) σ x).rank = (tests r x j).rank := rfl
  simp only [hRank] at eq
  simpa only [hr] using eq

/-- The full stack has 2 floor(r/2) low tests, giving the stack
moment formula of Section 2 for q raised to its corank. -/
theorem stack_moment (K : Type*) [Field K] [Fintype K] (r : ℕ) :
    ∑ x : Fin (4*r-1) → K, Nat.card K ^ (2*r-(windows (2*r) 2 x).rank) =
    Nat.card K ^ (4*r-1) + (Nat.card K ^ (2*r) - Nat.card K ^ (2*(r/2))) *
      Nat.card K ^ (4*r-1-2*r) := by
  let σ : Fin (2*r) → ℕ := fun i => pairStart i.val + 2
  have hs : StrictMono σ := by
    intro i l h
    unfold σ pairStart
    omega
  have hb : ∀ i, σ i ≤ 4*r-1 := by intro i; unfold σ pairStart; omega
  have cut : ∀ i, σ i < 2*r ↔ i.val < 2*(r/2) := by intro i; unfold σ pairStart; omega
  exact sampled_moment K σ hs hb (by omega : 2*(r/2) ≤ 2*r) cut

end
end Anzis.Joint
