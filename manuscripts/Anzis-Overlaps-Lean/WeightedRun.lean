import WeightedShiftBound

/-! A direct proof of sharpness on a consecutive run. Under dependence, every
relation of the old rows extends one column farther by commuting two sums.
A nontrivial kernel must then contain a relation with nonzero terminal coefficient. -/

noncomputable section
open Finset Matrix
open scoped Classical
namespace Anzis.Weighted

abbrev initial (m : ℕ) := range (m+1)
def terminal (m : ℕ) : ↥(initial m) := ⟨m, mem_range.mpr (by omega)⟩

lemma old_le {m : ℕ} (i : ↥(initial m)) : i.val ≤ m :=
  Nat.le_of_lt_succ (mem_range.mp i.property)

lemma old_max {m : ℕ} (i : ↥(initial m)) : i ≤ terminal m := old_le i

variable {K : Type} [Field K] {m k p : ℕ}

lemma extends_one (hk : m+1 ≤ k) (x : Inputs K k (m+1))
    (hd : dep (rows (initial m) k p x) (lastRow k p (m+1) x))
    (f : ↥(initial m) → K) (hf : (rows (initial m) k p x).vecMulLinear f = 0)
    (l : ℕ) (hl : l ≤ k) : output p f l x = 0 := by
  by_cases h : l < k
  · exact congrFun hf ⟨l,h⟩
  have eq : l = k := by omega
  subst l
  obtain ⟨g, hg⟩ := hd
  let v (i : ↥(initial m)) : Fin k := ⟨k-(m+1)+i.val, by have := old_le i; omega⟩
  have repr (i : ↥(initial m)) :
      read p x (i.val+k) =
      ∑ j : ↥(initial m), g j * read p x (j.val + (v i).val) := by
    rw [show i.val+k = m+1+(v i).val by dsimp [v]; omega]
    exact (congrFun hg (v i)).symm
  unfold output
  simp_rw [repr, mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro j _
  have hj : ∑ i : ↥(initial m), f i * read p x (i.val+(v j).val) = 0 :=
    congrFun hf (v j)
  calc
    _ = g j * ∑ i : ↥(initial m), f i * read p x (i.val+(v j).val) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      rw [show j.val+(v i).val = i.val+(v j).val by dsimp [v]; omega, mul_left_comm]
    _ = 0 := by rw [hj,mul_zero]

variable [Fintype K]

lemma terminal_exists (hk : m+1 ≤ k) (x : Inputs K k (m+1))
    (hd : dep (rows (initial m) k p x) (lastRow k p (m+1) x))
    (hb : ¬full (rows (initial m) k p x)) :
    (lines (rows (initial m) k p x) (terminal m)).Nonempty := by
  let C := rows (initial m) k p x
  let T := univ.filter fun i : ↥(initial m) => ∃ f, C.vecMulLinear f = 0 ∧ f i ≠ 0
  have hn : T.Nonempty := by
    by_contra h
    apply hb
    rw [full, ← Matrix.vecMul_injective_iff, ← Matrix.coe_vecMulLinear,
      injective_iff_map_eq_zero]
    intro f hf
    funext i
    by_contra hi
    exact h ⟨i, mem_filter.mpr ⟨mem_univ _, f,hf,hi⟩⟩
  let t := T.max' hn
  obtain ⟨f,hf,ht⟩ := (mem_filter.mp (T.max'_mem hn)).2
  have htop : t = terminal m := by
    by_contra ne
    have hl : t.val < m := lt_of_le_of_ne (old_le t) (fun e => ne (Subtype.ext e))
    have z : f (terminal m) = 0 := by
      apply Classical.byContradiction; intro h
      have le : terminal m ≤ t := T.le_max' _ (mem_filter.mpr ⟨mem_univ _,f,hf,h⟩)
      exact (not_le.mpr hl) le
    let next (i : ↥(initial m)) : ↥(initial m) :=
      if hi : i.val < m then ⟨i.val+1, mem_range.mpr (by omega)⟩ else terminal m
    let g : ↥(initial m) → K := ∑ i : ↥(initial m), (Pi.single (next i) (f i) : ↥(initial m) → K)
    have hg : C.vecMulLinear g = 0 := by
      unfold g
      rw [map_sum]
      funext j
      rw [Finset.sum_apply]
      refine Eq.trans ?_ (extends_one hk x hd f hf (j.val+1) (by omega))
      apply sum_congr rfl
      intro i _
      rw [Matrix.vecMulLinear_apply, Matrix.single_vecMul, Pi.smul_apply, smul_eq_mul]
      by_cases h : i.val < m
      · dsimp [C,rows,next]
        rw [dif_pos h]
        simp only
        rw [show i.val+1+j.val = i.val+(j.val+1) by omega]
      have he : i = terminal m := Subtype.ext (le_antisymm (old_le i) (le_of_not_gt h))
      simp [he, z]
    let u : ↥(initial m) := ⟨t.val+1,mem_range.mpr (by omega)⟩
    have hgu : g u ≠ 0 := by
      unfold g
      rw [Finset.sum_apply, sum_eq_single t]
      · change (Pi.single (next t) (f t) : ↥(initial m) → K) u ≠ (0:K)
        rw [show next t = u by unfold next; rw [dif_pos hl], Pi.single_eq_same]
        exact ht
      · intro j _ hj
        by_cases he : j.val < m
        · have diff : u ≠ next j := by
            intro e
            apply hj
            apply Subtype.ext
            have := congrArg Subtype.val e
            simp [next,u,he] at this
            exact this.symm
          rw [Pi.single_apply, if_neg diff]
        have he' : j = terminal m := Subtype.ext (le_antisymm (old_le j) (le_of_not_gt he))
        simp [he', z]
      exact fun h => False.elim (h (mem_univ _))
    have heu : u ≤ t := T.le_max' _ (mem_filter.mpr ⟨mem_univ _,g,hg,hgu⟩)
    exact (not_le.mpr (show t < u from Nat.lt_succ_self _)) heu
  change f t ≠ 0 at ht
  rw [htop] at ht
  refine ⟨(f (terminal m))⁻¹ • f, mem_lines.mpr ⟨⟨?_,?_⟩,?_⟩⟩
  · exact inv_mul_cancel₀ ht
  · intro j hj
    exact False.elim (not_lt.mpr (old_max j) hj)
  · change C.vecMulLinear _ = 0
    rw [map_smul,hf,smul_zero]

end Anzis.Weighted
