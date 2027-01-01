import RelationsMatrix

/-!
# A quantitative gain from one overlapping pair

The first pair sees every tape coordinate of its interval. This determines
its joint rank exactly and gives a lower bound on the final comparison after
arbitrary other independent singleton and pair groups.
-/

open Finset Module Submodule
noncomputable section
namespace Anzis.Relations

theorem joint_injective (K : Type*) [Field K] (n d : ℕ) (hd : d ≤ n) :
    Function.Injective ((first K n d).prod (second K n d)) := by
  intro x y h
  have h₁ : first K n d x = first K n d y := congrArg Prod.fst h
  have h₂ : second K n d x = second K n d y := congrArg Prod.snd h
  funext k
  by_cases hk : k.val < n
  · exact congrFun h₁ ⟨k,hk⟩
  · let i : Fin n := ⟨k.val-d,by omega⟩
    have hi : (⟨d + (i : ℕ), by omega⟩ : Fin (n+d)) = k := by
      apply Fin.ext
      change d + (k.val-d) = k.val
      omega
    have he := congrFun h₂ i
    change x (⟨d + (i : ℕ), by omega⟩ : Fin (n+d)) = y ⟨d + (i : ℕ), by omega⟩ at he
    rwa [hi] at he

/-- Exact improvement for a first pair at distance d. -/
def bonus (q n d : ℕ) : ℚ :=
  (q : ℚ) * (1 / (q : ℚ)^(n+d) - 1 / (q : ℚ)^(n+n))

theorem bonus_pos (q n d : ℕ) (hq : 1 < q) (hd : d < n) : 0 < bonus q n d := by
  have hq' : (1 : ℚ) < q := by exact_mod_cast hq
  exact mul_pos (by positivity) (sub_pos.mpr
    (one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_right₀ hq' (by omega))))

theorem first_gain (K : Type*) [Field K] [Fintype K] (n d : ℕ)
    (hd : 0 < d) (hlt : d < n) :
    prob (pairEvent (⊥ : Submodule K (Fin n → K)) d) =
      (1 - 1 / (Fintype.card K : ℚ)^n) *
      (1 - (Fintype.card K : ℚ) / (Fintype.card K : ℚ)^n) + bonus (Fintype.card K) n d := by
  have he : pairEvent (⊥ : Submodule K (Fin n → K)) d =
      fun x => two K (first K n d x) (second K n d x) := by
    funext x
    have h := two_iff (⊥ : Submodule K (Fin n → K)) (first K n d x) (second K n d x)
    simp only [two, ← map_smul, ← map_sub, ne_eq] at h
    simp only [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_bot] at h
    exact propext h.symm
  have g := pair_gain _ _ (first_surjective K n d) (difference_surjective n d hd)
  rw [LinearMap.finrank_range_of_inj (joint_injective K n d hlt.le),
    Module.finrank_pi, Fintype.card_fin, Module.finrank_pi, Fintype.card_fin] at g
  rw [he, add_comm _ (bonus _ _ _)]
  exact sub_eq_iff_eq_add.mp g

theorem attain_gain (K : Type*) [Field K] [Fintype K] (n d : ℕ) (ds : List ℕ)
    (hn : rows ds = n) (hm : d ∈ ds) (hd : 0 < d) (hlt : d < n) :
    bench (Fintype.card K) n + bench (Fintype.card K) (n-2) * bonus (Fintype.card K) n d ≤
      attain ds (⊥ : Submodule K (Fin n → K)) := by
  let W : Submodule K (Fin n → K) := ⊥
  have hp := List.perm_cons_erase hm
  have hr := (rows_perm hp).symm.trans hn
  rw [attain_perm hp, attain_eq _ _ (by simp [hr])]
  rw [rows, if_neg hd.ne', add_comm] at hr
  have he : blockEvent W d = pairEvent W d := by funext x; simp [blockEvent, hd.ne']
  refine le_trans ?_ (continuation W d _ (bench (Fintype.card K) (rows (ds.erase d))) ?_)
  · have hb := bench_pair (Fintype.card K) (rows (ds.erase d)) Fintype.one_lt_card
    rw [hr] at hb
    have hg := first_gain K n d hd hlt
    rw [he, show prob (pairEvent W d) = _ from hg, mul_add, ← hb,
      show n-2 = rows (ds.erase d) by omega]
  · intro x hx
    apply completion_lower
    rw [extend_dim _ _ _ hx, if_neg hd.ne']
    simp [W, add_comm 2, hr]

/-- A certified margin depending on one chosen pair, at any location in
the list. This estimate does not use the multiplicity of its distance. -/
theorem matrix_gain (K : Type*) [Field K] [Fintype K] (n L d : ℕ) (gs : List (ℕ × ℕ))
    (h : separated n L gs) (hn : rows (sizes gs) = n)
    (hm : d ∈ sizes gs) (hd : 0 < d) (hlt : d < n) :
    bench (Fintype.card K) n + bench (Fintype.card K) (n-2) * bonus (Fintype.card K) n d ≤
      matrixQ K n L 0 (starts gs) := by
  rw [matrix_eq K n L 0 gs h hn (by omega), free_groupQ K n L gs h]
  exact attain_gain K n d _ hn hm hd hlt

end Anzis.Relations
