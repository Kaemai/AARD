import RelationsTape

/-!
# The comparison for singleton and pair groups

The initial start is zero. A positive second coordinate d denotes a pair
at distance d below the width. The next group begins at least one width
after the last start of its predecessor. There is no bound on the number
of groups or any size threshold on the width.
-/

open Finset Module Submodule
noncomputable section
namespace Anzis.Relations

theorem bench_decreases (q n : ℕ) (hq : 1 < q) (hn : 0 < n) :
    bench q n < bench q (n-1) := by
  cases n with
  | zero => omega
  | succ n =>
    rw [bench_step, Nat.add_sub_cancel]
    exact mul_lt_of_lt_one_right (bench_pos _ _ hq) (sub_lt_self _ (by positivity))

/-- Zero distance encodes a singleton. Positive distance means one overlap. -/
def sizes (gs : List (ℕ × ℕ)) : List ℕ := gs.map Prod.snd

/-- A positive prescription already makes the comparison strict, even when
no two rows overlap. -/
theorem prescribed_groups (K : Type*) [Field K] [Fintype K] (n L p d : ℕ)
    (gs : List (ℕ × ℕ)) (h : separated n L ((0,d) :: gs))
    (hn : rows (d :: sizes gs) = n) (hp : 0 < p) (hp' : p ≤ n) :
    bench (Fintype.card K) (n-1) ≤ groupQ K n L p ((0,d) :: gs) := by
  rw [prescribed_reduction K n L p d gs h hn hp']
  exact prescribed_stronger K n p d _ hn hp hp'

theorem free_groupQ (K : Type*) [Field K] [Fintype K] (n L : ℕ)
    (gs : List (ℕ × ℕ)) (h : separated n L gs) :
    groupQ K n L 0 gs = attain (sizes gs) (⊥ : Submodule K (Fin n → K)) := by
  have ht (x : Fin L → K) : tape 0 x = x := by funext i; simp [tape]
  unfold groupQ
  simp_rw [ht]
  exact free_reduction gs h _

/-- Theorem 4, comparison part for groups of size at most two. -/
theorem groups_bound (K : Type*) [Field K] [Fintype K] (n L p d : ℕ)
    (gs : List (ℕ × ℕ)) (h : separated n L ((0,d) :: gs))
    (hn : rows (d :: sizes gs) = n) (hp : p ≤ n) :
    bench (Fintype.card K) n ≤ groupQ K n L p ((0,d) :: gs) := by
  by_cases hp0 : p = 0
  · subst p
    rw [free_groupQ K n L _ h]
    change bench _ _ ≤ attain (d :: sizes gs) _
    rw [attain_eq _ _ (by simp [hn])]
    have ha := completion_lower (d :: sizes gs) (⊥ : Submodule K (Fin n → K)) (by simp [hn])
    rwa [hn] at ha
  · exact le_trans (bench_decreases _ n Fintype.one_lt_card (by omega)).le
      (prescribed_groups K n L p d gs h hn (by omega) hp)

/-- Theorem 4, equality part in the same range. Any one overlapping pair
or any positive prescription makes the comparison strict. -/
theorem groups_equality (K : Type*) [Field K] [Fintype K] (n L p d : ℕ)
    (gs : List (ℕ × ℕ)) (h : separated n L ((0,d) :: gs))
    (hn : rows (d :: sizes gs) = n) (hp : p ≤ n)
    (hshort : ∀ e ∈ d :: sizes gs, e < n) :
    groupQ K n L p ((0,d) :: gs) = bench (Fintype.card K) n ↔
      p = 0 ∧ ∀ e ∈ d :: sizes gs, e = 0 := by
  constructor
  · intro he
    have hp0 : p = 0 := by
      by_contra hne
      have h' := prescribed_groups K n L p d gs h hn (by omega) hp
      rw [he] at h'
      exact (not_le_of_gt (bench_decreases (Fintype.card K) n Fintype.one_lt_card (by omega))) h'
    refine ⟨hp0,?_⟩
    intro e he'
    refine Classical.byContradiction fun hne => ?_
    have hs := strict_of_pair K _ hn e he' (Nat.pos_of_ne_zero hne) (hshort e he')
    rw [hp0, free_groupQ K n L _ h] at he
    exact hs.ne he.symm
  · rintro ⟨rfl,hs⟩
    rw [free_groupQ K n L _ h]
    change attain (d :: sizes gs) _ = _
    rw [attain_eq _ _ (by simp [hn]), singleton_equality _ _ (by simp [hn]) hs, hn]

end Anzis.Relations
