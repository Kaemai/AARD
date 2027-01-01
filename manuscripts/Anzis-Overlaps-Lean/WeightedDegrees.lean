import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Accounting for the feasible degrees

Anzis, weighted dependent extensions, Section 2.3.
A missing prescribed pivot leaves a gap in the set of exponents. This
makes the exponent map injective even for a prefix with arbitrary overlaps.
-/

open Finset

namespace Anzis.Weighted

/-- The image of feasible degrees lies in a single geometric progression,
and no exponent in it occurs twice. The subtraction by one in the bound
keeps the constant term of the telescoping sum. -/
theorem degree_sum_strong (S : Finset ℕ) (u p : ℕ) (q : ℚ) (hq : 1 < q) :
    ∑ h ∈ (Finset.range u).filter (fun h => ∀ i ∈ S, i + h + 1 ≠ p),
      (q-1)*q^(h + (S.filter (fun i => i+h+1 < p)).card) ≤ q^(max u p) - 1 := by
  let D := (range u).filter (fun h => ∀ i ∈ S, i + h + 1 ≠ p)
  let L := fun h : ℕ => S.filter fun i => i+h+1 < p
  let E := fun h : ℕ => h + (L h).card
  have inc : StrictMonoOn E (↑D : Set ℕ) := by
    intro a _ b hb hab
    have feasible : ∀ i ∈ S, i + b + 1 ≠ p := (mem_filter.mp hb).2
    have sub : L b ⊆ L a := by
      intro i hi
      obtain ⟨hi, hl⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨hi, by omega⟩
    have holes : L a \ L b ⊆ Ico (p-b) (p-(a+1)) := by
      intro i hi
      obtain ⟨hia, hib⟩ := mem_sdiff.mp hi
      obtain ⟨hi, hl⟩ := mem_filter.mp hia
      have hne := feasible i hi
      have hge : ¬ i+b+1 < p := fun h => hib (mem_filter.mpr ⟨hi,h⟩)
      exact mem_Ico.mpr (by omega)
    have size := card_le_card holes
    rw [Nat.card_Ico] at size
    have split := card_sdiff_add_card_eq_card sub
    dsimp [E]
    omega
  have bounded : D.image E ⊆ range (max u p) := by
    intro x hx
    obtain ⟨h, hh, rfl⟩ := mem_image.mp hx
    have hu := mem_range.mp (mem_filter.mp hh).1
    have sub : L h ⊆ range (p-(h+1)) := by
      intro i hi
      have := (mem_filter.mp hi).2
      exact mem_range.mpr (by omega)
    have size := card_le_card sub
    rw [card_range] at size
    apply mem_range.mpr
    dsimp [E]
    omega
  let w := fun j : ℕ => (q-1)*q^j
  have hp : 0 ≤ q := by linarith
  have hw (j : ℕ) : 0 ≤ w j := mul_nonneg (sub_nonneg.mpr hq.le) (pow_nonneg hp _)
  have telescopes (m : ℕ) : ∑ j ∈ range m, w j = q^m - 1 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, ih, pow_succ]
      dsimp [w]
      ring
  change ∑ h ∈ D, w (E h) ≤ _
  rw [← sum_image inc.injOn, ← telescopes]
  exact sum_le_sum_of_subset_of_nonneg bounded fun i _ _ => hw i

theorem degree_sum (S : Finset ℕ) (u p : ℕ) (q : ℚ) (hq : 1 < q) :
    ∑ h ∈ (Finset.range u).filter (fun h => ∀ i ∈ S, i + h + 1 ≠ p),
      (q-1)*q^(h + (S.filter (fun i => i+h+1 < p)).card) ≤ q^(max u p) :=
  (degree_sum_strong S u p q hq).trans (sub_le_self _ zero_le_one)


open scoped Classical

/-- The highest index of a nonzero coefficient. -/
def HasTop {K : Type} [Field K] {k : ℕ} (f : Fin k → K) (h : ℕ) : Prop :=
  (∃ i : Fin k, i.val = h ∧ f i ≠ 0) ∧ ∀ j : Fin k, h < j.val → f j = 0

theorem existsUnique_hasTop {K : Type} [Field K] {k : ℕ}
    (f : Fin k → K) (hf : f ≠ 0) : ∃! h : ℕ, HasTop f h := by
  let A := univ.filter (fun i => f i ≠ 0)
  have hn : A.Nonempty := by
    by_contra hh
    apply hf
    funext i
    by_contra hi
    exact hh ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  let m := A.max' hn
  have hm : f m ≠ 0 := (mem_filter.mp (A.max'_mem hn)).2
  have le (i : Fin k) (hi : f i ≠ 0) : i.val ≤ m.val :=
    le_max' A i (mem_filter.mpr ⟨mem_univ _, hi⟩)
  refine ⟨m.val, ⟨⟨m, rfl, hm⟩, ?_⟩, ?_⟩
  · intro j hj
    exact by_contra fun h => (not_le.mpr hj) (le j h)
  · rintro h ⟨⟨i, rfl, hi⟩, top⟩
    exact le_antisymm (le i hi) (le_of_not_gt fun gt => hm (top m gt))

theorem degree_card (K : Type) [Field K] [Fintype K] (k h : ℕ) :
    ((Finset.univ.filter (fun f : Fin k → K => HasTop f h)).card : ℚ) ≤
      ((Fintype.card K : ℚ) - 1) * (Fintype.card K : ℚ)^h := by
  let A := univ.filter (fun f : Fin k → K => HasTop f h)
  let pad := fun (f : Fin k → K) (i : ℕ) => if hi : i < k then f ⟨i,hi⟩ else 0
  have at_idx (f : Fin k → K) (i : Fin k) : pad f i.val = f i := by
    simp [pad]
  have hn (f : ↥A) : pad f.val h ≠ 0 := by
    obtain ⟨i, hi, hne⟩ := (mem_filter.mp f.property).2.1
    rwa [← hi, at_idx]
  let encode : ↥A → {z : K // z ≠ 0} × (Fin h → K) :=
    fun f => (⟨pad f.val h, hn f⟩, fun i => pad f.val i.val)
  have inj : Function.Injective encode := by
    intro f g e
    apply Subtype.ext
    funext i
    rcases lt_trichotomy i.val h with lt | eq | gt
    · have hfg := congrFun (congrArg Prod.snd e) ⟨i.val,lt⟩
      change pad f.val i.val = pad g.val i.val at hfg
      simpa only [at_idx] using hfg
    · have hfg : pad f.val h = pad g.val h := congrArg (fun t => t.1.val) e
      rwa [← eq, at_idx, at_idx] at hfg
    · exact ((mem_filter.mp f.property).2.2 i gt).trans
        ((mem_filter.mp g.property).2.2 i gt).symm
  have bound := Fintype.card_le_of_injective encode inj
  have ct : Fintype.card {z : K // z ≠ 0} = Fintype.card K - 1 := by
    simp
  rw [Fintype.card_coe, Fintype.card_prod, ct, Fintype.card_fun, Fintype.card_fin] at bound
  have hk : 1 ≤ Fintype.card K := Fintype.card_pos
  have hb := Nat.cast_le (α := ℚ) |>.mpr bound
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hk, Nat.cast_one] at hb
  exact hb

end Anzis.Weighted
