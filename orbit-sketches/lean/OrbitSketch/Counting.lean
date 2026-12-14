/-
Orbit sketches. Part 1: the counting lemma behind K12 (abstract form).

`A c` is a family of maps `V → V` indexed by coefficient vectors `c : ι → F`.
If `A` is homogeneous in `c`, and `A c` is a bijection for every `c ≠ 0`, then for any
subspace `N` the set of `h` with `A c h ∈ N` for some `c ≠ 0` is small:

  (|F| - 1) * |bad| ≤ (|F|^|ι| - 1) * |N|.

In the application `V` is the space of seeds, `A c h = h · (Σ_j c_j Z^j)`, and `N` is the
space of row vectors that vanish on the input subspace `W`.
-/
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Field.Basic
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Logic.Equiv.Option

namespace OrbitSketch

/-- Counting lemma, abstract form (the core of M4 / K12 in the no-small-factor case). -/
theorem card_bad_le {F V ι : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]
    [Finite V] [Finite ι]
    (A : (ι → F) → V → V)
    (hA : ∀ (u : F) (c : ι → F) (h : V), A (u • c) h = u • A c h)
    (hbij : ∀ c : ι → F, c ≠ 0 → Function.Bijective (A c))
    (N : Submodule F V) :
    (Nat.card F - 1) * Nat.card {h : V // ∃ c : ι → F, c ≠ 0 ∧ A c h ∈ N}
      ≤ (Nat.card F ^ Nat.card ι - 1) * Nat.card N := by
  classical
  -- a witness `w b` for every bad seed `b`
  have hw : ∀ b : {h : V // ∃ c : ι → F, c ≠ 0 ∧ A c h ∈ N},
      ∃ c : ι → F, c ≠ 0 ∧ A c b.1 ∈ N := fun b => b.2
  choose w hw0 hwN using hw
  -- scaling by a unit keeps a coefficient vector nonzero
  have hsm : ∀ (u : Fˣ) (c : ι → F), c ≠ 0 → (u : F) • c ≠ 0 := by
    intro u c hc h0
    apply hc
    funext i
    have h4 := congrFun h0 i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h4
    exact (mul_eq_zero.mp h4).resolve_left u.ne_zero
  -- the set of pairs (c, h) with c ≠ 0 and A c h ∈ N is finite
  have hfin : Finite (Σ c : {c : ι → F // c ≠ 0}, {h : V // A c.1 h ∈ N}) := by
    refine Finite.of_injective
      (fun x : (Σ c : {c : ι → F // c ≠ 0}, {h : V // A c.1 h ∈ N}) => (x.1.1, x.2.1)) ?_
    rintro ⟨⟨c, hc⟩, ⟨h, hh⟩⟩ ⟨⟨c', hc'⟩, ⟨h', hh'⟩⟩ heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    rfl
  -- each unit `u` gives another witness `u • w b`; this map is injective
  let g : Fˣ × {h : V // ∃ c : ι → F, c ≠ 0 ∧ A c h ∈ N} →
      (Σ c : {c : ι → F // c ≠ 0}, {h : V // A c.1 h ∈ N}) := fun p =>
    ⟨⟨(p.1 : F) • w p.2, hsm p.1 _ (hw0 p.2)⟩,
      ⟨p.2.1, by rw [hA]; exact N.smul_mem _ (hwN p.2)⟩⟩
  have hg : Function.Injective g := by
    rintro ⟨u, b⟩ ⟨u', b'⟩ h
    have hb : b = b' := Subtype.ext (congrArg (fun x => (x.2.1 : V)) h)
    subst hb
    have h1 : (u : F) • w b = (u' : F) • w b := congrArg (fun x => (x.1.1 : ι → F)) h
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (hw0 b)
    have h2 := congrFun h1 i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h2 hi
    exact Prod.ext (Units.ext (mul_right_cancel₀ hi h2)) rfl
  have hcard := Nat.card_le_card_of_injective g hg
  -- every fibre over `c ≠ 0` is in bijection with `N`
  have hfib : ∀ c : {c : ι → F // c ≠ 0}, Nat.card {h : V // A c.1 h ∈ N} = Nat.card N :=
    fun c => Nat.card_congr
      ((Equiv.ofBijective (A c.1) (hbij c.1 c.2)).subtypeEquiv (fun _ => Iff.rfl))
  have : Fintype {c : ι → F // c ≠ 0} := Fintype.ofFinite _
  rw [Nat.card_prod, Nat.card_units, Nat.card_sigma] at hcard
  simp only [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hcard
  -- the number of nonzero coefficient vectors
  have hne : Fintype.card {c : ι → F // c ≠ 0} = Nat.card F ^ Nat.card ι - 1 := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_fun (α := ι) (β := F)]
    have h3 := Finite.card_option (α := {c : ι → F // c ≠ 0})
    rw [Nat.card_congr (Equiv.optionSubtypeNe (0 : ι → F))] at h3
    omega
  rw [hne] at hcard
  exact hcard

end OrbitSketch
