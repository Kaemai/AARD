import Statement
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
noncomputable section
open scoped Classical
open Fintype Module
namespace Anzis
variable {K : Type} [Field K] {k : ℕ} (T : Aug K k →ₗ[K] Aug K k)

def observeRow : ℕ → E K k →ₗ[K] K
  | 0 => out T
  | n+1 => (observeRow n).comp (state T)

def observe : E K k →ₗ[K] E K k :=
  LinearMap.pi (fun i => observeRow T i.val)

def silent (n : ℕ) : Submodule K (E K k) where
  carrier := {x | ∀ i < n, observeRow T i x = 0}
  add_mem' := fun {a b} ha hb i hi => by simp [ha i hi,hb i hi]
  zero_mem' := fun _ _ => by simp
  smul_mem' := fun t {x} hx i hi => by simp [hx i hi]

theorem stable_bad (n : ℕ) (hne : silent T n ≠ ⊥) (heq : silent T n ≤ silent T (n+1)) :
    Bad (domainOf K (∅ : Finset (Fin k))) T := by
  obtain ⟨x,hx,h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine ⟨{v | v.1 ∈ silent T n ∧ v.2 = 0},⟨(x,0), ⟨hx,rfl⟩,?_⟩,?_,?_⟩
  · exact fun h => h0 (congrArg Prod.fst h)
  · exact fun v hv => ⟨hv.2, by simp⟩
  · rintro ⟨v,t⟩ ⟨hv,ht⟩
    change t = 0 at ht
    subst t
    refine ⟨?_, heq hv 0 (Nat.zero_lt_succ n)⟩
    intro i hi
    exact heq hv (i+1) (Nat.succ_lt_succ hi)

theorem silent_trivial (h : ¬Bad (domainOf K (∅ : Finset (Fin k))) T) :
    silent T k = ⊥ := by
  have recBound (n : ℕ) (hne : silent T n ≠ ⊥) : finrank K (silent T n) + n ≤ k := by
    induction n with
    | zero =>
      have hh := (silent T 0).finrank_le
      rw [finrank_pi,card_fin] at hh
      exact hh
    | succ n ih =>
      have le : silent T (n+1) ≤ silent T n :=
        fun _ hx i hi => hx i (Nat.lt_succ_of_lt hi)
      have hprev : silent T n ≠ ⊥ := fun heq => hne (eq_bot_iff.mpr (heq ▸ le))
      have lt : silent T (n+1) < silent T n :=
        ⟨le, fun r => h (stable_bad T n hprev r)⟩
      have drop := Submodule.finrank_lt_finrank_of_lt lt
      have prev := ih hprev
      omega
  apply Classical.byContradiction
  intro hne
  have hb := recBound k hne
  exact hne (Submodule.finrank_eq_zero.mp (by omega))

theorem injective_iff : Function.Injective (observe T) ↔
    ¬Bad (domainOf K (∅ : Finset (Fin k))) T := by
  constructor
  · rintro inj ⟨S,⟨x,hx,hn⟩,sub,st⟩
    have h0 (n : ℕ) : ∀ v ∈ S, observeRow T n v.1 = 0 := by
      induction n with
      | zero =>
        rintro ⟨v,t⟩ hv
        have ht : t = 0 := (sub _ hv).1
        subst t
        exact (sub _ (st _ hv)).1
      | succ n ih =>
        rintro ⟨v,t⟩ hv
        have ht : t = 0 := (sub _ hv).1
        subst t
        exact ih _ (st _ hv)
    apply hn
    refine Prod.ext (inj ?_) (sub _ hx).1
    change observe T x.1 = observe T 0
    rw [map_zero]
    exact funext fun i => h0 i.val x hx
  · intro h
    rw [← LinearMap.ker_eq_bot]
    refine eq_bot_iff.mpr ?_
    intro x hx
    rw [← silent_trivial T h]
    exact fun i hi => congrFun (LinearMap.mem_ker.mp hx) ⟨i,hi⟩

end Anzis
