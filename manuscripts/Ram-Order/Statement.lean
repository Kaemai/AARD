import Std
import Mathlib.Data.Nat.Choose.Sum

namespace RestrictionOrder
/-- A one-step change of successive domain dimensions. -/
structure Profile (a : Nat) (r : Nat → Nat) : Prop where
  zero : r 0 = 0
  first : r 1 = 1
  bounds : ∀ t, min a t ≤ r t ∧ r t ≤ t
  step : ∀ t, r (t+1) ≤ r t ∨ (r t = t ∧ r (t+1) = t+1)
  tail : ∃ N, ∀ t, N ≤ t → r t = a

def small (u : Nat) (r s : Nat → Nat) (t : Nat) :=
  max (min u t) (r t + s t - t)

def large (u : Nat) (r s : Nat → Nat) (t : Nat) :=
  r t + s t - small u r s t

def Convex (D : Nat → Nat) := ∀ t, 2 * D (t+1) ≤ D t + D (t+2)

/-- u and v are the weights of the intersection and union of two sets
    of primary columns. D is the lower endpoint. -/
def LocalReplacement : Prop :=
  ∀ (a b u v : Nat) (r s D : Nat → Nat), u ≤ a → u ≤ b → u+v = a+b →
    Profile a r → Profile b s → Convex D → Convex (fun t => D t + r t + s t) →
    Profile u (small u r s) ∧ Profile v (large u r s) ∧
    Convex (fun t => D t + small u r s t) ∧
    ∀ t, small u r s t ≤ r t ∧
      small u r s t + large u r s t = r t + s t ∧
      (small u r s t = min u t ∨ large u r s t = t)

/-- At a fixed depth t, L and P are cumulative lower bounds and
    cumulative increments. The local condition forces every prefix. -/
def PrefixLaw : Prop :=
  ∀ (d t : Nat) (L P : Nat → Nat), L 0 = 0 → P 0 = 0 →
    (∀ i, i < d → L i ≤ L (i+1) ∧ P i ≤ P (i+1) ∧
        L (i+1) - L i ≤ P (i+1) - P i ∧ P (i+1) - P i ≤ t) →
    (∀ i, i+1 < d → L (i+1) - L i ≤ L (i+1+1) - L (i+1) ∧
        (L (i+1) - L i = P (i+1) - P i ∨ P (i+1+1) - P (i+1) = t)) →
    ∀ j, j ≤ d → P j = max (L j) (P d - (d-j)*t)

/-- An earlier facet misses at least one descent vertex of the later one.
    Every descent vertex can be exchanged by moving earlier. -/
def ShellingCriterion : Prop :=
  ∀ (C V : Type) [DecidableEq V] (earlier : C → C → Prop) (F D : C → Finset V),
    (∀ g, D g ⊆ F g) →
    (∀ f g, earlier f g → ¬ D g ⊆ F f) →
    (∀ g, ∀ i ∈ D g, ∃ h, earlier h g ∧ F h ∩ F g = (F g).erase i) →
    ∀ f g, earlier f g → ∃ h, earlier h g ∧ F f ∩ F g ⊆ F h ∩ F g ∧
      ∃ i ∈ F g, F h ∩ F g = (F g).erase i

/-- Invert the rank-set counts obtained from unique refinement. -/
def FlagInversion : Prop :=
  ∀ (C : Type) [Fintype C] (D : C → Finset ℕ) (J : Finset ℕ),
    (∑ I ∈ J.powerset, (-1 : ℤ)^I.card *
      ∑ g : C, if D g ⊆ J \ I then (1 : ℤ) else 0) =
    ∑ g : C, if D g = J then (1 : ℤ) else 0

def ChainLaws : Prop := LocalReplacement ∧ PrefixLaw ∧ ShellingCriterion ∧ FlagInversion
end RestrictionOrder
