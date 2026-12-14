/-
AARD mechanism analysis -- machine-checked core of the counting layer.

Everything here is about finite sets, finite groups and one integer recursion;
no linear algebra is needed.  Linear-algebra statements are in `Aard/Linear.lean`.

Produced using Claude to execute and run the generator architecture built by Kareem Ibrahem.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open Finset

namespace Aard

/-! ## 1. First moment = double counting

`θ` ranges over parameters, `x` over the points of a set `C`, and `P θ x` says "`θ` kills `x`".
The expected number of killed points is the sum of the kill probabilities. -/

theorem first_moment_exchange {Θ X : Type*} [Fintype Θ]
    (C : Finset X) (P : Θ → X → Prop) [∀ θ x, Decidable (P θ x)] :
    ∑ θ : Θ, (C.filter (fun x => P θ x)).card
      = ∑ x ∈ C, (univ.filter (fun θ => P θ x)).card := by
  simp only [card_filter]
  exact sum_comm

/-! ## 2. Union bound: the failure count is at most the first moment -/

theorem union_bound {Θ X : Type*} [Fintype Θ] [DecidableEq Θ]
    (S : Finset X) (P : Θ → X → Prop) [∀ θ x, Decidable (P θ x)] :
    (univ.filter (fun θ => ∃ x ∈ S, P θ x)).card
      ≤ ∑ x ∈ S, (univ.filter (fun θ => P θ x)).card := by
  have h : univ.filter (fun θ => ∃ x ∈ S, P θ x)
      = S.biUnion (fun x => univ.filter (fun θ => P θ x)) := by
    ext θ; simp
  rw [h]
  exact card_biUnion_le

/-! ## 3. Uniform pushforward (the kill law)

Every fibre of a homomorphism of finite groups is a translate of the kernel.  So a uniform
parameter is pushed to the uniform measure on the image, and `Pr[f θ = 0] = 1 / |image|`. -/

theorem fiber_card_eq_ker_card {G H : Type*} [AddGroup G] [AddGroup H] [Fintype G]
    [DecidableEq H] (f : G →+ H) (g₀ : G) :
    (univ.filter (fun g => f g = f g₀)).card = (univ.filter (fun g => f g = 0)).card := by
  symm
  apply card_bijective (fun g => g + g₀) (Equiv.addRight g₀).bijective
  intro g
  simp [map_add]

theorem card_eq_ker_mul_image {G H : Type*} [AddGroup G] [AddGroup H] [Fintype G]
    [DecidableEq H] (f : G →+ H) :
    Fintype.card G = (univ.filter (fun g => f g = 0)).card * (univ.image f).card := by
  have h : ∀ b ∈ univ.image f,
      (univ.filter (fun a => f a = b)).card = (univ.filter (fun g => f g = 0)).card := by
    intro b hb
    obtain ⟨g₀, -, rfl⟩ := mem_image.mp hb
    exact fiber_card_eq_ker_card f g₀
  rw [← card_univ, card_eq_sum_card_image f univ, sum_congr rfl h, sum_const, smul_eq_mul,
    mul_comm]

/-! ## 4. Kill events are never negatively correlated

For subgroups `H₁ H₂` of a finite group, `|H₁| |H₂| ≤ |H₁ ∩ H₂| |G|`, i.e.
`Pr[θ ∈ H₁] Pr[θ ∈ H₂] ≤ Pr[θ ∈ H₁ ∩ H₂]`. -/

theorem kill_events_correlate {G : Type*} [AddGroup G] [Finite G] (H₁ H₂ : AddSubgroup G) :
    Nat.card H₁ * Nat.card H₂ ≤ Nat.card (H₁ ⊓ H₂ : AddSubgroup G) * Nat.card G := by
  have h1 := H₁.card_mul_index
  have h2 := H₂.card_mul_index
  have h3 := (H₁ ⊓ H₂).card_mul_index
  have hle : (H₁ ⊓ H₂).index ≤ H₁.index * H₂.index := AddSubgroup.index_inf_le
  have hpos : 0 < (H₁ ⊓ H₂).index := Nat.pos_of_ne_zero AddSubgroup.index_ne_zero_of_finite
  apply Nat.le_of_mul_le_mul_right _ hpos
  calc Nat.card H₁ * Nat.card H₂ * (H₁ ⊓ H₂).index
      ≤ Nat.card H₁ * Nat.card H₂ * (H₁.index * H₂.index) := Nat.mul_le_mul_left _ hle
    _ = (Nat.card H₁ * H₁.index) * (Nat.card H₂ * H₂.index) := by ring
    _ = Nat.card G * Nat.card G := by rw [h1, h2]
    _ = Nat.card (H₁ ⊓ H₂ : AddSubgroup G) * Nat.card G * (H₁ ⊓ H₂).index := by
        rw [mul_right_comm, h3]

/-! ## 5. Families with bijective evaluation maps

`act h c` is the image of `c` under the multiplier `h`.  The only hypotheses are `act 0 c = 0`
and that `h ↦ act h c` is a bijection for every `c ≠ 0`.  Fields satisfy them, and so do
semifields (non-associative division algebras) and every other spread set.  The conclusion is
the general-position identity of A23 in counting form: summed over the nonzero multipliers, the
number of nonzero points of `C` sent to nonzero points of `N` is `|C \ 0| · |N \ 0|`. -/

theorem regular_family_identity {H V : Type*} [Fintype H] [Zero H] [Zero V]
    [DecidableEq H] [DecidableEq V]
    (act : H → V → V) (h0 : ∀ c, act 0 c = 0)
    (hbij : ∀ c, c ≠ 0 → Function.Bijective (fun h => act h c))
    (C N : Finset V) :
    ∑ h ∈ univ.filter (fun h : H => h ≠ 0),
        (C.filter (fun c => c ≠ 0 ∧ (act h c ∈ N ∧ act h c ≠ 0))).card
      = (C.filter (fun c => c ≠ 0)).card * (N.filter (fun v => v ≠ 0)).card := by
  have key : ∀ c ∈ C.filter (fun c => c ≠ 0),
      ((univ.filter (fun h : H => h ≠ 0)).filter (fun h => act h c ∈ N ∧ act h c ≠ 0)).card
        = (N.filter (fun v => v ≠ 0)).card := by
    intro c hc
    have hc0 : c ≠ 0 := (mem_filter.mp hc).2
    apply card_bijective (fun h => act h c) (hbij c hc0)
    intro h
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨-, hN, hne⟩
      exact ⟨hN, hne⟩
    · rintro ⟨hN, hne⟩
      refine ⟨?_, hN, hne⟩
      rintro rfl
      exact hne (h0 c)
  have split : ∀ h : H, C.filter (fun c => c ≠ 0 ∧ (act h c ∈ N ∧ act h c ≠ 0))
      = (C.filter (fun c => c ≠ 0)).filter (fun c => act h c ∈ N ∧ act h c ≠ 0) :=
    fun h => (filter_filter _ _ _).symm
  calc ∑ h ∈ univ.filter (fun h : H => h ≠ 0),
          (C.filter (fun c => c ≠ 0 ∧ (act h c ∈ N ∧ act h c ≠ 0))).card
      = ∑ h ∈ univ.filter (fun h : H => h ≠ 0), ∑ c ∈ C.filter (fun c => c ≠ 0),
          (if act h c ∈ N ∧ act h c ≠ 0 then 1 else 0) := by
        refine sum_congr rfl (fun h _ => ?_)
        rw [split h, card_filter]
    _ = ∑ c ∈ C.filter (fun c => c ≠ 0), ∑ h ∈ univ.filter (fun h : H => h ≠ 0),
          (if act h c ∈ N ∧ act h c ≠ 0 then 1 else 0) := sum_comm
    _ = ∑ c ∈ C.filter (fun c => c ≠ 0), (N.filter (fun v => v ≠ 0)).card := by
        refine sum_congr rfl (fun c hc => ?_)
        rw [← card_filter]
        exact key c hc
    _ = (C.filter (fun c => c ≠ 0)).card * (N.filter (fun v => v ≠ 0)).card := by
        rw [sum_const, smul_eq_mul]

/-- Consequence: at most `|C \ 0| · |N \ 0| / (q - 1)` multipliers fail, as soon as every failing
multiplier accounts for at least `q - 1` pairs (which scalar multiples provide). -/
theorem failing_multipliers_bound {H V : Type*} [Fintype H] [Zero H] [Zero V]
    [DecidableEq H] [DecidableEq V]
    (act : H → V → V) (h0 : ∀ c, act 0 c = 0)
    (hbij : ∀ c, c ≠ 0 → Function.Bijective (fun h => act h c))
    (C N : Finset V) (m : ℕ)
    (hm : ∀ h : H, h ≠ 0 → (∃ c ∈ C, c ≠ 0 ∧ (act h c ∈ N ∧ act h c ≠ 0)) →
      m ≤ (C.filter (fun c => c ≠ 0 ∧ (act h c ∈ N ∧ act h c ≠ 0))).card) :
    m * ((univ.filter (fun h : H => h ≠ 0)).filter
        (fun h => ∃ c ∈ C, c ≠ 0 ∧ (act h c ∈ N ∧ act h c ≠ 0))).card
      ≤ (C.filter (fun c => c ≠ 0)).card * (N.filter (fun v => v ≠ 0)).card := by
  rw [← regular_family_identity act h0 hbij C N]
  calc m * ((univ.filter (fun h : H => h ≠ 0)).filter
          (fun h => ∃ c ∈ C, c ≠ 0 ∧ (act h c ∈ N ∧ act h c ≠ 0))).card
      = ∑ _h ∈ (univ.filter (fun h : H => h ≠ 0)).filter
          (fun h => ∃ c ∈ C, c ≠ 0 ∧ (act h c ∈ N ∧ act h c ≠ 0)), m := by
        rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ h ∈ (univ.filter (fun h : H => h ≠ 0)).filter
          (fun h => ∃ c ∈ C, c ≠ 0 ∧ (act h c ∈ N ∧ act h c ≠ 0)),
          (C.filter (fun c => c ≠ 0 ∧ (act h c ∈ N ∧ act h c ≠ 0))).card := by
        refine sum_le_sum (fun h hh => ?_)
        have hh' := mem_filter.mp hh
        exact hm h (mem_filter.mp hh'.1).2 hh'.2
    _ ≤ ∑ h ∈ univ.filter (fun h : H => h ≠ 0),
          (C.filter (fun c => c ≠ 0 ∧ (act h c ∈ N ∧ act h c ≠ 0))).card :=
        sum_le_sum_of_subset (filter_subset _ _)

/-! ## 6. The rank-profile (flag) bound as a count

`B i` is the set of projective points that are new at step `i` of a flag, and `kill i θ x` says
that the `i`-th truncated sketch with parameter `θ` kills `x`.  If each point is killed by at
most `M i` parameters, the parameters failing at some step number at most `∑ |B i| · M i`.
With `|B i| = q^i` and `M i = q^(n-1-i)` this is `r · q^(n-1)`, i.e. probability `r/q`. -/

theorem flag_union_bound {Θ X : Type*} [Fintype Θ] [DecidableEq Θ] (r : ℕ)
    (B : ℕ → Finset X) (kill : ℕ → Θ → X → Prop) [∀ i θ x, Decidable (kill i θ x)]
    (M : ℕ → ℕ)
    (hM : ∀ i < r, ∀ x ∈ B i, (univ.filter (fun θ => kill i θ x)).card ≤ M i) :
    (univ.filter (fun θ => ∃ i ∈ range r, ∃ x ∈ B i, kill i θ x)).card
      ≤ ∑ i ∈ range r, (B i).card * M i := by
  have h : univ.filter (fun θ => ∃ i ∈ range r, ∃ x ∈ B i, kill i θ x)
      = (range r).biUnion (fun i => univ.filter (fun θ => ∃ x ∈ B i, kill i θ x)) := by
    ext θ; simp
  rw [h]
  refine card_biUnion_le.trans (sum_le_sum (fun i hi => ?_))
  refine (union_bound (B i) (kill i)).trans ?_
  calc ∑ x ∈ B i, (univ.filter (fun θ => kill i θ x)).card
      ≤ ∑ _x ∈ B i, M i := sum_le_sum (fun x hx => hM i (mem_range.mp hi) x hx)
    _ = (B i).card * M i := by rw [sum_const, smul_eq_mul]

theorem flag_bound_arith (q n r : ℕ) (hr : r ≤ n) :
    ∑ i ∈ range r, q ^ i * q ^ (n - 1 - i) = r * q ^ (n - 1) := by
  have h : ∀ i ∈ range r, q ^ i * q ^ (n - 1 - i) = q ^ (n - 1) := by
    intro i hi
    have hi' := mem_range.mp hi
    rw [← pow_add]
    congr 1
    omega
  rw [sum_congr rfl h, sum_const, card_range, smul_eq_mul]

/-! ## 7. The truncated q-binomial identity behind the sandwich bounds

`gb q n k` is the Gaussian binomial coefficient, defined by the q-Pascal rule; `tri j = j(j-1)/2`.
The identity says that the partial sums of the Möbius expansion alternate around their limit. -/

/-- Gaussian binomial coefficients by the q-Pascal recursion. -/
def gb (q : ℤ) : ℕ → ℕ → ℤ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => gb q n k + q ^ (k + 1) * gb q n (k + 1)

/-- Triangular numbers `j(j-1)/2`. -/
def tri : ℕ → ℕ
  | 0 => 0
  | j + 1 => tri j + j

theorem gb_succ_succ (q : ℤ) (n k : ℕ) :
    gb q (n + 1) (k + 1) = gb q n k + q ^ (k + 1) * gb q n (k + 1) := by
  rw [gb]

theorem tri_succ (j : ℕ) : tri (j + 1) = tri j + j := rfl

example : gb 2 4 2 = 35 := by decide
example : gb 3 4 2 = 130 := by decide

theorem q_bonferroni (q : ℤ) (d J : ℕ) :
    ∑ j ∈ range (J + 1), (-1 : ℤ) ^ j * q ^ tri j * gb q (d + 1) j
      = (-1) ^ J * q ^ tri (J + 1) * gb q d J := by
  induction J with
  | zero => simp [gb, tri]
  | succ J ih =>
    rw [sum_range_succ, ih, gb_succ_succ, tri_succ (J + 1)]
    ring

end Aard
