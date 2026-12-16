/-
AARD mechanism analysis -- the number of failing shifts for a real spectrum (R28, R99), and the
sign at a dominant term (R87).

A sum of exponential terms `∑ c_d ξ_d^m` with positive bases, read at the integers `m`:
its zeros are no more than the sign changes of its coefficients, listed by increasing base
(the rule of signs of Descartes in Laguerre's form, proved here for integer arguments by
differences in place of derivatives), and so fewer than the number of its terms. With real bases
of both signs each parity class of shifts fails entirely or at fewer shifts than there are terms.

The proof is elementary and holds over every linearly ordered field. A weak alternation is a list
of increasing arguments at which the values are alternately `≥ 0` and `≤ 0`. Dividing by `ρ^m`
keeps an alternation, taking differences shortens it by one argument, and a choice of `ρ` between
two bases removes one sign change of the coefficients.

Produced using Claude to execute and run the generator architecture built by Kareem Ibrahem.
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open Finset

namespace Aard

section Signs

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- `WeakAlt s r`: the sequence `s` on the integers has `r` weak sign changes, that is `r + 1`
increasing arguments at which its values are alternately `≥ 0` and `≤ 0`. A zero counts for both
signs. -/
def WeakAlt (s : ℤ → K) (r : ℕ) : Prop :=
  ∃ (n : ℕ → ℤ) (σ : K), σ ≠ 0 ∧ (∀ i < r, n i < n (i + 1)) ∧
    ∀ i ≤ r, 0 ≤ (-1) ^ i * σ * s (n i)

omit [IsStrictOrderedRing K] in
theorem weakAlt_mono (s : ℤ → K) {r r' : ℕ} (h : WeakAlt s r) (hr : r' ≤ r) : WeakAlt s r' := by
  obtain ⟨n, σ, hσ, hn, hs⟩ := h
  exact ⟨n, σ, hσ, fun i hi => hn i (lt_of_lt_of_le hi hr), fun i hi => hs i (le_trans hi hr)⟩

/-- If a difference of two values is `≥ 0` after multiplication by `c`, so is one step between. -/
theorem exists_step_nonneg_aux (v : ℤ → K) (c : K) (a : ℤ) (k : ℕ) :
    0 ≤ c * (v (a + 1 + k) - v a) →
      ∃ m, a ≤ m ∧ m < a + 1 + k ∧ 0 ≤ c * (v (m + 1) - v m) := by
  induction k with
  | zero =>
    intro h
    refine ⟨a, le_refl a, by simp, ?_⟩
    simpa using h
  | succ k ih =>
    intro h
    have e0 : a + 1 + ((k + 1 : ℕ) : ℤ) = a + 1 + k + 1 := by push_cast; ring
    rw [e0] at h ⊢
    by_cases h1 : 0 ≤ c * (v (a + 1 + k + 1) - v (a + 1 + k))
    · exact ⟨a + 1 + k, by omega, by omega, h1⟩
    · have h2 : 0 ≤ c * (v (a + 1 + k) - v a) := by
        have e : c * (v (a + 1 + k + 1) - v a)
            = c * (v (a + 1 + k + 1) - v (a + 1 + k)) + c * (v (a + 1 + k) - v a) := by ring
        rw [e] at h
        have h1' := not_le.mp h1
        linarith
      obtain ⟨m, hm1, hm2, hm3⟩ := ih h2
      exact ⟨m, hm1, by omega, hm3⟩

theorem exists_step_nonneg (v : ℤ → K) (c : K) (a b : ℤ) (hab : a < b)
    (h : 0 ≤ c * (v b - v a)) : ∃ m, a ≤ m ∧ m < b ∧ 0 ≤ c * (v (m + 1) - v m) := by
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ b - a - 1 by omega)
  have hb : b = a + 1 + k := by omega
  subst hb
  exact exists_step_nonneg_aux v c a k h

/-- **The step that replaces Rolle's theorem.** The differences of a sequence with `r + 1` weak
sign changes have `r` weak sign changes. -/
theorem weakAlt_diff (v : ℤ → K) (r : ℕ) (h : WeakAlt v (r + 1)) :
    WeakAlt (fun m => v (m + 1) - v m) r := by
  obtain ⟨n, σ, hσ, hn, hs⟩ := h
  have key : ∀ i, ∃ m : ℤ, i ≤ r → (n i ≤ m ∧ m < n (i + 1) ∧
      0 ≤ (-1) ^ (i + 1) * σ * (v (m + 1) - v m)) := by
    intro i
    by_cases hi : i ≤ r
    · have h0 := hs i (by omega)
      have h1 := hs (i + 1) (by omega)
      have hlt := hn i (by omega)
      have hsum : 0 ≤ (-1) ^ (i + 1) * σ * (v (n (i + 1)) - v (n i)) := by
        have e : (-1 : K) ^ (i + 1) * σ * (v (n (i + 1)) - v (n i))
            = (-1) ^ (i + 1) * σ * v (n (i + 1)) + (-1) ^ i * σ * v (n i) := by
          rw [pow_succ]; ring
        rw [e]; exact add_nonneg h1 h0
      obtain ⟨m, hm1, hm2, hm3⟩ := exists_step_nonneg v _ (n i) (n (i + 1)) hlt hsum
      exact ⟨m, fun _ => ⟨hm1, hm2, hm3⟩⟩
    · exact ⟨0, fun h' => absurd h' hi⟩
  choose m hm using key
  refine ⟨m, -σ, neg_ne_zero.mpr hσ, ?_, ?_⟩
  · intro i hi
    have h1 := (hm i (by omega)).2.1
    have h2 := (hm (i + 1) (by omega)).1
    exact lt_of_lt_of_le h1 h2
  · intro i hi
    have h3 := (hm i hi).2.2
    have e : (-1 : K) ^ i * -σ * (v (m i + 1) - v (m i))
        = (-1) ^ (i + 1) * σ * (v (m i + 1) - v (m i)) := by
      rw [pow_succ]; ring
    show 0 ≤ (-1 : K) ^ i * -σ * (v (m i + 1) - v (m i))
    rw [e]; exact h3

/-- Multiplying by a positive sequence keeps the weak sign changes. -/
theorem weakAlt_mul_pos (s g : ℤ → K) (hg : ∀ m, 0 < g m) (r : ℕ) (h : WeakAlt s r) :
    WeakAlt (fun m => g m * s m) r := by
  obtain ⟨n, σ, hσ, hn, hs⟩ := h
  refine ⟨n, σ, hσ, hn, fun i hi => ?_⟩
  have e : (-1 : K) ^ i * σ * (g (n i) * s (n i)) = g (n i) * ((-1) ^ i * σ * s (n i)) := by ring
  show 0 ≤ (-1 : K) ^ i * σ * (g (n i) * s (n i))
  rw [e]; exact mul_nonneg (hg _).le (hs i hi)

/-- A sequence of one strict sign has no weak sign change. -/
theorem not_weakAlt_of_pos (s : ℤ → K) (c : K) (h : ∀ m, 0 < c * s m) : ¬ WeakAlt s 1 := by
  rintro ⟨n, σ, hσ, -, hs⟩
  have h0 := hs 0 (by omega)
  have h1 := hs 1 (by omega)
  simp only [pow_zero, one_mul, pow_one] at h0 h1
  have p0 := h (n 0)
  have p1 := h (n 1)
  have hs0 : s (n 0) ≠ 0 := by intro e; rw [e, mul_zero] at p0; exact lt_irrefl _ p0
  have hs1 : s (n 1) ≠ 0 := by intro e; rw [e, mul_zero] at p1; exact lt_irrefl _ p1
  have hc : c ≠ 0 := by intro e; rw [e, zero_mul] at p0; exact lt_irrefl _ p0
  have q0 : 0 < s (n 0) * s (n 0) := mul_self_pos.mpr hs0
  have q1 : 0 < s (n 1) * s (n 1) := mul_self_pos.mpr hs1
  have a0 : 0 ≤ σ * c * (s (n 0) * s (n 0)) := by
    have := mul_nonneg h0 p0.le
    have e : σ * s (n 0) * (c * s (n 0)) = σ * c * (s (n 0) * s (n 0)) := by ring
    rwa [e] at this
  have a1 : 0 ≤ -(σ * c) * (s (n 1) * s (n 1)) := by
    have := mul_nonneg h1 p1.le
    have e : -1 * σ * s (n 1) * (c * s (n 1)) = -(σ * c) * (s (n 1) * s (n 1)) := by ring
    rwa [e] at this
  have b0 : 0 ≤ σ * c := by
    by_contra hneg
    exact absurd a0 (not_le.mpr (mul_neg_of_neg_of_pos (not_le.mp hneg) q0))
  have b1 : σ * c ≤ 0 := by
    by_contra hpos
    exact absurd a1 (not_le.mpr
      (mul_neg_of_neg_of_pos (neg_neg_of_pos (not_le.mp hpos)) q1))
  exact (mul_ne_zero hσ hc) (le_antisymm b1 b0)

/-- One argument before the first zero, then the zeros. -/
def prependArg (m : ℕ → ℤ) : ℕ → ℤ
  | 0 => m 0 - 1
  | i + 1 => m i

/-- `D` zeros give `D` weak sign changes. -/
theorem weakAlt_of_zeros (u : ℤ → K) (D : ℕ) (m : ℕ → ℤ)
    (hm : ∀ i, i + 1 < D → m i < m (i + 1)) (hz : ∀ i < D, u (m i) = 0) : WeakAlt u D := by
  refine ⟨prependArg m, if 0 ≤ u (m 0 - 1) then 1 else -1, ?_, ?_, ?_⟩
  · split_ifs
    · exact one_ne_zero
    · exact neg_ne_zero.mpr one_ne_zero
  · intro i hi
    cases i with
    | zero => show m 0 - 1 < m 0; omega
    | succ i => show m i < m (i + 1); exact hm i hi
  · intro i hi
    cases i with
    | zero =>
      show 0 ≤ (-1 : K) ^ 0 * (if 0 ≤ u (m 0 - 1) then 1 else -1) * u (m 0 - 1)
      split_ifs with h
      · simpa using h
      · have h' := not_le.mp h
        have e : (-1 : K) ^ 0 * -1 * u (m 0 - 1) = -u (m 0 - 1) := by ring
        rw [e]; linarith
    | succ i =>
      show 0 ≤ (-1 : K) ^ (i + 1) * (if 0 ≤ u (m 0 - 1) then 1 else -1) * u (m i)
      rw [hz i (by omega), mul_zero]

/-- The zeros in a finite set give as many weak sign changes. -/
theorem weakAlt_of_zero_set (u : ℤ → K) (F : Finset ℤ) (hF : ∀ m ∈ F, u m = 0) :
    WeakAlt u F.card := by
  refine weakAlt_of_zeros u F.card
    (fun i => if h : i < F.card then F.orderEmbOfFin rfl ⟨i, h⟩ else 0) ?_ ?_
  · intro i hi
    have h1 : i < F.card := by omega
    simp only [h1, hi, ↓reduceDIte]
    exact (F.orderEmbOfFin rfl).strictMono (by simp [Fin.lt_def])
  · intro i hi
    simp only [hi, ↓reduceDIte]
    exact hF _ (Finset.orderEmbOfFin_mem F rfl ⟨i, hi⟩)

/-- A sum of exponential terms, read at the integers. -/
def expSum {ι : Type*} (s : Finset ι) (c ξ : ι → K) (m : ℤ) : K := ∑ d ∈ s, c d * ξ d ^ m

omit [IsStrictOrderedRing K] in
/-- Dividing by `ρ^m` and taking differences multiplies the coefficient of the base `ξ` by
`ξ/ρ - 1` and replaces the base by `ξ/ρ`. -/
theorem expSum_scale_diff {ι : Type*} (s : Finset ι) (c ξ : ι → K) (ρ : K) (hρ : 0 < ρ)
    (hpos : ∀ d ∈ s, 0 < ξ d) (m : ℤ) :
    (ρ ^ (m + 1))⁻¹ * expSum s c ξ (m + 1) - (ρ ^ m)⁻¹ * expSum s c ξ m
      = expSum s (fun d => c d * (ξ d / ρ - 1)) (fun d => ξ d / ρ) m := by
  unfold expSum
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun d hd => ?_)
  have hb : ρ ^ m ≠ 0 := zpow_ne_zero m hρ.ne'
  have hρ' : ρ ≠ 0 := hρ.ne'
  rw [div_zpow, zpow_add_one₀ hρ', zpow_add_one₀ (hpos d hd).ne']
  field_simp

/-- The step of the induction: one weak sign change is spent on each division and difference. -/
theorem weakAlt_expSum_step {ι : Type*} (s : Finset ι) (c ξ : ι → K) (ρ : K) (hρ : 0 < ρ)
    (hpos : ∀ d ∈ s, 0 < ξ d) (r : ℕ) (h : WeakAlt (expSum s c ξ) (r + 1)) :
    WeakAlt (expSum s (fun d => c d * (ξ d / ρ - 1)) (fun d => ξ d / ρ)) r := by
  have h1 := weakAlt_mul_pos (expSum s c ξ) (fun m => (ρ ^ m)⁻¹)
    (fun m => inv_pos.mpr (zpow_pos hρ m)) _ h
  have h2 := weakAlt_diff _ r h1
  have e : (fun m : ℤ => (ρ ^ (m + 1))⁻¹ * expSum s c ξ (m + 1) - (ρ ^ m)⁻¹ * expSum s c ξ m)
      = expSum s (fun d => c d * (ξ d / ρ - 1)) (fun d => ξ d / ρ) :=
    funext (fun m => expSum_scale_diff s c ξ ρ hρ hpos m)
  rw [← e]
  exact h2

/-- A sum of `k + 1` exponential terms with distinct positive bases and nonzero coefficients has
fewer than `k + 1` weak sign changes. -/
theorem expSum_not_weakAlt {ι : Type*} [DecidableEq ι] :
    ∀ (k : ℕ) (s : Finset ι) (c ξ : ι → K), s.card = k + 1 → (∀ d ∈ s, 0 < ξ d) →
      Set.InjOn ξ s → (∀ d ∈ s, c d ≠ 0) → ¬ WeakAlt (expSum s c ξ) (k + 1) := by
  intro k
  induction k with
  | zero =>
    intro s c ξ hcard hpos _ hc
    obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hcard
    apply not_weakAlt_of_pos _ (c j)
    intro m
    simp only [expSum, Finset.sum_singleton]
    have h1 : 0 < ξ j ^ m := zpow_pos (hpos j (Finset.mem_singleton_self j)) m
    have h2 : 0 < c j * c j := mul_self_pos.mpr (hc j (Finset.mem_singleton_self j))
    have e : c j * (c j * ξ j ^ m) = c j * c j * ξ j ^ m := by ring
    rw [e]; exact mul_pos h2 h1
  | succ k ih =>
    intro s c ξ hcard hpos hinj hc hw
    obtain ⟨j, hj⟩ : s.Nonempty := Finset.card_pos.mp (by omega)
    have hρ := hpos j hj
    have hw' := weakAlt_expSum_step s c ξ (ξ j) hρ hpos (k + 1) hw
    have herase : expSum (s.erase j) (fun d => c d * (ξ d / ξ j - 1)) (fun d => ξ d / ξ j)
        = expSum s (fun d => c d * (ξ d / ξ j - 1)) (fun d => ξ d / ξ j) := by
      funext m
      unfold expSum
      apply Finset.sum_erase
      show c j * (ξ j / ξ j - 1) * (ξ j / ξ j) ^ m = 0
      rw [div_self hρ.ne', sub_self, mul_zero, zero_mul]
    rw [← herase] at hw'
    refine ih (s.erase j) _ _ ?_ ?_ ?_ ?_ hw'
    · rw [Finset.card_erase_of_mem hj, hcard]; rfl
    · intro d hd
      exact div_pos (hpos d (Finset.mem_of_mem_erase hd)) hρ
    · intro a ha b hb hab
      have hab' : ξ a = ξ b := by
        have := congrArg (fun x => x * ξ j) hab
        simpa [div_mul_cancel₀ _ hρ.ne'] using this
      exact hinj (Finset.mem_of_mem_erase (Finset.mem_coe.mp ha))
        (Finset.mem_of_mem_erase (Finset.mem_coe.mp hb)) hab'
    · intro d hd
      have hdj : d ≠ j := Finset.ne_of_mem_erase hd
      have hne : ξ d ≠ ξ j := fun e => hdj (hinj (Finset.mem_of_mem_erase hd) hj e)
      refine mul_ne_zero (hc d (Finset.mem_of_mem_erase hd)) ?_
      intro e
      have h1 : ξ d / ξ j = 1 := sub_eq_zero.mp e
      exact hne ((div_eq_one_iff_eq hρ.ne').mp h1)

/-- **R99, the bound by the number of terms.** A sum of `D` exponential terms with distinct
positive bases and nonzero coefficients vanishes at fewer than `D` integers. For the window
sequence of a matrix with positive products this is: at most `D - 1` failing shifts among all
integers. -/
theorem expSum_card_zeros_lt {ι : Type*} [DecidableEq ι] (s : Finset ι) (c ξ : ι → K)
    (hs : s.Nonempty) (hpos : ∀ d ∈ s, 0 < ξ d) (hinj : Set.InjOn ξ s) (hc : ∀ d ∈ s, c d ≠ 0)
    (F : Finset ℤ) (hF : ∀ m ∈ F, expSum s c ξ m = 0) : F.card < s.card := by
  by_contra hge
  obtain ⟨k, hk⟩ : ∃ k, s.card = k + 1 :=
    ⟨s.card - 1, by have := Finset.card_pos.mpr hs; omega⟩
  have hw := weakAlt_mono _ (weakAlt_of_zero_set (expSum s c ξ) F hF) (not_lt.mp hge)
  rw [hk] at hw
  exact expSum_not_weakAlt k s c ξ hk hpos hinj hc hw

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Terms with equal bases are collected: the sum is the sum over the distinct bases `y` with
the combined coefficient `∑ c d` over the `d` with `ξ d = y`, where that coefficient is not `0`. -/
theorem expSum_collect {ι : Type*} [DecidableEq K] (s : Finset ι) (c ξ : ι → K) (m : ℤ) :
    expSum s c ξ m
      = expSum ((s.image ξ).filter (fun y => (∑ d ∈ s with ξ d = y, c d) ≠ 0))
          (fun y => ∑ d ∈ s with ξ d = y, c d) id m := by
  unfold expSum
  rw [Finset.sum_filter_of_ne]
  · symm
    apply Finset.sum_image'
    intro i _
    show (∑ d ∈ s with ξ d = ξ i, c d) * ξ i ^ m = ∑ j ∈ s with ξ j = ξ i, c j * ξ j ^ m
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [(Finset.mem_filter.mp hj).2]
  · intro y _ hy h0
    apply hy
    show (∑ d ∈ s with ξ d = y, c d) * id y ^ m = 0
    rw [h0, zero_mul]

/-- **R99, bases that may coincide.** A sum of `D` exponential terms with positive bases vanishes
at every integer or at fewer than `D` integers: terms with equal bases are collected first. -/
theorem expSum_zero_or_few_zeros {ι : Type*} (s : Finset ι) (c ξ : ι → K)
    (hpos : ∀ d ∈ s, 0 < ξ d) :
    (∀ m : ℤ, expSum s c ξ m = 0) ∨
      ∀ F : Finset ℤ, (∀ m ∈ F, expSum s c ξ m = 0) → F.card < s.card := by
  classical
  by_cases hT : (s.image ξ).filter (fun y => (∑ d ∈ s with ξ d = y, c d) ≠ 0) = ∅
  · left
    intro m
    rw [expSum_collect s c ξ m, hT]
    simp [expSum]
  · right
    intro F hF
    have h1 := expSum_card_zeros_lt _ (fun y => ∑ d ∈ s with ξ d = y, c d) id
      (Finset.nonempty_of_ne_empty hT)
      (by
        intro y hy
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hy).1
        exact hpos d hd)
      (Set.injOn_id _)
      (fun y hy => (Finset.mem_filter.mp hy).2)
      F (fun m hm => by rw [← expSum_collect s c ξ m]; exact hF m hm)
    exact lt_of_lt_of_le h1
      (le_trans (Finset.card_filter_le _ _) Finset.card_image_le)

/-- **R99, a class that fails entirely.** A sum of exponential terms with positive bases vanishes
at every integer exactly when every combined coefficient vanishes. -/
theorem expSum_eq_zero_iff {ι : Type*} (s : Finset ι) (c ξ : ι → K)
    (hpos : ∀ d ∈ s, 0 < ξ d) :
    (∀ m : ℤ, expSum s c ξ m = 0) ↔ ∀ y : K, (∑ d ∈ s with ξ d = y, c d) = 0 := by
  constructor
  · intro h y
    by_contra hy
    have hys : y ∈ s.image ξ := by
      by_contra hn
      apply hy
      apply Finset.sum_eq_zero
      intro d hd
      exact absurd (Finset.mem_image.mpr ⟨d, (Finset.mem_filter.mp hd).1, (Finset.mem_filter.mp hd).2⟩) hn
    have hne : ((s.image ξ).filter (fun y => (∑ d ∈ s with ξ d = y, c d) ≠ 0)).Nonempty :=
      ⟨y, Finset.mem_filter.mpr ⟨hys, hy⟩⟩
    have h1 := expSum_card_zeros_lt _ (fun y => ∑ d ∈ s with ξ d = y, c d) id hne
      (by
        intro z hz
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hz).1
        exact hpos d hd)
      (Set.injOn_id _)
      (fun z hz => (Finset.mem_filter.mp hz).2)
      ((Finset.range s.card).image (fun i : ℕ => (i : ℤ)))
      (fun m _ => by rw [← expSum_collect s c ξ m]; exact h m)
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range] at h1
    have h2 := le_trans (Finset.card_filter_le (s.image ξ)
      (fun y => (∑ d ∈ s with ξ d = y, c d) ≠ 0)) (Finset.card_image_le (s := s) (f := ξ))
    omega
  · intro h m
    have hT : (s.image ξ).filter (fun y => (∑ d ∈ s with ξ d = y, c d) ≠ 0) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro y _ hy
      exact hy (h y)
    rw [expSum_collect s c ξ m, hT]
    simp [expSum]

/-- **R99 with R46.** If a sum of `D` exponential terms with distinct positive bases and nonzero
coefficients vanishes at `D - 1` integers, it vanishes at no other integer. -/
theorem expSum_zeros_exhausted {ι : Type*} [DecidableEq ι] (s : Finset ι) (c ξ : ι → K)
    (hpos : ∀ d ∈ s, 0 < ξ d) (hinj : Set.InjOn ξ s) (hc : ∀ d ∈ s, c d ≠ 0)
    (F : Finset ℤ) (hF : ∀ m ∈ F, expSum s c ξ m = 0) (hcard : F.card + 1 = s.card)
    (m : ℤ) (hm : expSum s c ξ m = 0) : m ∈ F := by
  by_contra hmF
  have hs : s.Nonempty := Finset.card_pos.mp (by omega)
  have h := expSum_card_zeros_lt s c ξ hs hpos hinj hc (insert m F) (by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hm
    · exact hF x hx)
  rw [Finset.card_insert_of_notMem hmF] at h
  omega

/-- **R99, real bases of both signs.** Let the bases be nonzero. On each class of shifts modulo
`2` the sum vanishes at every shift or at fewer shifts than it has terms. So a window sequence
with `D` real products has whole failing classes of parity, and outside them at most
`2 (D - 1)` failing shifts. -/
theorem expSum_parity_class {ι : Type*} (s : Finset ι) (c ξ : ι → K)
    (hne : ∀ d ∈ s, ξ d ≠ 0) (ε : ℤ) :
    (∀ j : ℤ, expSum s c ξ (2 * j + ε) = 0) ∨
      ∀ F : Finset ℤ, (∀ j ∈ F, expSum s c ξ (2 * j + ε) = 0) → F.card < s.card := by
  have key : ∀ j : ℤ, expSum s c ξ (2 * j + ε)
      = expSum s (fun d => c d * ξ d ^ ε) (fun d => ξ d * ξ d) j := by
    intro j
    unfold expSum
    refine Finset.sum_congr rfl (fun d hd => ?_)
    rw [zpow_add₀ (hne d hd), zpow_mul, zpow_two]
    ring
  rcases expSum_zero_or_few_zeros s (fun d => c d * ξ d ^ ε) (fun d => ξ d * ξ d)
    (fun d hd => mul_self_pos.mpr (hne d hd)) with h | h
  · left
    intro j
    rw [key j]; exact h j
  · right
    intro F hF
    exact h F (fun j hj => by rw [← key j]; exact hF j hj)

/-- The number of sign changes in the list of coefficients `c 0, …, c (D - 1)`. -/
def signChanges (c : ℕ → K) (D : ℕ) : ℕ :=
  ((range (D - 1)).filter (fun d => c d * c (d + 1) < 0)).card

omit [IsStrictOrderedRing K] in
theorem signChanges_lt (c : ℕ → K) (D : ℕ) (hD : 0 < D) : signChanges c D < D := by
  unfold signChanges
  have h1 := Finset.card_filter_le (range (D - 1)) (fun d => c d * c (d + 1) < 0)
  rw [Finset.card_range] at h1
  omega

/-- The rule of signs for weak sign changes, by induction on the sign changes of the
coefficients. -/
theorem descartes_aux (D : ℕ) (hD : 0 < D) :
    ∀ (V : ℕ) (c ξ : ℕ → K), (∀ d < D, 0 < ξ d) → (∀ d, d + 1 < D → ξ d < ξ (d + 1)) →
      (∀ d < D, c d ≠ 0) → signChanges c D = V →
      ¬ WeakAlt (expSum (range D) c ξ) (V + 1) := by
  intro V
  induction V with
  | zero =>
    intro c ξ hpos _ hc hV
    have hcons : ∀ d, d + 1 < D → 0 < c d * c (d + 1) := by
      intro d hd
      have hnot : ¬ c d * c (d + 1) < 0 := by
        intro h
        have hmem : d ∈ (range (D - 1)).filter (fun d => c d * c (d + 1) < 0) :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h⟩
        rw [Finset.card_eq_zero.mp hV] at hmem
        exact absurd hmem (Finset.notMem_empty d)
      exact lt_of_le_of_ne (not_lt.mp hnot)
        (Ne.symm (mul_ne_zero (hc d (by omega)) (hc (d + 1) hd)))
    have hall : ∀ d, d < D → 0 < c 0 * c d := by
      intro d
      induction d with
      | zero => intro _; exact mul_self_pos.mpr (hc 0 hD)
      | succ d ihd =>
        intro hd
        have h1 := ihd (by omega)
        have h2 := hcons d hd
        have h3 : 0 < c d * c d := mul_self_pos.mpr (hc d (by omega))
        have e : (c 0 * c d) * (c d * c (d + 1)) = (c 0 * c (d + 1)) * (c d * c d) := by ring
        have h4 : 0 < (c 0 * c (d + 1)) * (c d * c d) := by rw [← e]; exact mul_pos h1 h2
        exact (mul_pos_iff_of_pos_right h3).mp h4
    apply not_weakAlt_of_pos _ (c 0)
    intro m
    unfold expSum
    rw [Finset.mul_sum]
    apply Finset.sum_pos
    · intro d hd
      have h1 := hall d (Finset.mem_range.mp hd)
      have h2 := zpow_pos (hpos d (Finset.mem_range.mp hd)) m
      rw [← mul_assoc]; exact mul_pos h1 h2
    · exact ⟨0, Finset.mem_range.mpr hD⟩
  | succ k ih =>
    intro c ξ hpos hmono hc hV hw
    have hne : ((range (D - 1)).filter (fun d => c d * c (d + 1) < 0)).Nonempty := by
      apply Finset.card_pos.mp
      unfold signChanges at hV
      omega
    obtain ⟨j, hjmem⟩ := hne
    obtain ⟨hjr, hjneg⟩ := Finset.mem_filter.mp hjmem
    have hj1 : j + 1 < D := by have := Finset.mem_range.mp hjr; omega
    have hlt := hmono j hj1
    have hρ1 : ξ j < (ξ j + ξ (j + 1)) / 2 := by linarith
    have hρ2 : (ξ j + ξ (j + 1)) / 2 < ξ (j + 1) := by linarith
    have hρ : 0 < (ξ j + ξ (j + 1)) / 2 := lt_trans (hpos j (by omega)) hρ1
    generalize (ξ j + ξ (j + 1)) / 2 = ρ at hρ1 hρ2 hρ
    have hle : ∀ a b, a ≤ b → b < D → ξ a ≤ ξ b := by
      intro a b hab
      induction b, hab using Nat.le_induction with
      | base => intro _; exact le_refl _
      | succ b _ ihb => intro hb; exact le_trans (ihb (by omega)) (hmono b hb).le
    have htneg : ∀ d, d ≤ j → ξ d / ρ - 1 < 0 := by
      intro d hd
      have h1 := hle d j hd (by omega)
      rw [sub_neg, div_lt_one hρ]; exact lt_of_le_of_lt h1 hρ1
    have htpos : ∀ d, j + 1 ≤ d → d < D → 0 < ξ d / ρ - 1 := by
      intro d hd hdD
      have h1 := hle (j + 1) d hd hdD
      rw [sub_pos, one_lt_div hρ]; exact lt_of_lt_of_le hρ2 h1
    have htt : ∀ d, d ≠ j → d + 1 < D → 0 < (ξ d / ρ - 1) * (ξ (d + 1) / ρ - 1) := by
      intro d hdj hd
      rcases Nat.lt_or_ge d j with h | h
      · exact mul_pos_of_neg_of_neg (htneg d h.le) (htneg (d + 1) h)
      · exact mul_pos (htpos d (by omega) (by omega)) (htpos (d + 1) (by omega) hd)
    have hw' := weakAlt_expSum_step (range D) c ξ ρ hρ
      (fun d hd => hpos d (Finset.mem_range.mp hd)) (k + 1) hw
    refine ih (fun d => c d * (ξ d / ρ - 1)) (fun d => ξ d / ρ) ?_ ?_ ?_ ?_ hw'
    · intro d hd; exact div_pos (hpos d hd) hρ
    · intro d hd; exact div_lt_div_of_pos_right (hmono d hd) hρ
    · intro d hd
      refine mul_ne_zero (hc d hd) ?_
      rcases Nat.lt_or_ge j d with h | h
      · exact (htpos d h hd).ne'
      · exact (htneg d h).ne
    · unfold signChanges at hV ⊢
      have hset : (range (D - 1)).filter
            (fun d => (c d * (ξ d / ρ - 1)) * (c (d + 1) * (ξ (d + 1) / ρ - 1)) < 0)
          = ((range (D - 1)).filter (fun d => c d * c (d + 1) < 0)).erase j := by
        ext d
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_range]
        have e : (c d * (ξ d / ρ - 1)) * (c (d + 1) * (ξ (d + 1) / ρ - 1))
            = (c d * c (d + 1)) * ((ξ d / ρ - 1) * (ξ (d + 1) / ρ - 1)) := by ring
        constructor
        · rintro ⟨hd, hneg⟩
          have hdj : d ≠ j := by
            intro hdj
            subst hdj
            have h3 : 0 < (c d * c (d + 1)) * ((ξ d / ρ - 1) * (ξ (d + 1) / ρ - 1)) :=
              mul_pos_of_neg_of_neg hjneg
                (mul_neg_of_neg_of_pos (htneg d (le_refl d)) (htpos (d + 1) (le_refl _) hj1))
            rw [e] at hneg
            exact lt_asymm h3 hneg
          refine ⟨hdj, hd, ?_⟩
          have ht := htt d hdj (by omega)
          rw [e] at hneg
          by_contra hge
          exact absurd hneg (not_lt.mpr (mul_nonneg (not_lt.mp hge) ht.le))
        · rintro ⟨hdj, hd, hneg⟩
          refine ⟨hd, ?_⟩
          rw [e]
          exact mul_neg_of_neg_of_pos hneg (htt d hdj (by omega))
      show ((range (D - 1)).filter
        (fun d => (c d * (ξ d / ρ - 1)) * (c (d + 1) * (ξ (d + 1) / ρ - 1)) < 0)).card = k
      rw [hset, Finset.card_erase_of_mem hjmem, hV]
      rfl

/-- **R28 and R99: the rule of signs at the integers.** Let `ξ 0 < ξ 1 < ⋯ < ξ (D - 1)` be
positive and let the coefficients be nonzero. The sum of the terms `c d · (ξ d)^m` vanishes at no
more integers `m` than the list of its coefficients has sign changes. For a window sequence with
positive products: the failing shifts, among all integers, are at most as many as the sign
changes of the coefficients listed by increasing product. -/
theorem descartes_zeros (D : ℕ) (hD : 0 < D) (c ξ : ℕ → K) (hpos : ∀ d < D, 0 < ξ d)
    (hmono : ∀ d, d + 1 < D → ξ d < ξ (d + 1)) (hc : ∀ d < D, c d ≠ 0)
    (F : Finset ℤ) (hF : ∀ m ∈ F, expSum (range D) c ξ m = 0) :
    F.card ≤ signChanges c D := by
  by_contra hgt
  have hw := weakAlt_mono _ (weakAlt_of_zero_set _ F hF)
    (show signChanges c D + 1 ≤ F.card by omega)
  exact descartes_aux D hD _ c ξ hpos hmono hc rfl hw

/-- Coefficients of one sign: no failing shift at all. -/
theorem descartes_no_zero (D : ℕ) (hD : 0 < D) (c ξ : ℕ → K) (hpos : ∀ d < D, 0 < ξ d)
    (hmono : ∀ d, d + 1 < D → ξ d < ξ (d + 1)) (hc : ∀ d < D, c d ≠ 0)
    (hV : signChanges c D = 0) (m : ℤ) : expSum (range D) c ξ m ≠ 0 := by
  intro h0
  have h := descartes_zeros D hD c ξ hpos hmono hc {m} (by
    intro x hx
    rw [Finset.mem_singleton.mp hx]; exact h0)
  rw [hV, Finset.card_singleton] at h
  omega

/-- **R87, the sign at a dominant term.** If `|b| < |a|`, then `a + b` has the sign of `a`. With
`a` the dominant term of the window sequence at a shift and `b` the sum of the others, the sign of
the window sequence is the sign of its dominant term. -/
theorem dominant_sign (a b : K) (h : |b| < |a|) : 0 < a * (a + b) := by
  have h1 : a * (a + b) = a * a + a * b := by ring
  have h2 : -(|a| * |b|) ≤ a * b := by rw [← abs_mul]; exact neg_abs_le _
  have h3 : |a| * |b| < |a| * |a| :=
    mul_lt_mul_of_pos_left h (lt_of_le_of_lt (abs_nonneg b) h)
  have h4 : |a| * |a| = a * a := abs_mul_abs_self a
  rw [h1]
  linarith

end Signs

end Aard
