/-
Reusing one Toeplitz seed: Theorem 7, the bound for random inputs.

The share of `d`-tuples of inputs of length `m` that are not jointly uniform at output length
`k` is at most `(q^d - 1)/(q - 1) · q^((d-1)(k-1) - m)`.

The proof is a union bound over primitive relations, as in the paper. The count of primitive
tuples (Lemma 4) is replaced by an inequality that is enough for the bound: every tuple of
exact degree `k - 1` is a monic multiple of at most one primitive tuple.

Produced using Claude Mythos 5.2 (Anthropic) to execute and run the generator architecture built by
Kareem Ibrahem, within his AARD protocol (Arithmetic Abstraction and Relational Discovery).
-/
import ToeplitzSolutions
import Mathlib.RingTheory.PrincipalIdealDomain

open Polynomial

namespace Toeplitz

variable {F : Type*} [Field F] {m k d : ℕ}

/-! ### Primitive tuples of polynomials -/

/-- A tuple of polynomials is primitive (its entries have no common factor) when some
combination of them is `1`. -/
def Unimodular (a : Fin d → F[X]) : Prop :=
  ∃ w : Fin d → F[X], ∑ l, w l * a l = 1

/-- Every nonzero tuple is a nonzero polynomial times a primitive tuple. -/
theorem exists_unimodular_decomp (a : Fin d → F[X]) (ha : a ≠ 0) :
    ∃ (g : F[X]) (f : Fin d → F[X]), g ≠ 0 ∧ (∀ l, a l = g * f l) ∧ Unimodular f := by
  obtain ⟨g, hgdef⟩ : ∃ g, g = Submodule.IsPrincipal.generator (Ideal.span (Set.range a)) :=
    ⟨_, rfl⟩
  have hI : Ideal.span {g} = Ideal.span (Set.range a) := by
    rw [hgdef]
    exact Ideal.span_singleton_generator _
  have hdvd : ∀ l, g ∣ a l := by
    intro l
    have h : a l ∈ Ideal.span (Set.range a) := Ideal.subset_span ⟨l, rfl⟩
    rw [← hI, Ideal.mem_span_singleton] at h
    exact h
  have hgI : g ∈ Submodule.span F[X] (Set.range a) := by
    rw [hgdef]
    exact Submodule.IsPrincipal.generator_mem (Ideal.span (Set.range a))
  obtain ⟨c, hc⟩ := (mem_span_range_iff_exists_fun F[X]).mp hgI
  simp only [smul_eq_mul] at hc
  have hg : g ≠ 0 := by
    intro h0
    apply ha
    funext l
    have h := hdvd l
    rw [h0, zero_dvd_iff] at h
    exact h
  choose f hf using hdvd
  refine ⟨g, f, hg, hf, c, ?_⟩
  apply mul_left_cancel₀ hg
  rw [mul_one, Finset.mul_sum]
  have h2 : ∑ l, g * (c l * f l) = ∑ l, c l * a l :=
    Finset.sum_congr rfl fun l _ => by
      rw [hf l]
      ring
  rw [h2, hc]

/-- The largest degree among the entries of a tuple. -/
noncomputable def height (f : Fin d → F[X]) : ℕ :=
  Finset.univ.sup fun l => (f l).natDegree

theorem natDegree_le_height (f : Fin d → F[X]) (l : Fin d) : (f l).natDegree ≤ height f :=
  Finset.le_sup (f := fun l => (f l).natDegree) (Finset.mem_univ l)

/-- In a primitive tuple some nonzero entry has the largest degree. -/
theorem exists_height_eq (f : Fin d → F[X]) (hf : Unimodular f) :
    ∃ l₀, f l₀ ≠ 0 ∧ (f l₀).natDegree = height f := by
  obtain ⟨w, hw⟩ := hf
  have hex : ∃ l, f l ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have : ∑ l, w l * f l = 0 := Finset.sum_eq_zero fun l _ => by rw [hcon l, mul_zero]
    rw [this] at hw
    exact zero_ne_one hw
  obtain ⟨l₂, hl₂⟩ := hex
  obtain ⟨l₁, -, hl₁⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨l₂, Finset.mem_univ l₂⟩
    (fun l => (f l).natDegree)
  by_cases h1 : f l₁ = 0
  · refine ⟨l₂, hl₂, ?_⟩
    have hz : height f = 0 := by
      unfold height
      rw [hl₁, h1, natDegree_zero]
    have := natDegree_le_height f l₂
    omega
  · exact ⟨l₁, h1, hl₁.symm⟩

/-- A tuple is a monic multiple of at most one primitive tuple. -/
theorem unimodular_unique {f f' : Fin d → F[X]} (hf : Unimodular f) (hf' : Unimodular f')
    {h h' : F[X]} (hh : h.Monic) (hh' : h'.Monic) (heq : ∀ l, h * f l = h' * f' l) : f = f' := by
  obtain ⟨w, hw⟩ := hf
  obtain ⟨w', hw'⟩ := hf'
  have h1 : h = h' * ∑ l, w l * f' l := by
    calc h = h * ∑ l, w l * f l := by rw [hw, mul_one]
      _ = ∑ l, w l * (h * f l) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring
      _ = ∑ l, w l * (h' * f' l) := Finset.sum_congr rfl fun l _ => by rw [heq l]
      _ = h' * ∑ l, w l * f' l := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring
  have h2 : h' = h * ∑ l, w' l * f l := by
    calc h' = h' * ∑ l, w' l * f' l := by rw [hw', mul_one]
      _ = ∑ l, w' l * (h' * f' l) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring
      _ = ∑ l, w' l * (h * f l) := Finset.sum_congr rfl fun l _ => by rw [heq l]
      _ = h * ∑ l, w' l * f l := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring
  set s := ∑ l, w l * f' l with hs
  set s' := ∑ l, w' l * f l with hs'
  have hss : s * s' = 1 := by
    have : h * (s * s') = h * 1 := by
      rw [mul_one]
      nth_rewrite 2 [h1]
      rw [h2]
      ring
    exact mul_left_cancel₀ hh.ne_zero this
  have hsm : s.Monic := by
    have hl : h.leadingCoeff = h'.leadingCoeff * s.leadingCoeff := by
      rw [← leadingCoeff_mul, ← h1]
    rw [hh.leadingCoeff, hh'.leadingCoeff, one_mul] at hl
    exact hl.symm
  have hs1 : s = 1 := hsm.eq_one_of_isUnit (isUnit_of_mul_eq_one s s' hss)
  rw [hs1, mul_one] at h1
  funext l
  have := heq l
  rw [h1] at this
  exact mul_left_cancel₀ hh'.ne_zero this

/-! ### Coefficient vectors of length `K + 1` -/

theorem natDegree_toPoly_le {K : ℕ} (v : Fin (K + 1) → F) : (toPoly v).natDegree ≤ K := by
  by_cases h0 : toPoly v = 0
  · rw [h0, natDegree_zero]
    exact Nat.zero_le K
  · have := (natDegree_lt_iff_degree_lt h0).mpr (degree_toPoly_lt v)
    omega

/-- The largest degree among the entries of a tuple of coefficient vectors. -/
noncomputable def vheight {N : ℕ} (f : Fin d → Fin N → F) : ℕ :=
  height fun l => toPoly (f l)

theorem vheight_le {K : ℕ} (f : Fin d → Fin (K + 1) → F) : vheight f ≤ K := by
  unfold vheight height
  exact Finset.sup_le fun l _ => natDegree_toPoly_le (f l)

section Count

open Classical

variable [Fintype F]

omit [Field F] in
theorem card_tuples (d m : ℕ) : Fintype.card (Fin d → Fin m → F) = Nat.card F ^ (d * m) := by
  rw [← Nat.card_eq_fintype_card, Nat.card_fun, Nat.card_fun, Nat.card_eq_fintype_card (α := Fin d),
    Nat.card_eq_fintype_card (α := Fin m), Fintype.card_fin, Fintype.card_fin, ← pow_mul,
    Nat.mul_comm]

/-- The primitive tuples with entries of degree at most `K`. -/
noncomputable def primSet (F : Type*) [Field F] [Fintype F] (d K : ℕ) :
    Finset (Fin d → Fin (K + 1) → F) :=
  Finset.univ.filter fun f => Unimodular fun l => toPoly (f l)

/-- The tuples of exact degree `K`: some entry has a nonzero coefficient of `x^K`. -/
noncomputable def topSet (F : Type*) [Field F] [Fintype F] (d K : ℕ) :
    Finset (Fin d → Fin (K + 1) → F) :=
  Finset.univ.filter fun a => ∃ l, a l (Fin.last K) ≠ 0

/-- There are at most `q^(dK) (q^d - 1)` tuples of exact degree `K`. -/
theorem card_top_le (d K : ℕ) :
    (topSet F d K).card ≤ Nat.card F ^ (d * K) * (Nat.card F ^ d - 1) := by
  have hsplit := Finset.filter_card_add_filter_neg_card_eq_card
    (s := (Finset.univ : Finset (Fin d → Fin (K + 1) → F)))
    (fun a : Fin d → Fin (K + 1) → F => ∃ l, a l (Fin.last K) ≠ 0)
  rw [Finset.card_univ, card_tuples] at hsplit
  have hlow : Nat.card F ^ (d * K) ≤
      (Finset.univ.filter fun a : Fin d → Fin (K + 1) → F => ¬ ∃ l, a l (Fin.last K) ≠ 0).card := by
    rw [← card_tuples (F := F) d K, ← Finset.card_univ]
    apply Finset.card_le_card_of_injOn
      (fun (b : Fin d → Fin K → F) (l : Fin d) => (@Fin.snoc K (fun _ => F) (b l) 0))
    · intro b _
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      push_neg
      intro l
      exact Fin.snoc_last _ _
    · intro b _ b' _ hbb
      funext l i
      have := congrFun (congrFun hbb l) (Fin.castSucc i)
      simpa [Fin.snoc_castSucc] using this
  have hpow : Nat.card F ^ (d * (K + 1)) = Nat.card F ^ (d * K) * Nat.card F ^ d := by
    rw [← pow_add, Nat.mul_succ]
  have htop : (topSet F d K).card + Nat.card F ^ (d * K) ≤ Nat.card F ^ (d * K) * Nat.card F ^ d := by
    rw [← hpow, ← hsplit]
    exact Nat.add_le_add_left hlow _
  rw [Nat.mul_sub, Nat.mul_one]
  exact Nat.le_sub_of_add_le htop

/-- A primitive tuple of height `j ≤ K` has at least `q^(K - j)` monic multiples of exact
degree `K`. -/
theorem card_multiples_ge {K : ℕ} (f : Fin d → Fin (K + 1) → F)
    (hf : Unimodular fun l => toPoly (f l)) :
    Nat.card F ^ (K - vheight f) ≤
      ((topSet F d K).filter fun a =>
        ∃ h : F[X], h.Monic ∧ ∀ l, toPoly (a l) = h * toPoly (f l)).card := by
  have hjK : vheight f ≤ K := vheight_le f
  obtain ⟨l₀, hl₀ne, hl₀⟩ := exists_height_eq (fun l => toPoly (f l)) hf
  have hl₀' : (toPoly (f l₀)).natDegree = vheight f := hl₀
  have hmonic : ∀ c : Fin (K - vheight f) → F, (X ^ (K - vheight f) + toPoly c).Monic :=
    fun c => monic_X_pow_add (degree_toPoly_lt c)
  have hnd : ∀ c : Fin (K - vheight f) → F,
      (X ^ (K - vheight f) + toPoly c).natDegree = K - vheight f := by
    intro c
    apply natDegree_eq_of_degree_eq_some
    rw [degree_add_eq_left_of_degree_lt, degree_X_pow]
    rw [degree_X_pow]
    exact degree_toPoly_lt c
  have hdeg : ∀ (c : Fin (K - vheight f) → F) (l : Fin d),
      ((X ^ (K - vheight f) + toPoly c) * toPoly (f l)).degree < ((K + 1 : ℕ) : WithBot ℕ) := by
    intro c l
    apply degree_lt_of_natDegree_lt
    have h1 := natDegree_mul_le (p := X ^ (K - vheight f) + toPoly c) (q := toPoly (f l))
    have h2 : (toPoly (f l)).natDegree ≤ vheight f :=
      natDegree_le_height (fun l => toPoly (f l)) l
    rw [hnd c] at h1
    omega
  have hφ : ∀ (c : Fin (K - vheight f) → F) (l : Fin d),
      toPoly (coeffVec (K + 1) ((X ^ (K - vheight f) + toPoly c) * toPoly (f l))) =
        (X ^ (K - vheight f) + toPoly c) * toPoly (f l) :=
    fun c l => toPoly_coeffVec (hdeg c l)
  have hcard : Fintype.card (Fin (K - vheight f) → F) = Nat.card F ^ (K - vheight f) := by
    rw [← Nat.card_eq_fintype_card, natCard_fun_fin]
  rw [← hcard, ← Finset.card_univ]
  apply Finset.card_le_card_of_injOn
    (fun (c : Fin (K - vheight f) → F) (l : Fin d) =>
      coeffVec (K + 1) ((X ^ (K - vheight f) + toPoly c) * toPoly (f l)))
  · intro c _
    rw [Finset.mem_filter, topSet, Finset.mem_filter]
    refine ⟨⟨Finset.mem_univ _, l₀, ?_⟩, _, hmonic c, hφ c⟩
    have hne : (X ^ (K - vheight f) + toPoly c) * toPoly (f l₀) ≠ 0 :=
      mul_ne_zero (hmonic c).ne_zero hl₀ne
    have hK : ((X ^ (K - vheight f) + toPoly c) * toPoly (f l₀)).natDegree = K := by
      rw [natDegree_mul (hmonic c).ne_zero hl₀ne, hnd c, hl₀']
      omega
    have hcoef : ((X ^ (K - vheight f) + toPoly c) * toPoly (f l₀)).coeff K ≠ (0 : F) := by
      have h3 : ((X ^ (K - vheight f) + toPoly c) * toPoly (f l₀)).coeff
          ((X ^ (K - vheight f) + toPoly c) * toPoly (f l₀)).natDegree ≠ (0 : F) := by
        rw [coeff_natDegree]
        exact leadingCoeff_ne_zero.mpr hne
      rw [hK] at h3
      exact h3
    exact hcoef
  · intro c _ c' _ hcc
    have h1 : (X ^ (K - vheight f) + toPoly c) * toPoly (f l₀) =
        (X ^ (K - vheight f) + toPoly c') * toPoly (f l₀) := by
      rw [← hφ c l₀, ← hφ c' l₀]
      exact congrArg toPoly (congrFun hcc l₀)
    have h2 := mul_right_cancel₀ hl₀ne h1
    exact toPoly_injective (add_left_cancel h2)

/-- A tuple is a monic multiple of at most one primitive tuple. -/
theorem card_divisors_le_one {K : ℕ} (a : Fin d → Fin (K + 1) → F) :
    ((primSet F d K).filter fun f =>
      ∃ h : F[X], h.Monic ∧ ∀ l, toPoly (a l) = h * toPoly (f l)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro f hf f' hf'
  rw [Finset.mem_filter, primSet, Finset.mem_filter] at hf hf'
  obtain ⟨⟨-, hu⟩, h, hh, hfa⟩ := hf
  obtain ⟨⟨-, hu'⟩, h', hh', hfa'⟩ := hf'
  have key := unimodular_unique hu hu' hh hh' (fun l => (hfa l).symm.trans (hfa' l))
  funext l
  exact toPoly_injective (congrFun key l)

/-- **The inequality that replaces Lemma 4.** Summed over the primitive tuples `f` of degree at
most `K`, `q^(K - height f)` is at most the number of tuples of exact degree `K`. -/
theorem sum_pow_le_card_top (d K : ℕ) :
    ∑ f ∈ primSet F d K, Nat.card F ^ (K - vheight f) ≤ (topSet F d K).card := by
  have h := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := primSet F d K) (t := topSet F d K)
    (fun (f a : Fin d → Fin (K + 1) → F) =>
      ∃ h : F[X], h.Monic ∧ ∀ l, toPoly (a l) = h * toPoly (f l))
  have h1 : ∑ f ∈ primSet F d K, Nat.card F ^ (K - vheight f) ≤
      ∑ f ∈ primSet F d K, ((topSet F d K).bipartiteAbove
        (fun (f a : Fin d → Fin (K + 1) → F) =>
          ∃ h : F[X], h.Monic ∧ ∀ l, toPoly (a l) = h * toPoly (f l)) f).card := by
    apply Finset.sum_le_sum
    intro f hf
    rw [primSet, Finset.mem_filter] at hf
    exact card_multiples_ge f hf.2
  have h2 : ∑ a ∈ topSet F d K, ((primSet F d K).bipartiteBelow
      (fun (f a : Fin d → Fin (K + 1) → F) =>
        ∃ h : F[X], h.Monic ∧ ∀ l, toPoly (a l) = h * toPoly (f l)) a).card ≤
      ∑ _a ∈ topSet F d K, 1 := by
    apply Finset.sum_le_sum
    intro a _
    exact card_divisors_le_one a
  rw [h] at h1
  have h3 : ∑ _a ∈ topSet F d K, 1 = (topSet F d K).card := by simp
  exact h1.trans (h2.trans h3.le)

/-! ### The union bound -/

/-- The tuples of inputs that are not jointly uniform at output length `k`. -/
noncomputable def badSet (F : Type*) [Field F] [Fintype F] (d k m : ℕ) :
    Finset (Fin d → Fin m → F) :=
  Finset.univ.filter fun u => ¬ Function.Surjective (out k u)

omit [Fintype F] in
/-- A tuple that is not jointly uniform has a primitive relation of degree below `k`. -/
theorem exists_unimodular_relation {K : ℕ} (u : Fin d → Fin m → F)
    (hu : ¬ Function.Surjective (out (K + 1) u)) :
    ∃ f : Fin d → F[X], Unimodular f ∧ (∀ l, (f l).degree < ((K + 1 : ℕ) : WithBot ℕ)) ∧
      ∑ l, toPoly (u l) * f l = 0 := by
  rw [jointly_uniform_iff] at hu
  push_neg at hu
  obtain ⟨f, hfdeg, hrel, hfne⟩ := hu
  obtain ⟨g, f₀, hg, hfg, hprim⟩ := exists_unimodular_decomp f hfne
  refine ⟨f₀, hprim, ?_, ?_⟩
  · intro l
    have h1 : (f₀ l).degree ≤ (f₀ l * g).degree := degree_le_mul_left _ hg
    rw [mul_comm, ← hfg l] at h1
    exact lt_of_le_of_lt h1 (hfdeg l)
  · have h2 : g * ∑ l, toPoly (u l) * f₀ l = 0 := by
      rw [← hrel, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by
        rw [hfg l]
        ring
    exact (mul_eq_zero.mp h2).resolve_left hg

/-- A tuple that is not jointly uniform has at least `q - 1` primitive relations. -/
theorem card_prim_relations_ge {K : ℕ} (u : Fin d → Fin m → F)
    (hu : ¬ Function.Surjective (out (K + 1) u)) :
    Nat.card F - 1 ≤
      ((primSet F d K).filter fun f => ∑ l, toPoly (u l) * toPoly (f l) = 0).card := by
  obtain ⟨f₀, ⟨w, hw⟩, hdeg, hrel⟩ := exists_unimodular_relation u hu
  obtain ⟨l₀, hl₀ne, -⟩ := exists_height_eq f₀ ⟨w, hw⟩
  have hφ : ∀ (c : F), c ≠ 0 → ∀ l, toPoly (coeffVec (K + 1) (C c * f₀ l)) = C c * f₀ l := by
    intro c hc l
    apply toPoly_coeffVec
    rw [degree_C_mul hc]
    exact hdeg l
  have hcard : ((Finset.univ : Finset F).erase 0).card = Nat.card F - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Nat.card_eq_fintype_card]
  rw [← hcard]
  apply Finset.card_le_card_of_injOn (fun (c : F) (l : Fin d) => coeffVec (K + 1) (C c * f₀ l))
  · intro c hc
    have hc0 : c ≠ 0 := Finset.ne_of_mem_erase hc
    rw [Finset.mem_filter, primSet, Finset.mem_filter]
    refine ⟨⟨Finset.mem_univ _, fun l => w l * C c⁻¹, ?_⟩, ?_⟩
    · have h1 : ∑ l, w l * C c⁻¹ * toPoly (coeffVec (K + 1) (C c * f₀ l)) = ∑ l, w l * f₀ l :=
        Finset.sum_congr rfl fun l _ => by
          rw [hφ c hc0 l]
          have : C c⁻¹ * C c = (1 : F[X]) := by rw [← C_mul, inv_mul_cancel₀ hc0, C_1]
          calc w l * C c⁻¹ * (C c * f₀ l) = w l * f₀ l * (C c⁻¹ * C c) := by ring
            _ = w l * f₀ l := by rw [this, mul_one]
      rw [h1, hw]
    · have h1 : ∑ l, toPoly (u l) * toPoly (coeffVec (K + 1) (C c * f₀ l)) =
          C c * ∑ l, toPoly (u l) * f₀ l := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by
          rw [hφ c hc0 l]
          ring
      rw [h1, hrel, mul_zero]
  · intro c hc c' hc' hcc
    have hc0 : c ≠ 0 := Finset.ne_of_mem_erase hc
    have hc0' : c' ≠ 0 := Finset.ne_of_mem_erase hc'
    have h1 : C c * f₀ l₀ = C c' * f₀ l₀ := by
      rw [← hφ c hc0 l₀, ← hφ c' hc0' l₀]
      exact congrArg toPoly (congrFun hcc l₀)
    exact C_injective (mul_right_cancel₀ hl₀ne h1)

/-- **Union bound.** `(q - 1)` times the number of tuples that are not jointly uniform is at most
the number of pairs (tuple, primitive relation of it). -/
theorem bad_union_bound (d K m : ℕ) :
    (Nat.card F - 1) * (badSet F d (K + 1) m).card ≤
      ∑ f ∈ primSet F d K,
        (Finset.univ.filter fun u : Fin d → Fin m → F =>
          ∑ l, toPoly (u l) * toPoly (f l) = 0).card := by
  have h := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := badSet F d (K + 1) m) (t := primSet F d K)
    (fun (u : Fin d → Fin m → F) (f : Fin d → Fin (K + 1) → F) =>
      ∑ l, toPoly (u l) * toPoly (f l) = 0)
  have h1 : (Nat.card F - 1) * (badSet F d (K + 1) m).card ≤
      ∑ u ∈ badSet F d (K + 1) m, ((primSet F d K).bipartiteAbove
        (fun (u : Fin d → Fin m → F) (f : Fin d → Fin (K + 1) → F) =>
          ∑ l, toPoly (u l) * toPoly (f l) = 0) u).card := by
    rw [Nat.mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro u hu
    rw [badSet, Finset.mem_filter] at hu
    exact card_prim_relations_ge u hu.2
  rw [h] at h1
  refine h1.trans (Finset.sum_le_sum fun f _ => ?_)
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))

/-- Lemma 5 for a primitive tuple of coefficient vectors, in multiplicative form. -/
theorem card_relations_mul {K : ℕ} (f : Fin d → Fin (K + 1) → F)
    (hf : Unimodular fun l => toPoly (f l)) (hKm : K ≤ m) :
    (Finset.univ.filter fun u : Fin d → Fin m → F =>
        ∑ l, toPoly (u l) * toPoly (f l) = 0).card * Nat.card F ^ (m + vheight f) =
      Nat.card F ^ (d * m) := by
  obtain ⟨l₀, hl₀ne, hl₀⟩ := exists_height_eq (fun l => toPoly (f l)) hf
  obtain ⟨w, hw⟩ := hf
  have h := card_solutions_mul (m := m) (fun l => toPoly (f l)) w hw
    (natDegree_le_height fun l => toPoly (f l)) l₀ hl₀ne hl₀ ((vheight_le f).trans hKm)
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
  exact h

/-- **Theorem 7, in whole numbers.** With `k = K + 1` and `K ≤ m`, and `B` the number of
`d`-tuples of inputs of length `m` that are not jointly uniform at output length `k`:
`(q - 1) · B · q^(m + K) ≤ q^(dm) · q^(dK) · (q^d - 1)`. -/
theorem bad_count_bound (d K m : ℕ) (hKm : K ≤ m) :
    (Nat.card F - 1) * (badSet F d (K + 1) m).card * Nat.card F ^ (m + K) ≤
      Nat.card F ^ (d * m) * (Nat.card F ^ (d * K) * (Nat.card F ^ d - 1)) := by
  have hterm : ∀ f ∈ primSet F d K,
      (Finset.univ.filter fun u : Fin d → Fin m → F =>
          ∑ l, toPoly (u l) * toPoly (f l) = 0).card * Nat.card F ^ (m + K) =
        Nat.card F ^ (d * m) * Nat.card F ^ (K - vheight f) := by
    intro f hf
    rw [primSet, Finset.mem_filter] at hf
    have h1 := card_relations_mul (m := m) f hf.2 hKm
    have h2 : m + K = m + vheight f + (K - vheight f) := by
      rw [Nat.add_assoc, Nat.add_sub_cancel' (vheight_le f)]
    rw [h2, pow_add, ← Nat.mul_assoc, h1]
  calc (Nat.card F - 1) * (badSet F d (K + 1) m).card * Nat.card F ^ (m + K)
      ≤ (∑ f ∈ primSet F d K,
          (Finset.univ.filter fun u : Fin d → Fin m → F =>
            ∑ l, toPoly (u l) * toPoly (f l) = 0).card) * Nat.card F ^ (m + K) :=
        Nat.mul_le_mul_right _ (bad_union_bound d K m)
    _ = ∑ f ∈ primSet F d K, Nat.card F ^ (d * m) * Nat.card F ^ (K - vheight f) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl hterm
    _ = Nat.card F ^ (d * m) * ∑ f ∈ primSet F d K, Nat.card F ^ (K - vheight f) := by
        rw [Finset.mul_sum]
    _ ≤ Nat.card F ^ (d * m) * (topSet F d K).card :=
        Nat.mul_le_mul_left _ (sum_pow_le_card_top d K)
    _ ≤ Nat.card F ^ (d * m) * (Nat.card F ^ (d * K) * (Nat.card F ^ d - 1)) :=
        Nat.mul_le_mul_left _ (card_top_le d K)

/-- **Theorem 7.** Let `d ≥ 1`, `k = K + 1` and `K ≤ m`. Among the `q^(dm)` tuples of `d`
inputs of length `m`, the share that is not jointly uniform at output length `k` is at most
`(q^d - 1)/(q - 1) · q^((d-1)(k-1)) / q^m`. -/
theorem random_inputs_bound (d K m : ℕ) (hd : 1 ≤ d) (hKm : K ≤ m) :
    (Nat.card {u : Fin d → Fin m → F // ¬ Function.Surjective (out (K + 1) u)} : ℚ) /
        (Nat.card F : ℚ) ^ (d * m) ≤
      ((Nat.card F : ℚ) ^ d - 1) / ((Nat.card F : ℚ) - 1) * (Nat.card F : ℚ) ^ ((d - 1) * K) /
        (Nat.card F : ℚ) ^ m := by
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  have hq1 : 1 < Nat.card F := one_lt_natCard
  have hB : Nat.card {u : Fin (d' + 1) → Fin m → F // ¬ Function.Surjective (out (K + 1) u)} =
      (badSet F (d' + 1) (K + 1) m).card := by
    rw [badSet, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hB, Nat.add_sub_cancel]
  have hpow1 : 1 ≤ Nat.card F ^ (d' + 1) := Nat.one_le_pow _ _ Nat.card_pos
  have hQ : (1 : ℚ) < (Nat.card F : ℚ) := by exact_mod_cast hq1
  have hcast := (Nat.cast_le (α := ℚ)).mpr (bad_count_bound (F := F) (d' + 1) K m hKm)
  push_cast [Nat.cast_sub (le_of_lt hq1), Nat.cast_sub hpow1] at hcast
  generalize ((badSet F (d' + 1) (K + 1) m).card : ℚ) = B at hcast ⊢
  generalize (Nat.card F : ℚ) = Q at hcast hQ ⊢
  have hQ0 : 0 < Q := by linarith
  have hQ1 : 0 < Q - 1 := by linarith
  have e1 : Q ^ (m + K) = Q ^ m * Q ^ K := pow_add Q m K
  have e2 : Q ^ ((d' + 1) * K) = Q ^ (d' * K) * Q ^ K := by
    rw [← pow_add, Nat.succ_mul]
  rw [e1, e2] at hcast
  have hK : 0 < Q ^ K := pow_pos hQ0 K
  have key : B * ((Q - 1) * Q ^ m) ≤ (Q ^ (d' + 1) - 1) * Q ^ (d' * K) * Q ^ ((d' + 1) * m) := by
    apply le_of_mul_le_mul_right _ hK
    calc B * ((Q - 1) * Q ^ m) * Q ^ K = (Q - 1) * B * (Q ^ m * Q ^ K) := by ring
      _ ≤ Q ^ ((d' + 1) * m) * (Q ^ (d' * K) * Q ^ K * (Q ^ (d' + 1) - 1)) := hcast
      _ = (Q ^ (d' + 1) - 1) * Q ^ (d' * K) * Q ^ ((d' + 1) * m) * Q ^ K := by ring
  rw [div_le_div_iff₀ (pow_pos hQ0 _) (pow_pos hQ0 _), div_mul_eq_mul_div, div_mul_eq_mul_div,
    le_div_iff₀ hQ1]
  calc B * Q ^ m * (Q - 1) = B * ((Q - 1) * Q ^ m) := by ring
    _ ≤ (Q ^ (d' + 1) - 1) * Q ^ (d' * K) * Q ^ ((d' + 1) * m) := key

end Count

end Toeplitz
