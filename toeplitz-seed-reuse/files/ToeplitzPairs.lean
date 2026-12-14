/-
Reusing one Toeplitz seed: two inputs.

Theorem 3 in full (the relation space of a pair and its dimension), the exact rank and distance in
Theorem 1 (iv), and Proposition 6 (the exact number of jointly uniform pairs).

Produced using Claude Mythos 5.2 (Anthropic) to execute and run the generator architecture built by
Kareem Ibrahem, within his AARD protocol (Arithmetic Abstraction and Relational Discovery).
-/
import ToeplitzExtra
import Mathlib.Combinatorics.Enumerative.DoubleCounting

open Polynomial

namespace Toeplitz

variable {F : Type*} [Field F] {m k d : ℕ}

/-! ### Coefficient vectors -/

/-- The first `k` coefficients of a polynomial. -/
def coeffVec (k : ℕ) (p : F[X]) : Fin k → F := fun i => p.coeff i

theorem toPoly_coeffVec {p : F[X]} (hp : p.degree < k) : toPoly (coeffVec k p) = p :=
  toPoly_coeff_of_degree_lt hp

theorem toPoly_neg {N : ℕ} (v : Fin N → F) : toPoly (-v) = -toPoly v := by
  simp [toPoly]

theorem pair_eta {α : Type*} (u : Fin 2 → α) : ![u 0, u 1] = u := by
  funext l
  fin_cases l <;> rfl

/-- If `deg h < k - e` and `deg x ≤ e`, then `deg (h x) < k`. -/
theorem degree_mul_lt {h x : F[X]} {e : ℕ} (hh : h.degree < ((k - e : ℕ) : WithBot ℕ))
    (hx : x.natDegree ≤ e) : (h * x).degree < k := by
  by_cases h0 : h = 0
  · rw [h0, zero_mul, degree_zero]
    exact WithBot.bot_lt_coe k
  · have hn : h.natDegree < k - e := (natDegree_lt_iff_degree_lt h0).mpr hh
    apply degree_lt_of_natDegree_lt
    have := natDegree_mul_le (p := h) (q := x)
    omega

/-! ### Theorem 3: the relations of a pair are the multiples of `(b, -a)` -/

/-- The map `h ↦ (h · b, -h · a)` from coefficient vectors of `h` to coefficient vectors of the
pair, truncated to length `k`. -/
noncomputable def relParam (k N : ℕ) (a b : F[X]) : (Fin N → F) →ₗ[F] (Fin 2 × Fin k → F) where
  toFun c := fun p => if p.1 = 0 then (toPoly c * b).coeff p.2 else -(toPoly c * a).coeff p.2
  map_add' c c' := by
    funext p
    simp only [toPoly_add, add_mul, coeff_add, Pi.add_apply]
    split_ifs <;> ring
  map_smul' r c := by
    funext p
    simp only [toPoly_smul, mul_assoc, coeff_C_mul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

theorem relParam_zero_apply (N : ℕ) (a b : F[X]) (c : Fin N → F) (i : Fin k) :
    relParam k N a b c (0, i) = (toPoly c * b).coeff i := by
  simp [relParam]

theorem relParam_one_apply (N : ℕ) (a b : F[X]) (c : Fin N → F) (i : Fin k) :
    relParam k N a b c (1, i) = -(toPoly c * a).coeff i := by
  simp [relParam]

theorem not_both_zero_of_isCoprime {a b : F[X]} (hab : IsCoprime a b) : a ≠ 0 ∨ b ≠ 0 := by
  by_contra hcon
  rw [not_or, not_not, not_not] at hcon
  rw [hcon.1, hcon.2] at hab
  exact not_isUnit_zero (isCoprime_zero_left.mp hab)

theorem relParam_injective (a b : F[X]) (hab : IsCoprime a b) :
    Function.Injective (relParam k (k - max a.natDegree b.natDegree) a b) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro c hc
  apply toPoly_injective
  rw [toPoly_zero]
  by_contra h0
  have hdeg := degree_toPoly_lt c
  have hn : (toPoly c).natDegree < k - max a.natDegree b.natDegree :=
    (natDegree_lt_iff_degree_lt h0).mpr hdeg
  -- a nonzero one of `a`, `b` gives a product of degree below `k` with zero coefficients
  have key : ∀ x : F[X], x ≠ 0 → x.natDegree ≤ max a.natDegree b.natDegree →
      (∀ i : Fin k, (toPoly c * x).coeff i = 0) → False := by
    intro x hx hxe hcoef
    have hne : toPoly c * x ≠ 0 := mul_ne_zero h0 hx
    have hnd : (toPoly c * x).natDegree < k := by
      rw [natDegree_mul h0 hx]
      omega
    have := hcoef ⟨_, hnd⟩
    rw [coeff_natDegree] at this
    exact hne (leadingCoeff_eq_zero.mp this)
  rcases not_both_zero_of_isCoprime hab with ha | hb
  · apply key a ha (le_max_left _ _)
    intro i
    have := congrFun hc (1, i)
    rw [relParam_one_apply] at this
    simpa using this
  · apply key b hb (le_max_right _ _)
    intro i
    have := congrFun hc (0, i)
    rw [relParam_zero_apply] at this
    simpa using this

/-- **Theorem 3, the relation space.** For inputs `g · a` and `g · b` with `a`, `b` coprime and
`e = max (deg a) (deg b)`, the relations of degree below `k` are exactly `h · (b, -a)` with
`deg h < k - e`. -/
theorem relSpace_pair (u : Fin 2 → Fin m → F) (g a b : F[X]) (hg : g ≠ 0) (hab : IsCoprime a b)
    (h₀ : toPoly (u 0) = g * a) (h₁ : toPoly (u 1) = g * b) :
    relSpace k u = LinearMap.range (relParam k (k - max a.natDegree b.natDegree) a b) := by
  apply le_antisymm
  · intro a' ha'
    rw [mem_relSpace, Fin.sum_univ_two, h₀, h₁] at ha'
    set f₀ := toPoly (fun i : Fin k => a' (0, i)) with hf₀
    set f₁ := toPoly (fun i : Fin k => a' (1, i)) with hf₁
    have hz : f₀ * a + f₁ * b = 0 := by
      have : g * (f₀ * a + f₁ * b) = 0 := by
        rw [← ha']
        ring
      exact (mul_eq_zero.mp this).resolve_left hg
    obtain ⟨p, s, hps⟩ := hab
    set h := s * f₀ - p * f₁ with hh
    have hb : h * b = f₀ := by
      rw [hh]
      linear_combination f₀ * hps - p * hz
    have ha : h * a = -f₁ := by
      rw [hh]
      linear_combination s * hz - f₁ * hps
    have hd₀ : f₀.degree < k := degree_toPoly_lt _
    have hd₁ : f₁.degree < k := degree_toPoly_lt _
    have hab' : IsCoprime a b := ⟨p, s, hps⟩
    have hdeg : h.degree < ((k - max a.natDegree b.natDegree : ℕ) : WithBot ℕ) := by
      by_cases h0 : h = 0
      · rw [h0, degree_zero]
        exact WithBot.bot_lt_coe _
      · apply degree_lt_of_natDegree_lt
        have hA : h.natDegree + a.natDegree < k := by
          by_cases ha0 : a = 0
          · have hb0 : b ≠ 0 := (not_both_zero_of_isCoprime hab').resolve_left (not_not.mpr ha0)
            have hf : f₀ ≠ 0 := hb ▸ mul_ne_zero h0 hb0
            have h1 : f₀.natDegree < k := (natDegree_lt_iff_degree_lt hf).mpr hd₀
            rw [← hb, natDegree_mul h0 hb0] at h1
            rw [ha0, natDegree_zero]
            omega
          · have hf : f₁ ≠ 0 := by
              intro hf
              rw [hf, neg_zero] at ha
              exact (mul_ne_zero h0 ha0) ha
            have h1 : f₁.natDegree < k := (natDegree_lt_iff_degree_lt hf).mpr hd₁
            have h2 : (h * a).natDegree = f₁.natDegree := by rw [ha, natDegree_neg]
            rw [natDegree_mul h0 ha0] at h2
            omega
        have hB : h.natDegree + b.natDegree < k := by
          by_cases hb0 : b = 0
          · have ha0 : a ≠ 0 := (not_both_zero_of_isCoprime hab').resolve_right (not_not.mpr hb0)
            have hf : f₁ ≠ 0 := by
              intro hf
              rw [hf, neg_zero] at ha
              exact (mul_ne_zero h0 ha0) ha
            have h1 : f₁.natDegree < k := (natDegree_lt_iff_degree_lt hf).mpr hd₁
            have h2 : (h * a).natDegree = f₁.natDegree := by rw [ha, natDegree_neg]
            rw [natDegree_mul h0 ha0] at h2
            rw [hb0, natDegree_zero]
            omega
          · have hf : f₀ ≠ 0 := hb ▸ mul_ne_zero h0 hb0
            have h1 : f₀.natDegree < k := (natDegree_lt_iff_degree_lt hf).mpr hd₀
            rw [← hb, natDegree_mul h0 hb0] at h1
            exact h1
        rcases max_choice a.natDegree b.natDegree with hmax | hmax <;> rw [hmax] <;> omega
    refine ⟨coeffVec _ h, ?_⟩
    funext q
    obtain ⟨l, i⟩ := q
    fin_cases l
    · show relParam k _ a b (coeffVec _ h) (0, i) = a' (0, i)
      rw [relParam_zero_apply, toPoly_coeffVec hdeg, hb, hf₀, coeff_toPoly, dif_pos i.isLt]
    · show relParam k _ a b (coeffVec _ h) (1, i) = a' (1, i)
      rw [relParam_one_apply, toPoly_coeffVec hdeg, ha, coeff_neg, neg_neg, hf₁, coeff_toPoly,
        dif_pos i.isLt]
  · rintro a' ⟨c, rfl⟩
    rw [mem_relSpace, Fin.sum_univ_two, h₀, h₁]
    have hdeg := degree_toPoly_lt c
    have e₀ : toPoly (fun i : Fin k => relParam k _ a b c (0, i)) = toPoly c * b := by
      have : (fun i : Fin k => relParam k _ a b c (0, i)) = coeffVec k (toPoly c * b) := by
        funext i
        rw [relParam_zero_apply]
        rfl
      rw [this, toPoly_coeffVec (degree_mul_lt hdeg (le_max_right _ _))]
    have e₁ : toPoly (fun i : Fin k => relParam k _ a b c (1, i)) = -(toPoly c * a) := by
      have : (fun i : Fin k => relParam k _ a b c (1, i)) = -coeffVec k (toPoly c * a) := by
        funext i
        rw [relParam_one_apply]
        rfl
      rw [this, toPoly_neg, toPoly_coeffVec (degree_mul_lt hdeg (le_max_left _ _))]
    rw [e₀, e₁]
    ring

/-- **Theorem 3, the defect.** `r_k = max(0, k - e)`. -/
theorem finrank_relSpace_pair (u : Fin 2 → Fin m → F) (g a b : F[X]) (hg : g ≠ 0)
    (hab : IsCoprime a b) (h₀ : toPoly (u 0) = g * a) (h₁ : toPoly (u 1) = g * b) :
    Module.finrank F (relSpace k u) = k - max a.natDegree b.natDegree := by
  rw [relSpace_pair u g a b hg hab h₀ h₁, LinearMap.finrank_range_of_inj (relParam_injective a b hab),
    Module.finrank_fin_fun]

/-- **Theorem 3, the rank.** `D_k = 2k - max(0, k - e) = min(2k, k + e)`. -/
theorem shiftRank_pair (u : Fin 2 → Fin m → F) (g a b : F[X]) (hg : g ≠ 0)
    (hab : IsCoprime a b) (h₀ : toPoly (u 0) = g * a) (h₁ : toPoly (u 1) = g * b) :
    shiftRank k u + (k - max a.natDegree b.natDegree) = 2 * k := by
  have h := finrank_relSpace_add_shiftRank (k := k) u
  rw [finrank_relSpace_pair u g a b hg hab h₀ h₁] at h
  omega

/-! ### Theorem 1 (iv): the exact rank and distance for an input and its shift -/

/-- **Theorem 1 (iv), the rank.** For a nonzero input and its shift, `D = k + 1`. -/
theorem shiftRank_shifted_pair (u₁ u₂ : Fin m → F) (hu : u₁ ≠ 0)
    (hshift : toPoly u₂ = X * toPoly u₁) (hk : 1 ≤ k) : shiftRank k ![u₁, u₂] = k + 1 := by
  have hg : toPoly u₁ ≠ 0 := fun h0 => hu (toPoly_injective (h0.trans toPoly_zero.symm))
  have h := shiftRank_pair (k := k) ![u₁, u₂] (toPoly u₁) 1 X hg isCoprime_one_left
    (by simp) (by simp [hshift, mul_comm])
  rw [natDegree_one, natDegree_X] at h
  have : max 0 1 = 1 := rfl
  rw [this] at h
  omega

/-- **Theorem 1 (iv), the distance.** With a uniform seed, the outputs on a nonzero input and its
shift are at statistical distance `1 - q^(k+1) / q^(2k) = 1 - q^(1-k)` from uniform. -/
theorem tv_shifted_pair [Fintype F] (u₁ u₂ : Fin m → F) (hu : u₁ ≠ 0)
    (hshift : toPoly u₂ = X * toPoly u₁) (hk : 1 ≤ k) :
    (1 / 2 : ℚ) * ∑ y : Fin 2 × Fin k → F,
        |(Nat.card {t : Fin (m + k - 1) → F // out k ![u₁, u₂] t = y} : ℚ) /
            (Nat.card F : ℚ) ^ (m + k - 1) - 1 / (Nat.card F : ℚ) ^ (k * 2)| =
      1 - (Nat.card F : ℚ) ^ (k + 1) / (Nat.card F : ℚ) ^ (k * 2) := by
  rw [tv_out, shiftRank_shifted_pair u₁ u₂ hu hshift hk]

/-! ### Proposition 6: the exact number of jointly uniform pairs

The proof here is not the generating-function argument of the paper. It uses a duality: if `f`
is a nonzero relation of a nonzero pair `u`, then `u` is a relation of `f`, and `f` and `u` are
jointly uniform at exactly the same output lengths. Double counting the pairs `(u, f)` then
gives a recursion in the output length. -/

/-- The pair `u` is jointly uniform at output length `k`. -/
def Good (k : ℕ) {N : ℕ} (u : Fin 2 → Fin N → F) : Prop :=
  Function.Surjective (out k u)

/-- `f₀ u₀ + f₁ u₁ = 0`: `f` is a relation of `u`, and equally `u` is a relation of `f`. -/
def Rel {K N : ℕ} (f : Fin 2 → Fin K → F) (u : Fin 2 → Fin N → F) : Prop :=
  toPoly (f 0) * toPoly (u 0) + toPoly (f 1) * toPoly (u 1) = 0

theorem rel_symm {K N : ℕ} {f : Fin 2 → Fin K → F} {u : Fin 2 → Fin N → F} (h : Rel f u) :
    Rel u f := by
  unfold Rel at h ⊢
  rw [← h]
  ring

/-- Every nonzero pair is `g · (a, b)` with `g ≠ 0` and `a`, `b` coprime. -/
theorem exists_decomp {N : ℕ} (u : Fin 2 → Fin N → F) (hu : u ≠ 0) :
    ∃ g a b : F[X], g ≠ 0 ∧ IsCoprime a b ∧ toPoly (u 0) = g * a ∧ toPoly (u 1) = g * b := by
  classical
  have hPQ : ¬ (toPoly (u 0) = 0 ∧ toPoly (u 1) = 0) := by
    rintro ⟨hP, hQ⟩
    have h0 : u 0 = 0 := toPoly_injective (hP.trans toPoly_zero.symm)
    have h1 : u 1 = 0 := toPoly_injective (hQ.trans toPoly_zero.symm)
    apply hu
    funext l
    fin_cases l
    · exact h0
    · exact h1
  have hg : EuclideanDomain.gcd (toPoly (u 0)) (toPoly (u 1)) ≠ 0 :=
    fun h => hPQ (EuclideanDomain.gcd_eq_zero_iff.mp h)
  have hP := EuclideanDomain.mul_div_cancel' hg (EuclideanDomain.gcd_dvd_left (toPoly (u 0)) (toPoly (u 1)))
  have hQ := EuclideanDomain.mul_div_cancel' hg (EuclideanDomain.gcd_dvd_right (toPoly (u 0)) (toPoly (u 1)))
  refine ⟨_, _, _, hg, ?_, hP.symm, hQ.symm⟩
  refine ⟨EuclideanDomain.gcdA (toPoly (u 0)) (toPoly (u 1)),
    EuclideanDomain.gcdB (toPoly (u 0)) (toPoly (u 1)), ?_⟩
  apply mul_left_cancel₀ hg
  have hb := EuclideanDomain.gcd_eq_gcd_ab (toPoly (u 0)) (toPoly (u 1))
  linear_combination EuclideanDomain.gcdA (toPoly (u 0)) (toPoly (u 1)) * hP +
    EuclideanDomain.gcdB (toPoly (u 0)) (toPoly (u 1)) * hQ - hb

theorem good_iff_decomp {N : ℕ} (u : Fin 2 → Fin N → F) (g a b : F[X]) (hg : g ≠ 0)
    (hab : IsCoprime a b) (h₀ : toPoly (u 0) = g * a) (h₁ : toPoly (u 1) = g * b) (j : ℕ) :
    Good j u ↔ j ≤ max a.natDegree b.natDegree := by
  have h := pair_surjective_iff (k := j) (u 0) (u 1) g a b hg hab h₀ h₁
  rw [pair_eta] at h
  exact h

/-- **Duality.** A nonzero pair and any nonzero relation of it are jointly uniform at exactly
the same output lengths. -/
theorem good_iff_of_rel {K N : ℕ} (f : Fin 2 → Fin K → F) (u : Fin 2 → Fin N → F) (hf : f ≠ 0)
    (hu : u ≠ 0) (h : Rel f u) (j : ℕ) : Good j f ↔ Good j u := by
  obtain ⟨g, a, b, hg, hab, h₀, h₁⟩ := exists_decomp u hu
  unfold Rel at h
  rw [h₀, h₁] at h
  have hz : toPoly (f 0) * a + toPoly (f 1) * b = 0 := by
    have : g * (toPoly (f 0) * a + toPoly (f 1) * b) = 0 := by
      rw [← h]
      ring
    exact (mul_eq_zero.mp this).resolve_left hg
  obtain ⟨p, s, hps⟩ := hab
  have hab' : IsCoprime a b := ⟨p, s, hps⟩
  have hb : (s * toPoly (f 0) - p * toPoly (f 1)) * b = toPoly (f 0) := by
    linear_combination toPoly (f 0) * hps - p * hz
  have ha : (s * toPoly (f 0) - p * toPoly (f 1)) * -a = toPoly (f 1) := by
    linear_combination toPoly (f 1) * hps - s * hz
  have hh : s * toPoly (f 0) - p * toPoly (f 1) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hb ha
    have e0 : f 0 = 0 := toPoly_injective (hb.symm.trans toPoly_zero.symm)
    have e1 : f 1 = 0 := toPoly_injective (ha.symm.trans toPoly_zero.symm)
    apply hf
    funext l
    fin_cases l
    · exact e0
    · exact e1
  rw [good_iff_decomp f _ b (-a) hh hab'.symm.neg_right hb.symm ha.symm j,
    good_iff_decomp u g a b hg hab' h₀ h₁ j, natDegree_neg, max_comm]

theorem good_mono {N : ℕ} {u : Fin 2 → Fin N → F} {j : ℕ} (h : Good (j + 1) u) : Good j u := by
  unfold Good at h ⊢
  rw [jointly_uniform_iff] at h ⊢
  intro f hf hrel
  refine h f (fun l => lt_trans (hf l) ?_) hrel
  exact_mod_cast Nat.lt_succ_self j

theorem good_zero {N : ℕ} (u : Fin 2 → Fin N → F) : Good 0 u := by
  intro y
  refine ⟨0, ?_⟩
  funext p
  exact p.2.elim0

theorem not_good_zero_pair {N j : ℕ} (hj : 1 ≤ j) : ¬ Good j (0 : Fin 2 → Fin N → F) := by
  unfold Good
  rw [jointly_uniform_iff]
  intro h
  have hj' : ((0 : ℕ) : WithBot ℕ) < (j : WithBot ℕ) := by exact_mod_cast hj
  have hf := h ![1, 0] (by
    intro l
    fin_cases l
    · simpa using hj'
    · simp
      exact WithBot.bot_lt_coe j) (by simp [toPoly_zero])
  have h0 := congrFun hf 0
  simp at h0

section Count

open Classical

variable [Fintype F]

/-- The relations of length `K` of a pair `g · (a, b)` number `q ^ (K - e)`. -/
theorem natCard_rel {N : ℕ} (u : Fin 2 → Fin N → F) (g a b : F[X]) (hg : g ≠ 0)
    (hab : IsCoprime a b) (h₀ : toPoly (u 0) = g * a) (h₁ : toPoly (u 1) = g * b) (K : ℕ) :
    Nat.card {f : Fin 2 → Fin K → F // Rel f u} =
      Nat.card F ^ (K - max a.natDegree b.natDegree) := by
  rw [← finrank_relSpace_pair (k := K) u g a b hg hab h₀ h₁, ← natCard_submodule]
  refine Nat.card_congr
    { toFun := fun f => ⟨fun p => f.1 p.1 p.2, by
        rw [mem_relSpace, Fin.sum_univ_two]
        exact f.2⟩
      invFun := fun a' => ⟨fun l i => a'.1 (l, i), by
        have := (mem_relSpace u a'.1).mp a'.2
        rw [Fin.sum_univ_two] at this
        exact this⟩
      left_inv := fun f => rfl
      right_inv := fun a' => rfl }

/-- The nonzero relations of length `K` of a pair that is jointly uniform at `k` and not at
`k + 1` number `q ^ (K - k) - 1`. -/
theorem card_rel_ne_zero {N : ℕ} (u : Fin 2 → Fin N → F) (hu : u ≠ 0) {k : ℕ}
    (hgood : Good k u) (hbad : ¬ Good (k + 1) u) (K : ℕ) :
    (Finset.univ.filter fun f : Fin 2 → Fin K → F => f ≠ 0 ∧ Rel f u).card =
      Nat.card F ^ (K - k) - 1 := by
  obtain ⟨g, a, b, hg, hab, h₀, h₁⟩ := exists_decomp u hu
  have he : max a.natDegree b.natDegree = k := by
    have h1 := (good_iff_decomp u g a b hg hab h₀ h₁ k).mp hgood
    have h2 := mt (good_iff_decomp u g a b hg hab h₀ h₁ (k + 1)).mpr hbad
    omega
  have hcount := natCard_rel u g a b hg hab h₀ h₁ K
  rw [he, Nat.card_eq_fintype_card, Fintype.card_subtype] at hcount
  have hsplit : (Finset.univ.filter fun f : Fin 2 → Fin K → F => f ≠ 0 ∧ Rel f u) =
      (Finset.univ.filter fun f : Fin 2 → Fin K → F => Rel f u).erase 0 := by
    ext f
    simp [and_comm]
  have hmem : (0 : Fin 2 → Fin K → F) ∈ Finset.univ.filter fun f : Fin 2 → Fin K → F => Rel f u := by
    simp [Rel, toPoly_zero]
  rw [hsplit, Finset.card_erase_of_mem hmem, hcount]

/-- The nonzero pairs of length `N` that are jointly uniform at `k` and not at `k + 1`. -/
noncomputable def exactSet (F : Type*) [Field F] [Fintype F] (k N : ℕ) :
    Finset (Fin 2 → Fin N → F) :=
  Finset.univ.filter fun u => u ≠ 0 ∧ Good k u ∧ ¬ Good (k + 1) u

/-- **Double counting.** Count the pairs `(u, f)` with `u` of length `m`, `f` of length `k + 1`,
both in the exact class `k`, and `f` a relation of `u`. -/
theorem exactSet_card_mul (k m : ℕ) :
    (exactSet F k m).card * (Nat.card F - 1) =
      (exactSet F k (k + 1)).card * (Nat.card F ^ (m - k) - 1) := by
  refine Finset.card_mul_eq_card_mul
    (fun (u : Fin 2 → Fin m → F) (f : Fin 2 → Fin (k + 1) → F) => Rel f u) ?_ ?_
  · intro u hu
    simp only [exactSet, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    have h := card_rel_ne_zero u hu.1 hu.2.1 hu.2.2 (k + 1)
    rw [Nat.add_sub_cancel_left, pow_one] at h
    rw [← h]
    congr 1
    ext f
    simp only [Finset.bipartiteAbove, exactSet, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨hf, -, -⟩, hr⟩
      exact ⟨hf, hr⟩
    · rintro ⟨hf, hr⟩
      have key := good_iff_of_rel f u hf hu.1 hr
      exact ⟨⟨hf, (key k).mpr hu.2.1, fun hc => hu.2.2 ((key (k + 1)).mp hc)⟩, hr⟩
  · intro f hf
    simp only [exactSet, Finset.mem_filter, Finset.mem_univ, true_and] at hf
    have h := card_rel_ne_zero f hf.1 hf.2.1 hf.2.2 m
    rw [← h]
    congr 1
    ext u
    simp only [Finset.bipartiteBelow, exactSet, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨hu, -, -⟩, hr⟩
      exact ⟨hu, rel_symm hr⟩
    · rintro ⟨hu, hr⟩
      have key := good_iff_of_rel f u hf.1 hu (rel_symm hr)
      exact ⟨⟨hu, (key k).mp hf.2.1, fun hc => hf.2.2 ((key (k + 1)).mpr hc)⟩, rel_symm hr⟩

/-- The number of pairs of length `m` that are jointly uniform at output length `k`. -/
noncomputable def goodCount (F : Type*) [Field F] [Fintype F] (k m : ℕ) : ℕ :=
  (Finset.univ.filter fun u : Fin 2 → Fin m → F => Good k u).card

omit [Field F] in
theorem card_pairs (m : ℕ) : Fintype.card (Fin 2 → Fin m → F) = Nat.card F ^ (2 * m) := by
  rw [← Nat.card_eq_fintype_card, Nat.card_fun, Nat.card_fun, Nat.card_eq_fintype_card (α := Fin 2),
    Nat.card_eq_fintype_card (α := Fin m), Fintype.card_fin, Fintype.card_fin, ← pow_mul,
    Nat.mul_comm]

theorem goodCount_zero (m : ℕ) : goodCount F 0 m = Nat.card F ^ (2 * m) := by
  rw [goodCount, Finset.filter_true_of_mem (fun u _ => good_zero u), Finset.card_univ, card_pairs]

theorem goodCount_diag (k : ℕ) : goodCount F (k + 1) (k + 1) = 0 := by
  rw [goodCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro u _
  exact not_surjective_of_lt u (by omega)

theorem goodCount_split (k m : ℕ) :
    goodCount F k m = goodCount F (k + 1) m +
      (Finset.univ.filter fun u : Fin 2 → Fin m → F => Good k u ∧ ¬ Good (k + 1) u).card := by
  have h := Finset.filter_card_add_filter_neg_card_eq_card
    (s := Finset.univ.filter fun u : Fin 2 → Fin m → F => Good k u)
    (fun u : Fin 2 → Fin m → F => Good (k + 1) u)
  rw [Finset.filter_filter, Finset.filter_filter] at h
  have e : (Finset.univ.filter fun u : Fin 2 → Fin m → F => Good k u ∧ Good (k + 1) u) =
      Finset.univ.filter fun u : Fin 2 → Fin m → F => Good (k + 1) u := by
    apply Finset.filter_congr
    intro u _
    exact ⟨fun h => h.2, fun h => ⟨good_mono h, h⟩⟩
  rw [e] at h
  exact h.symm

theorem band_card_succ (k m : ℕ) :
    (Finset.univ.filter fun u : Fin 2 → Fin m → F => Good (k + 1) u ∧ ¬ Good (k + 1 + 1) u).card =
      (exactSet F (k + 1) m).card := by
  congr 1
  apply Finset.filter_congr
  intro u _
  constructor
  · intro h
    refine ⟨?_, h.1, h.2⟩
    rintro rfl
    exact not_good_zero_pair (by omega) h.1
  · intro h
    exact ⟨h.2.1, h.2.2⟩

theorem band_card_zero (m : ℕ) :
    (Finset.univ.filter fun u : Fin 2 → Fin m → F => Good 0 u ∧ ¬ Good (0 + 1) u).card =
      (exactSet F 0 m).card + 1 := by
  have e : (Finset.univ.filter fun u : Fin 2 → Fin m → F => Good 0 u ∧ ¬ Good (0 + 1) u) =
      insert 0 (exactSet F 0 m) := by
    ext u
    simp only [exactSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro h
      by_cases hu : u = 0
      · exact Or.inl hu
      · exact Or.inr ⟨hu, h.1, h.2⟩
    · rintro (rfl | h)
      · exact ⟨good_zero _, not_good_zero_pair (le_refl 1)⟩
      · exact ⟨h.2.1, h.2.2⟩
  rw [e, Finset.card_insert_of_not_mem]
  simp [exactSet]

theorem one_lt_natCard : 1 < Nat.card F := by
  rw [Nat.card_eq_fintype_card]
  exact Fintype.one_lt_card

/-- **Proposition 6**, with `k = j + 1` and `m = j + 1 + r`, in the integers. -/
theorem goodCount_formula (j r : ℕ) :
    (goodCount F (j + 1) (j + 1 + r) : ℤ) =
      ((Nat.card F : ℤ) ^ (j + 1 + r) - (Nat.card F : ℤ) ^ (j + 1)) *
        ((Nat.card F : ℤ) ^ (j + 1 + r) - (Nat.card F : ℤ) ^ j) := by
  have hq : 1 < Nat.card F := one_lt_natCard
  have hq1 : 1 ≤ Nat.card F := le_of_lt hq
  have hqz : ((Nat.card F : ℤ) - 1) ≠ 0 := by
    have : (1 : ℤ) < Nat.card F := by exact_mod_cast hq
    linarith
  induction j generalizing r with
  | zero =>
    -- the class of dependent nonzero pairs
    have hpow : 1 ≤ Nat.card F ^ (0 + 1 + r - 0) := Nat.one_le_pow _ _ (by omega)
    have hpow1 : 1 ≤ Nat.card F ^ (0 + 1 - 0) := Nat.one_le_pow _ _ (by omega)
    have hE : ((exactSet F 0 (0 + 1 + r)).card : ℤ) * ((Nat.card F : ℤ) - 1) =
        ((exactSet F 0 (0 + 1)).card : ℤ) * ((Nat.card F : ℤ) ^ (0 + 1 + r - 0) - 1) := by
      have := exactSet_card_mul (F := F) 0 (0 + 1 + r)
      have := congrArg (Nat.cast : ℕ → ℤ) this
      push_cast [Nat.cast_sub hq1, Nat.cast_sub hpow] at this
      exact this
    have hD : (goodCount F 0 (0 + 1 + r) : ℤ) =
        goodCount F (0 + 1) (0 + 1 + r) + ((exactSet F 0 (0 + 1 + r)).card + 1) := by
      have := goodCount_split (F := F) 0 (0 + 1 + r)
      rw [band_card_zero] at this
      exact_mod_cast this
    have hD1 : (goodCount F 0 (0 + 1) : ℤ) =
        goodCount F (0 + 1) (0 + 1) + ((exactSet F 0 (0 + 1)).card + 1) := by
      have := goodCount_split (F := F) 0 (0 + 1)
      rw [band_card_zero] at this
      exact_mod_cast this
    rw [goodCount_diag] at hD1
    have hT : (goodCount F 0 (0 + 1 + r) : ℤ) = (Nat.card F : ℤ) ^ (2 * (0 + 1 + r)) := by
      exact_mod_cast goodCount_zero (F := F) (0 + 1 + r)
    have hT1 : (goodCount F 0 (0 + 1) : ℤ) = (Nat.card F : ℤ) ^ (2 * (0 + 1)) := by
      exact_mod_cast goodCount_zero (F := F) (0 + 1)
    set q : ℤ := (Nat.card F : ℤ) with hqdef
    set x : ℤ := q ^ r with hx
    have p1 : q ^ (0 + 1 + r - 0) = q * x := by
      rw [hx, Nat.sub_zero]
      ring
    have p2 : q ^ (2 * (0 + 1 + r)) = (q * x) ^ 2 := by
      rw [hx]
      ring
    have p3 : q ^ (0 + 1 + r) = q * x := by
      rw [hx]
      ring
    rw [p1] at hE
    rw [p2] at hT
    rw [p3]
    have e01 : ((exactSet F 0 (0 + 1)).card : ℤ) = q ^ 2 - 1 := by
      have : q ^ (2 * (0 + 1)) = q ^ 2 := by norm_num
      rw [this] at hT1
      push_cast at hD1
      linarith
    have e0m : ((exactSet F 0 (0 + 1 + r)).card : ℤ) = (q + 1) * (q * x - 1) := by
      apply mul_right_cancel₀ hqz
      rw [hE, e01]
      ring
    push_cast at hD
    have hG : (goodCount F (0 + 1) (0 + 1 + r) : ℤ) = (q * x) ^ 2 - (q + 1) * (q * x - 1) - 1 := by
      linarith
    rw [hG]
    ring
  | succ j ih =>
    have hpow : 1 ≤ Nat.card F ^ (j + 1 + 1 + r - (j + 1)) := Nat.one_le_pow _ _ (by omega)
    have hpow1 : 1 ≤ Nat.card F ^ (j + 1 + 1 - (j + 1)) := Nat.one_le_pow _ _ (by omega)
    have hE : ((exactSet F (j + 1) (j + 1 + 1 + r)).card : ℤ) * ((Nat.card F : ℤ) - 1) =
        ((exactSet F (j + 1) (j + 1 + 1)).card : ℤ) *
          ((Nat.card F : ℤ) ^ (j + 1 + 1 + r - (j + 1)) - 1) := by
      have := exactSet_card_mul (F := F) (j + 1) (j + 1 + 1 + r)
      have := congrArg (Nat.cast : ℕ → ℤ) this
      push_cast [Nat.cast_sub hq1, Nat.cast_sub hpow] at this
      exact this
    have hD : (goodCount F (j + 1) (j + 1 + 1 + r) : ℤ) =
        goodCount F (j + 1 + 1) (j + 1 + 1 + r) + (exactSet F (j + 1) (j + 1 + 1 + r)).card := by
      have := goodCount_split (F := F) (j + 1) (j + 1 + 1 + r)
      rw [band_card_succ] at this
      exact_mod_cast this
    have hD1 : (goodCount F (j + 1) (j + 1 + 1) : ℤ) =
        goodCount F (j + 1 + 1) (j + 1 + 1) + (exactSet F (j + 1) (j + 1 + 1)).card := by
      have := goodCount_split (F := F) (j + 1) (j + 1 + 1)
      rw [band_card_succ] at this
      exact_mod_cast this
    rw [goodCount_diag] at hD1
    have ih1 := ih 1
    have ihr := ih (r + 1)
    have em : j + 1 + (r + 1) = j + 1 + 1 + r := by omega
    rw [em] at ihr
    set q : ℤ := (Nat.card F : ℤ) with hqdef
    set A : ℤ := q ^ j with hA
    set x : ℤ := q ^ r with hx
    have p1 : q ^ (j + 1 + 1 + r - (j + 1)) = q * x := by
      have : j + 1 + 1 + r - (j + 1) = r + 1 := by omega
      rw [this, hx]
      ring
    have p2 : q ^ (j + 1 + 1 + r) = q ^ 2 * A * x := by
      rw [hA, hx]
      ring
    have p3 : q ^ (j + 1) = q * A := by
      rw [hA]
      ring
    have p4 : q ^ (j + 1 + 1) = q ^ 2 * A := by
      rw [hA]
      ring
    rw [p1] at hE
    rw [p2, p3] at ihr
    rw [p4, p3] at ih1
    rw [p2, p4, p3]
    have ekk : ((exactSet F (j + 1) (j + 1 + 1)).card : ℤ) =
        (q ^ 2 * A - q * A) * (q ^ 2 * A - A) := by
      push_cast at hD1
      linarith
    have ekm : ((exactSet F (j + 1) (j + 1 + 1 + r)).card : ℤ) =
        q * A ^ 2 * (q ^ 2 - 1) * (q * x - 1) := by
      apply mul_right_cancel₀ hqz
      rw [hE, ekk]
      ring
    have hG : (goodCount F (j + 1 + 1) (j + 1 + 1 + r) : ℤ) =
        (q ^ 2 * A * x - q * A) * (q ^ 2 * A * x - A) - q * A ^ 2 * (q ^ 2 - 1) * (q * x - 1) := by
      linarith
    rw [hG]
    ring

/-- **Proposition 6.** For `1 ≤ k ≤ m`, the number of pairs of inputs of length `m` whose
outputs of length `k` under one seed are jointly uniform is `(q^m - q^k)(q^m - q^(k-1))`. -/
theorem card_jointly_uniform_pairs (k m : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m) :
    (Nat.card {u : Fin 2 → Fin m → F // Function.Surjective (out k u)} : ℤ) =
      ((Nat.card F : ℤ) ^ m - (Nat.card F : ℤ) ^ k) *
        ((Nat.card F : ℤ) ^ m - (Nat.card F : ℤ) ^ (k - 1)) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨r, rfl⟩ : ∃ r, m = j + 1 + r := ⟨m - (j + 1), by omega⟩
  have h := goodCount_formula (F := F) j r
  rw [goodCount, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card] at h
  rw [Nat.add_sub_cancel]
  exact h

end Count

end Toeplitz
