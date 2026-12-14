/-
Reusing one Toeplitz seed: further parts of the proof.

Lemma 3 (distance from uniform), Theorem 1 (i) as a distance, Theorem 1 (iii) (the hash
`h(x) = S x + c`), the linear independence in Theorem 1 (iv), Proposition 2 (the defect),
the criterion of Theorem 3 (two inputs), Theorem 5 (existence) and the first half of
Theorem 9 (any seed-linear family).

Produced using Claude Mythos 5.2 (Anthropic) to execute and run the generator architecture built by
Kareem Ibrahem, within his AARD protocol (Arithmetic Abstraction and Relational Discovery).
-/
import Toeplitz
import Mathlib.LinearAlgebra.Isomorphisms

open Polynomial

namespace Toeplitz

variable {F : Type*} [Field F] {m k d : ℕ}

/-! ### Lemma 3 and Theorem 9 (first half): distance from uniform for a seed-linear family -/

/-- The number of seeds is the size of the kernel times the number of values taken. -/
theorem natCard_ker_mul_range {V W : Type*} [AddCommGroup V] [Module F V] [AddCommGroup W]
    [Module F W] (f : V →ₗ[F] W) :
    Nat.card (LinearMap.ker f) * Nat.card (LinearMap.range f) = Nat.card V := by
  rw [Submodule.card_eq_card_quotient_mul_card (LinearMap.ker f)]
  congr 1
  exact (Nat.card_congr f.quotKerEquivRange.toEquiv).symm

theorem tv_arith_fiber (K R : ℚ) (hK : K ≠ 0) (hR : R ≠ 0) : K / (K * R) = 1 / R := by
  field_simp

/-- **Lemma 3**, the arithmetic: `R` points of weight `1/R` against `N` points of weight `1/N`. -/
theorem tv_arith (R N : ℚ) (hR : R ≠ 0) (hN : N ≠ 0) :
    (1 / 2 : ℚ) * (R * (1 / R - 1 / N) + (N - R) * (1 / N)) = 1 - R / N := by
  field_simp
  ring

open Classical in
/-- **Lemma 3 with Lemma 2; Theorem 9, first half.** Let `f` be any linear map from a finite
seed space `V` to a finite output space `W`, and let the seed be uniform. The statistical
distance between the distribution of the output and the uniform distribution on `W`,
`½ ∑_y |P(y) - 1/|W||`, is exactly `1 - |range f| / |W|`. -/
theorem tv_linear {V W : Type*} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    [Finite V] [Fintype W] (f : V →ₗ[F] W) :
    (1 / 2 : ℚ) * ∑ y : W, |(Nat.card {t : V // f t = y} : ℚ) / Nat.card V - 1 / Nat.card W| =
      1 - (Nat.card (LinearMap.range f) : ℚ) / Nat.card W := by
  have hV : Nat.card V = Nat.card (LinearMap.ker f) * Nat.card (LinearMap.range f) :=
    (natCard_ker_mul_range f).symm
  have hKpos : 0 < Nat.card (LinearMap.ker f) := Nat.card_pos
  have hRpos : 0 < Nat.card (LinearMap.range f) := Nat.card_pos
  have hRN : Nat.card (LinearMap.range f) ≤ Nat.card W := Finite.card_subtype_le _
  have hNpos : 0 < Nat.card W := lt_of_lt_of_le hRpos hRN
  have hK : (0 : ℚ) < Nat.card (LinearMap.ker f) := by exact_mod_cast hKpos
  have hR : (0 : ℚ) < Nat.card (LinearMap.range f) := by exact_mod_cast hRpos
  have hN : (0 : ℚ) < Nat.card W := by exact_mod_cast hNpos
  have hRN' : (Nat.card (LinearMap.range f) : ℚ) ≤ Nat.card W := by exact_mod_cast hRN
  have hterm : ∀ y : W,
      |(Nat.card {t : V // f t = y} : ℚ) / Nat.card V - 1 / Nat.card W| =
        if y ∈ LinearMap.range f then
          1 / (Nat.card (LinearMap.range f) : ℚ) - 1 / Nat.card W
        else 1 / (Nat.card W : ℚ) := by
    intro y
    split_ifs with hy
    · rw [card_fiber_linear f hy, hV]
      have e : (Nat.card (LinearMap.ker f) : ℚ) /
          ((Nat.card (LinearMap.ker f) * Nat.card (LinearMap.range f) : ℕ) : ℚ) =
            1 / Nat.card (LinearMap.range f) := by
        rw [Nat.cast_mul]
        exact tv_arith_fiber _ _ hK.ne' hR.ne'
      rw [e, abs_of_nonneg]
      rw [sub_nonneg]
      exact one_div_le_one_div_of_le hR hRN'
    · have h0 : Nat.card {t : V // f t = y} = 0 := by
        rw [Nat.card_eq_zero]
        exact Or.inl ⟨fun t => hy ⟨t.1, t.2⟩⟩
      rw [h0, Nat.cast_zero, zero_div, zero_sub, abs_neg, abs_of_pos]
      positivity
  have hc1 : (Finset.univ.filter fun y : W => y ∈ LinearMap.range f).card =
      Nat.card (LinearMap.range f) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hc2 : (Finset.univ.filter fun y : W => ¬ y ∈ LinearMap.range f).card =
      Nat.card W - Nat.card (LinearMap.range f) := by
    have h := Finset.filter_card_add_filter_neg_card_eq_card (s := (Finset.univ : Finset W))
      (fun y : W => y ∈ LinearMap.range f)
    rw [hc1, Finset.card_univ, ← Nat.card_eq_fintype_card] at h
    omega
  simp_rw [hterm]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, hc1, hc2]
  simp only [nsmul_eq_mul]
  rw [Nat.cast_sub hRN]
  exact tv_arith _ _ hR.ne' hN.ne'

section Fin

variable [Fintype F]

omit [Field F] [Fintype F] in
theorem natCard_fun_fin (N : ℕ) : Nat.card (Fin N → F) = Nat.card F ^ N := by
  rw [Nat.card_fun, Nat.card_eq_fintype_card (α := Fin N), Fintype.card_fin]

omit [Field F] [Fintype F] in
theorem natCard_fun_prod (a b : ℕ) : Nat.card (Fin a × Fin b → F) = Nat.card F ^ (b * a) := by
  rw [Nat.card_fun, Nat.card_eq_fintype_card (α := Fin a × Fin b), Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin, Nat.mul_comm]

/-- **Theorem 1 (i), as a distance.** With a uniform seed, the statistical distance of the joint
output `(S u₁, …, S u_d)` from the uniform distribution on `F^(kd)` is `1 - q^D / q^(kd)`. -/
theorem tv_out (u : Fin d → Fin m → F) :
    (1 / 2 : ℚ) * ∑ y : Fin d × Fin k → F,
        |(Nat.card {t : Fin (m + k - 1) → F // out k u t = y} : ℚ) / (Nat.card F : ℚ) ^ (m + k - 1)
          - 1 / (Nat.card F : ℚ) ^ (k * d)| =
      1 - (Nat.card F : ℚ) ^ shiftRank k u / (Nat.card F : ℚ) ^ (k * d) := by
  have h := tv_linear (out k u)
  rw [card_range_out, natCard_fun_fin, natCard_fun_prod] at h
  push_cast at h
  exact h

end Fin

/-! ### Proposition 2: relations among inputs are equations among outputs -/

/-- **Proposition 2 (b).** The coefficient vectors `a` of a relation `∑ f_l u_l = 0` are exactly
the linear equations among the `kd` output symbols that hold for every seed. -/
theorem relation_iff_forall_seed (a : Fin d → Fin k → F) (u : Fin d → Fin m → F) :
    ∑ l, toPoly (a l) * toPoly (u l) = 0 ↔
      ∀ t : Fin (m + k - 1) → F, ∑ p : Fin d × Fin k, a p.1 p.2 * out k u t p = 0 := by
  classical
  constructor
  · intro h t
    rw [pairing, h]
    simp
  · intro h
    ext r
    rw [coeff_zero]
    by_cases hr : r < m + k - 1
    · have h1 := pairing a u (Pi.single (⟨r, hr⟩ : Fin (m + k - 1)) 1)
      rw [h] at h1
      simpa [Pi.single_apply] using h1.symm
    · exact coeff_rel_eq_zero_of_le a u (not_lt.mp hr)

/-- The space `R_k(u)` of relations, as coefficient vectors indexed by (input, degree). -/
def relSpace (k : ℕ) (u : Fin d → Fin m → F) : Submodule F (Fin d × Fin k → F) :=
  LinearMap.ker (shiftMatrix k u).transpose.mulVecLin

theorem mem_relSpace (u : Fin d → Fin m → F) (a : Fin d × Fin k → F) :
    a ∈ relSpace k u ↔ ∑ l, toPoly (fun i => a (l, i)) * toPoly (u l) = 0 := by
  have key : ∀ r : Fin (m + k - 1),
      ((shiftMatrix k u).transpose.mulVec a) r =
        (∑ l, toPoly (fun i => a (l, i)) * toPoly (u l)).coeff r := by
    intro r
    rw [coeff_rel]
    simp only [Matrix.mulVec, Matrix.dotProduct, Matrix.transpose_apply, shiftMatrix,
      Matrix.of_apply, shiftVec, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · ring
    · simp
  rw [relSpace, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  constructor
  · intro h
    ext r
    rw [coeff_zero]
    by_cases hr : r < m + k - 1
    · rw [← key ⟨r, hr⟩, h]
      rfl
    · exact coeff_rel_eq_zero_of_le _ u (not_lt.mp hr)
  · intro h
    funext r
    rw [key r, h]
    simp

/-- **Proposition 2 (a).** The defect `r_k = dim R_k(u)` and the rank `D` add up to `kd`. -/
theorem finrank_relSpace_add_shiftRank (u : Fin d → Fin m → F) :
    Module.finrank F (relSpace k u) + shiftRank k u = k * d := by
  have h := LinearMap.finrank_range_add_finrank_ker (shiftMatrix k u).transpose.mulVecLin
  have hr : Module.finrank F (LinearMap.range (shiftMatrix k u).transpose.mulVecLin) =
      shiftRank k u := by
    rw [← Matrix.rank, Matrix.rank_transpose, Matrix.rank, ← out_eq_mulVecLin, finrank_range_out]
  rw [hr, Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin] at h
  rw [relSpace, Nat.mul_comm k d]
  omega

/-! ### Theorem 1 (iii): the hash `h(x) = S x + c` -/

theorem hankel_sub (t : Fin (m + k - 1) → F) (u v : Fin m → F) :
    hankel t (u - v) = hankel t u - hankel t v := by
  funext i
  simp [hankel, mul_sub, Finset.sum_sub_distrib]

/-- The values `(h(x₀), …, h(x_d))` of the hash `h(x) = S x + c` as a linear function of the
seed `t` and the offset `c`. -/
def hashOut (k : ℕ) (xs : Fin (d + 1) → Fin m → F) :
    ((Fin (m + k - 1) → F) × (Fin k → F)) →ₗ[F] (Fin (d + 1) × Fin k → F) where
  toFun tc := fun p => hankel tc.1 (xs p.1) p.2 + tc.2 p.2
  map_add' a b := by
    funext p
    simp only [hankel, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring
  map_smul' c a := by
    funext p
    simp only [hankel, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      mul_add, Finset.mul_sum, mul_assoc]

/-- The differences `x_l - x₀`. -/
def diffs (xs : Fin (d + 1) → Fin m → F) : Fin d → Fin m → F :=
  fun l => xs l.succ - xs 0

/-- The differences `y_l - y₀` of the hash values. -/
def ydiff (y : Fin (d + 1) × Fin k → F) : Fin d × Fin k → F :=
  fun p => y (p.1.succ, p.2) - y (0, p.2)

theorem hashOut_apply (xs : Fin (d + 1) → Fin m → F) (t : Fin (m + k - 1) → F) (c : Fin k → F)
    (l : Fin (d + 1)) (i : Fin k) : hashOut k xs (t, c) (l, i) = hankel t (xs l) i + c i :=
  rfl

theorem out_apply (u : Fin d → Fin m → F) (t : Fin (m + k - 1) → F) (l : Fin d) (i : Fin k) :
    out k u t (l, i) = hankel t (u l) i :=
  rfl

theorem out_diffs_of_hash (xs : Fin (d + 1) → Fin m → F) {t : Fin (m + k - 1) → F}
    {c : Fin k → F} {y : Fin (d + 1) × Fin k → F} (h : hashOut k xs (t, c) = y) :
    out k (diffs xs) t = ydiff y := by
  funext p
  obtain ⟨l, i⟩ := p
  have h1 := congrFun h (l.succ, i)
  have h0 := congrFun h (0, i)
  rw [hashOut_apply] at h1 h0
  rw [out_apply, diffs, hankel_sub, ydiff, ← h1, ← h0]
  simp

theorem hash_of_out_diffs (xs : Fin (d + 1) → Fin m → F) {t : Fin (m + k - 1) → F}
    {y : Fin (d + 1) × Fin k → F} (h : out k (diffs xs) t = ydiff y) :
    hashOut k xs (t, fun i => y (0, i) - hankel t (xs 0) i) = y := by
  funext p
  obtain ⟨l, i⟩ := p
  rw [hashOut_apply]
  induction l using Fin.cases with
  | zero => ring
  | succ l =>
    have h1 := congrFun h (l, i)
    rw [out_apply, diffs, hankel_sub] at h1
    simp only [ydiff, Pi.sub_apply] at h1
    linear_combination h1

/-- **Theorem 1 (iii), the counting core.** The seeds and offsets that give hash values `y`
correspond one to one to the seeds that give the differences of `y` on the differences of the
inputs: the offset is determined, and is uniform and independent of the differences. -/
theorem card_fiber_hash (xs : Fin (d + 1) → Fin m → F) (y : Fin (d + 1) × Fin k → F) :
    Nat.card {tc : (Fin (m + k - 1) → F) × (Fin k → F) // hashOut k xs tc = y} =
      Nat.card {t : Fin (m + k - 1) → F // out k (diffs xs) t = ydiff y} := by
  refine Nat.card_congr
    { toFun := fun tc => ⟨tc.1.1, out_diffs_of_hash xs (c := tc.1.2) tc.2⟩
      invFun := fun t => ⟨(t.1, fun i => y (0, i) - hankel t.1 (xs 0) i), hash_of_out_diffs xs t.2⟩
      left_inv := ?_
      right_inv := fun t => rfl }
  rintro ⟨⟨t, c⟩, h⟩
  apply Subtype.ext
  refine Prod.ext rfl ?_
  funext i
  have h0 := congrFun h (0, i)
  rw [hashOut_apply] at h0
  simp only
  rw [← h0]
  ring

/-- **Theorem 1 (iii).** The hash values at `x₀, …, x_d` are jointly uniform exactly when the
outputs on the differences `x_l - x₀` are. -/
theorem hash_surjective_iff (xs : Fin (d + 1) → Fin m → F) :
    Function.Surjective (hashOut k xs) ↔ Function.Surjective (out k (diffs xs)) := by
  constructor
  · intro h y'
    obtain ⟨⟨t, c⟩, htc⟩ := h (fun p => Fin.cases 0 (fun l => y' (l, p.2)) p.1)
    refine ⟨t, ?_⟩
    rw [out_diffs_of_hash xs htc]
    funext p
    simp [ydiff]
  · intro h y
    obtain ⟨t, ht⟩ := h (ydiff y)
    exact ⟨_, hash_of_out_diffs xs ht⟩

/-- **Theorem 1 (iii), pairwise independence.** At two distinct inputs the hash values are
jointly uniform. -/
theorem hash_pairwise (x₀ x₁ : Fin m → F) (h : x₀ ≠ x₁) :
    Function.Surjective (hashOut k ![x₀, x₁]) := by
  rw [hash_surjective_iff]
  have e : diffs ![x₀, x₁] = fun _ : Fin 1 => x₁ - x₀ := by
    funext l
    fin_cases l
    simp [diffs]
  rw [e]
  exact one_input_surjective (x₁ - x₀) (sub_ne_zero.mpr (Ne.symm h))

section HashDistance

variable [Fintype F]

/-- The hash values take exactly `q^(k + D)` values, `D` the rank for the differences. -/
theorem card_range_hash (xs : Fin (d + 1) → Fin m → F) :
    Nat.card (LinearMap.range (hashOut k xs)) = Nat.card F ^ (k + shiftRank k (diffs xs)) := by
  have hq : 0 < Nat.card F := Nat.card_pos
  have hD := (shiftRank_le (k := k) (diffs xs)).2
  have hker : Nat.card (LinearMap.ker (hashOut k xs)) =
      Nat.card F ^ (m + k - 1 - shiftRank k (diffs xs)) := by
    have h0 : (0 : Fin (d + 1) × Fin k → F) ∈ LinearMap.range (hashOut k xs) := Submodule.zero_mem _
    have h0' : (ydiff (0 : Fin (d + 1) × Fin k → F)) ∈ LinearMap.range (out k (diffs xs)) := by
      have : ydiff (0 : Fin (d + 1) × Fin k → F) = 0 := by
        funext p
        simp [ydiff]
      rw [this]
      exact Submodule.zero_mem _
    rw [← card_fiber_linear (hashOut k xs) h0, card_fiber_hash, card_fiber (diffs xs) h0']
  have hmul := natCard_ker_mul_range (hashOut k xs)
  rw [hker, Nat.card_prod, natCard_fun_fin, natCard_fun_fin] at hmul
  have hsplit : Nat.card F ^ (m + k - 1) * Nat.card F ^ k =
      Nat.card F ^ (m + k - 1 - shiftRank k (diffs xs)) *
        Nat.card F ^ (k + shiftRank k (diffs xs)) := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  rw [hsplit] at hmul
  exact Nat.eq_of_mul_eq_mul_left (pow_pos hq _) hmul

/-- **Theorem 1 (iii), as a distance.** The statistical distance of the hash values at
`x₀, …, x_d` from uniform is `1 - q^D / q^(kd)`, with `D` the rank for the differences. -/
theorem tv_hash (xs : Fin (d + 1) → Fin m → F) :
    (1 / 2 : ℚ) * ∑ y : Fin (d + 1) × Fin k → F,
        |(Nat.card {tc : (Fin (m + k - 1) → F) × (Fin k → F) // hashOut k xs tc = y} : ℚ) /
            ((Nat.card F : ℚ) ^ (m + k - 1) * (Nat.card F : ℚ) ^ k)
          - 1 / (Nat.card F : ℚ) ^ (k * (d + 1))| =
      1 - (Nat.card F : ℚ) ^ shiftRank k (diffs xs) / (Nat.card F : ℚ) ^ (k * d) := by
  have hq : (0 : ℚ) < Nat.card F := by exact_mod_cast (Nat.card_pos : 0 < Nat.card F)
  have h := tv_linear (hashOut k xs)
  rw [card_range_hash, Nat.card_prod, natCard_fun_fin, natCard_fun_fin, natCard_fun_prod] at h
  push_cast at h
  rw [h, pow_add, Nat.mul_succ, pow_add]
  field_simp
  ring

end HashDistance

/-! ### Theorem 1 (iv): the shifted pair is linearly independent -/

theorem toPoly_add {N : ℕ} (v w : Fin N → F) : toPoly (v + w) = toPoly v + toPoly w := by
  simp [toPoly, Finset.sum_add_distrib]

theorem toPoly_smul {N : ℕ} (c : F) (v : Fin N → F) : toPoly (c • v) = C c * toPoly v := by
  simp [toPoly, Finset.mul_sum, C_mul_monomial]

theorem toPoly_zero {N : ℕ} : toPoly (0 : Fin N → F) = 0 := by
  simp [toPoly]

/-- **Theorem 1 (iv), independence.** A nonzero input and its shift by one place are linearly
independent, although by `shifted_pair_not_surjective` they are not jointly uniform. -/
theorem shifted_pair_independent (u₁ u₂ : Fin m → F) (hu : u₁ ≠ 0)
    (hshift : toPoly u₂ = X * toPoly u₁) (α β : F) (h : α • u₁ + β • u₂ = 0) :
    α = 0 ∧ β = 0 := by
  have hu' : toPoly u₁ ≠ 0 := fun h0 => hu (toPoly_injective (h0.trans toPoly_zero.symm))
  have hp := congrArg toPoly h
  rw [toPoly_add, toPoly_smul, toPoly_smul, hshift, toPoly_zero] at hp
  have hf : (C α + C β * X) * toPoly u₁ = 0 := by
    rw [← hp]
    ring
  have hz : C α + C β * X = 0 := (mul_eq_zero.mp hf).resolve_right hu'
  have h0 := congrArg (fun p => p.coeff 0) hz
  have h1 := congrArg (fun p => p.coeff 1) hz
  simp at h0 h1
  exact ⟨h0, h1⟩

/-! ### Theorem 3: the criterion for two inputs -/

theorem degree_lt_of_natDegree_lt {p : F[X]} (h : p.natDegree < k) : p.degree < k :=
  lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast h)

/-- **Theorem 3, the criterion.** Write the two inputs as `u₁ = g a`, `u₂ = g b` with `a`, `b`
coprime. Their outputs under one seed are jointly uniform exactly when
`k ≤ max (deg a) (deg b)`: two inputs are bad together exactly when their ratio, in lowest
terms, has numerator and denominator of degree below `k`. -/
theorem pair_surjective_iff (u₁ u₂ : Fin m → F) (g a b : F[X]) (hg : g ≠ 0)
    (hab : IsCoprime a b) (h₁ : toPoly u₁ = g * a) (h₂ : toPoly u₂ = g * b) :
    Function.Surjective (out k ![u₁, u₂]) ↔ k ≤ max a.natDegree b.natDegree := by
  rw [jointly_uniform_iff]
  constructor
  · intro h
    by_contra hlt
    rw [not_le, max_lt_iff] at hlt
    have hf := h ![b, -a] (by
      intro l
      fin_cases l
      · simpa using degree_lt_of_natDegree_lt hlt.2
      · simpa using degree_lt_of_natDegree_lt hlt.1) (by
      simp [Fin.sum_univ_two, h₁, h₂]
      ring)
    have hb : b = 0 := by simpa using congrFun hf 0
    have ha : a = 0 := by simpa using congrFun hf 1
    rw [ha, hb] at hab
    exact not_isUnit_zero (isCoprime_zero_left.mp hab)
  · intro hk f hf hrel
    by_contra hne
    have hrel' : g * (f 0 * a + f 1 * b) = 0 := by
      have := hrel
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        h₁, h₂] at this
      rw [← this]
      ring
    have hz : f 0 * a + f 1 * b = 0 := (mul_eq_zero.mp hrel').resolve_left hg
    have hnat : ∀ p : F[X], p ≠ 0 → p.degree < k → p.natDegree < k := fun p hp hd =>
      (natDegree_lt_iff_degree_lt hp).mpr hd
    have hf01 : f 0 ≠ 0 ∨ f 1 ≠ 0 := by
      by_contra hcon
      rw [not_or, not_not, not_not] at hcon
      apply hne
      funext l
      fin_cases l
      · exact hcon.1
      · exact hcon.2
    have hkpos : 0 < k := by
      rcases hf01 with h0 | h1
      · exact lt_of_le_of_lt (Nat.zero_le _) (hnat _ h0 (hf 0))
      · exact lt_of_le_of_lt (Nat.zero_le _) (hnat _ h1 (hf 1))
    -- `a` divides `f 1` and `b` divides `f 0`
    have hadvd : a ∣ f 1 := by
      have : a ∣ f 1 * b := ⟨-f 0, by linear_combination hz⟩
      exact hab.dvd_of_dvd_mul_right this
    have hbdvd : b ∣ f 0 := by
      have : b ∣ f 0 * a := ⟨-f 1, by linear_combination hz⟩
      exact hab.symm.dvd_of_dvd_mul_right this
    have hadeg : a.natDegree < k := by
      by_cases h1 : f 1 = 0
      · have h0 : f 0 ≠ 0 := hf01.resolve_right (not_not.mpr h1)
        have : a = 0 := by
          rw [h1, zero_mul, add_zero] at hz
          exact (mul_eq_zero.mp hz).resolve_left h0
        rw [this, natDegree_zero]
        exact hkpos
      · exact lt_of_le_of_lt (natDegree_le_of_dvd hadvd h1) (hnat _ h1 (hf 1))
    have hbdeg : b.natDegree < k := by
      by_cases h0 : f 0 = 0
      · have h1 : f 1 ≠ 0 := hf01.resolve_left (not_not.mpr h0)
        have : b = 0 := by
          rw [h0, zero_mul, zero_add] at hz
          exact (mul_eq_zero.mp hz).resolve_left h1
        rw [this, natDegree_zero]
        exact hkpos
      · exact lt_of_le_of_lt (natDegree_le_of_dvd hbdvd h0) (hnat _ h0 (hf 0))
    exact absurd hk (not_le.mpr (max_lt hadeg hbdeg))

/-! ### Theorem 5: jointly uniform inputs exist exactly when `kd ≤ m + k - 1` -/

/-- The inputs `x^(l k)`, `l = 0, …, d - 1`: a single `1` at position `l k`. -/
def spaced (k d m : ℕ) : Fin d → Fin m → F :=
  fun l j => if (j : ℕ) = l * k then 1 else 0

/-- On the spaced inputs the outputs are disjoint blocks of the seed. -/
theorem out_spaced (h : k * d ≤ m + k - 1) (t : Fin (m + k - 1) → F) (l : Fin d) (i : Fin k)
    (r : Fin (m + k - 1)) (hr : (r : ℕ) = l * k + i) :
    out k (spaced k d m) t (l, i) = t r := by
  have hl := l.isLt
  have hi := i.isLt
  have h1 : (l + 1) * k ≤ d * k := Nat.mul_le_mul_right k hl
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm d k] at h1
  have hlt : (l : ℕ) * k < m := by
    generalize (l : ℕ) * k = A at h1 ⊢
    generalize k * d = B at h h1
    omega
  rw [out_apply, hankel, Finset.sum_eq_single (⟨l * k, hlt⟩ : Fin m)]
  · have e : idx i (⟨l * k, hlt⟩ : Fin m) = r := by
      apply Fin.ext
      simp only [idx]
      omega
    simp [spaced, e]
  · intro b _ hb
    have : ¬ (b : ℕ) = l * k := fun hbl => hb (Fin.ext hbl)
    simp [spaced, this]
  · simp

/-- **Theorem 5, sufficiency.** If `kd ≤ m + k - 1`, the inputs `x^(l k)` are jointly uniform. -/
theorem spaced_surjective (h : k * d ≤ m + k - 1) :
    Function.Surjective (out k (spaced (F := F) k d m)) := by
  intro y
  refine ⟨fun r => if hr : (r : ℕ) < k * d then
    y (⟨r / k, Nat.div_lt_of_lt_mul hr⟩,
      ⟨r % k, Nat.mod_lt _ (Nat.pos_of_ne_zero (by rintro rfl; simp at hr))⟩) else 0, ?_⟩
  funext p
  obtain ⟨l, i⟩ := p
  have hl := l.isLt
  have hi := i.isLt
  have hk : 0 < k := by omega
  have h1 : (l + 1) * k ≤ d * k := Nat.mul_le_mul_right k hl
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm d k] at h1
  have hlt : (l : ℕ) * k + i < k * d := by omega
  have hlt' : (l : ℕ) * k + i < m + k - 1 := by omega
  rw [out_spaced h _ l i ⟨l * k + i, hlt'⟩ rfl, dif_pos hlt]
  have e1 : ((l : ℕ) * k + i) / k = l := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt hi, Nat.zero_add]
  have e2 : ((l : ℕ) * k + i) % k = i := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
  congr 1
  exact Prod.ext (Fin.ext e1) (Fin.ext e2)

/-- **Theorem 5.** Over a finite field there are `d` inputs of length `m` whose outputs of
length `k` under one seed are jointly uniform if and only if `kd ≤ m + k - 1`. -/
theorem exists_jointly_uniform_iff [Fintype F] :
    (∃ u : Fin d → Fin m → F, Function.Surjective (out k u)) ↔ k * d ≤ m + k - 1 := by
  constructor
  · rintro ⟨u, hu⟩
    by_contra hlt
    exact not_surjective_of_lt u (not_le.mp hlt) hu
  · intro h
    exact ⟨spaced k d m, spaced_surjective h⟩

end Toeplitz
