/-
Reusing one Toeplitz seed: the exact rule for joint uniformity.

Lean 4 / Mathlib formalization of Theorem 1, parts (i), (ii) and (iv), and of Corollaries 1 and 2
of "Reusing one Toeplitz seed: proof of the exact rule for joint uniformity" (revision 3).

Produced using Claude Mythos 5.2 (Anthropic) to execute and run the generator architecture built by
Kareem Ibrahem, within his AARD protocol (Arithmetic Abstraction and Relational Discovery).

Setting.  `F` is a field, the seed is `t : Fin (m + k - 1) → F`, an input is `u : Fin m → F`,
and the Hankel matrix `S[i][j] = t (i + j)` sends `u` to `hankel t u : Fin k → F`.
-/
import Mathlib.Data.Matrix.Rank
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.FieldTheory.Finite.Basic

open Polynomial

namespace Toeplitz

variable {F : Type*} [Field F] {m k d : ℕ}

/-! ### Definitions -/

/-- The seed position `i + j` read by row `i` and column `j` of the Hankel matrix. -/
def idx (i : Fin k) (j : Fin m) : Fin (m + k - 1) :=
  ⟨i + j, by have := i.isLt; have := j.isLt; omega⟩

/-- The output `S · u` of the `k × m` Hankel matrix `S[i][j] = t (i + j)` on the input `u`. -/
def hankel (t : Fin (m + k - 1) → F) (u : Fin m → F) : Fin k → F :=
  fun i => ∑ j, t (idx i j) * u j

/-- The joint output `(S u₁, …, S u_d)` as a linear function of the seed. -/
def out (k : ℕ) (u : Fin d → Fin m → F) : (Fin (m + k - 1) → F) →ₗ[F] (Fin d × Fin k → F) where
  toFun t := fun p => hankel t (u p.1) p.2
  map_add' s t := by
    funext p
    simp [hankel, add_mul, Finset.sum_add_distrib]
  map_smul' c t := by
    funext p
    simp [hankel, Finset.mul_sum, mul_assoc]

/-- A vector of coefficients read as a polynomial. -/
noncomputable def toPoly {N : ℕ} (v : Fin N → F) : F[X] :=
  ∑ j : Fin N, monomial (j : ℕ) (v j)

/-- The coefficient vector of the shifted input `x^i · u`, of length `m + k - 1`. -/
def shiftVec (u : Fin m → F) (i : Fin k) : Fin (m + k - 1) → F :=
  fun r => ∑ j : Fin m, if (i : ℕ) + j = r then u j else 0

/-- The `kd × (m + k - 1)` matrix whose rows are the shifted inputs. -/
def shiftMatrix (k : ℕ) (u : Fin d → Fin m → F) : Matrix (Fin d × Fin k) (Fin (m + k - 1)) F :=
  Matrix.of fun p => shiftVec (u p.1) p.2

/-- `D`: the dimension of the span of the `kd` shifted inputs `x^i · u_l`. -/
noncomputable def shiftRank (k : ℕ) (u : Fin d → Fin m → F) : ℕ :=
  Module.finrank F (Submodule.span F (Set.range fun p : Fin d × Fin k => shiftVec (u p.1) p.2))

/-! ### Polynomials and coefficient vectors -/

theorem coeff_toPoly {N : ℕ} (v : Fin N → F) (r : ℕ) :
    (toPoly v).coeff r = if h : r < N then v ⟨r, h⟩ else 0 := by
  simp only [toPoly, finset_sum_coeff, coeff_monomial]
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨r, h⟩ : Fin N)]
    · simp
    · intro b _ hb
      rw [if_neg]
      intro hbr
      exact hb (Fin.ext hbr)
    · simp
  · apply Finset.sum_eq_zero
    intro b _
    rw [if_neg]
    intro hbr
    exact h (hbr ▸ b.isLt)

theorem degree_toPoly_lt {N : ℕ} (v : Fin N → F) : (toPoly v).degree < N := by
  rw [degree_lt_iff_coeff_zero]
  intro r hr
  rw [coeff_toPoly, dif_neg (not_lt.mpr hr)]

theorem toPoly_coeff_of_degree_lt {N : ℕ} {p : F[X]} (hp : p.degree < N) :
    toPoly (fun i : Fin N => p.coeff i) = p := by
  ext r
  rw [coeff_toPoly]
  split_ifs with h
  · rfl
  · exact ((degree_lt_iff_coeff_zero p N).mp hp r (not_lt.mp h)).symm

theorem toPoly_injective {N : ℕ} : Function.Injective (toPoly : (Fin N → F) → F[X]) := by
  intro v w h
  funext i
  have := congrArg (fun p => p.coeff (i : ℕ)) h
  simpa [coeff_toPoly, i.isLt] using this

/-- Coefficients of a relation `∑ f_l · u_l`, with the `f_l` given by coefficient vectors. -/
theorem coeff_rel (a : Fin d → Fin k → F) (u : Fin d → Fin m → F) (r : ℕ) :
    (∑ l, toPoly (a l) * toPoly (u l)).coeff r =
      ∑ l, ∑ i : Fin k, ∑ j : Fin m, if (i : ℕ) + j = r then a l i * u l j else 0 := by
  simp only [toPoly, Finset.sum_mul_sum, monomial_mul_monomial, finset_sum_coeff, coeff_monomial]

theorem coeff_rel_eq_zero_of_le (a : Fin d → Fin k → F) (u : Fin d → Fin m → F) {r : ℕ}
    (hr : m + k - 1 ≤ r) : (∑ l, toPoly (a l) * toPoly (u l)).coeff r = 0 := by
  rw [coeff_rel]
  refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  rw [if_neg]
  have := i.isLt
  have := j.isLt
  omega

/-! ### The shift identity (Lemma 1), in the form used throughout -/

/-- A linear combination of the output symbols with coefficients `a` is the pairing of the seed
with the coefficients of the polynomial `∑ f_l · u_l`, where `f_l = toPoly (a l)`. -/
theorem pairing (a : Fin d → Fin k → F) (u : Fin d → Fin m → F) (t : Fin (m + k - 1) → F) :
    ∑ p : Fin d × Fin k, a p.1 p.2 * out k u t p =
      ∑ r : Fin (m + k - 1), t r * (∑ l, toPoly (a l) * toPoly (u l)).coeff r := by
  have hterm : ∀ (l : Fin d) (i : Fin k) (j : Fin m),
      (∑ r : Fin (m + k - 1), t r * if (i : ℕ) + j = r then a l i * u l j else 0) =
        a l i * (t (idx i j) * u l j) := by
    intro l i j
    rw [Finset.sum_eq_single (idx i j)]
    · simp [idx]
      ring
    · intro b _ hb
      rw [if_neg, mul_zero]
      intro h
      exact hb (Fin.ext h.symm)
    · simp
  have hR : (∑ r : Fin (m + k - 1), t r * (∑ l, toPoly (a l) * toPoly (u l)).coeff r) =
      ∑ l : Fin d, ∑ i : Fin k, ∑ j : Fin m, a l i * (t (idx i j) * u l j) := by
    simp only [coeff_rel, Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    exact Finset.sum_congr rfl fun j _ => hterm l i j
  rw [hR, Fintype.sum_prod_type]
  simp only [out, hankel, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]

/-! ### Theorem 1 (ii): joint uniformity is the absence of polynomial relations -/

/-- The seed-to-outputs map is onto exactly when the inputs satisfy no relation
`∑ f_l · u_l = 0` with coefficient vectors `a l` of length `k` (so `deg f_l < k`), not all zero. -/
theorem out_surjective_iff (u : Fin d → Fin m → F) :
    Function.Surjective (out k u) ↔
      ∀ a : Fin d → Fin k → F, ∑ l, toPoly (a l) * toPoly (u l) = 0 → a = 0 := by
  classical
  constructor
  · intro hs a ha
    funext l i
    obtain ⟨t, ht⟩ := hs (Pi.single (l, i) 1)
    have h := pairing a u t
    rw [ha, ht] at h
    simpa [Pi.single_apply] using h
  · intro h
    by_contra hns
    have hlt : LinearMap.range (out k u) < ⊤ :=
      lt_top_iff_ne_top.mpr (mt LinearMap.range_eq_top.mp hns)
    obtain ⟨φ, hφ, hle⟩ := Submodule.exists_le_ker_of_lt_top _ hlt
    let a : Fin d → Fin k → F := fun l i => φ (fun q => if (l, i) = q then 1 else 0)
    have hφa : ∀ y : Fin d × Fin k → F, φ y = ∑ p : Fin d × Fin k, a p.1 p.2 * y p := by
      intro y
      rw [LinearMap.pi_apply_eq_sum_univ φ y]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp [a, mul_comm]
    have hrel : ∑ l, toPoly (a l) * toPoly (u l) = 0 := by
      ext r
      rw [coeff_zero]
      by_cases hr : r < m + k - 1
      · have h1 := pairing a u (Pi.single (⟨r, hr⟩ : Fin (m + k - 1)) 1)
        rw [← hφa] at h1
        have h2 : φ (out k u (Pi.single (⟨r, hr⟩ : Fin (m + k - 1)) 1)) = 0 :=
          LinearMap.mem_ker.mp (hle (LinearMap.mem_range_self _ _))
        rw [h2] at h1
        simpa [Pi.single_apply] using h1.symm
      · exact coeff_rel_eq_zero_of_le a u (not_lt.mp hr)
    have ha := h a hrel
    apply hφ
    apply LinearMap.ext
    intro y
    rw [hφa]
    simp [ha]

/-- **Theorem 1 (ii).** The outputs of one seed on `u₁, …, u_d` take every value in `F^(kd)`
(and then, by `card_fiber`, each equally often) if and only if there are no polynomials
`f₁, …, f_d` of degree below `k`, not all zero, with `f₁ u₁ + ⋯ + f_d u_d = 0`. -/
theorem jointly_uniform_iff (u : Fin d → Fin m → F) :
    Function.Surjective (out k u) ↔
      ∀ f : Fin d → F[X], (∀ l, (f l).degree < k) → ∑ l, f l * toPoly (u l) = 0 → f = 0 := by
  rw [out_surjective_iff]
  constructor
  · intro h f hf hrel
    have hfa : ∀ l, toPoly (fun i : Fin k => (f l).coeff i) = f l :=
      fun l => toPoly_coeff_of_degree_lt (hf l)
    have ha := h (fun l i => (f l).coeff i) (by simpa [hfa] using hrel)
    funext l
    rw [← hfa l]
    have : (fun i : Fin k => (f l).coeff i) = 0 := congrFun ha l
    rw [this]
    simp [toPoly]
  · intro h a ha
    have hf := h (fun l => toPoly (a l)) (fun l => degree_toPoly_lt (a l)) ha
    funext l
    apply toPoly_injective
    have := congrFun hf l
    simpa [toPoly] using this

/-! ### Theorem 1 (i): the outputs are uniform on a subspace of dimension `D` -/

section Counting

/-- **Lemma 2.** Under a linear map, every value that occurs is taken by exactly as many
arguments as the kernel has elements. -/
theorem card_fiber_linear {V W : Type*} [AddCommGroup V] [Module F V] [AddCommGroup W]
    [Module F W] (f : V →ₗ[F] W) {y : W} (hy : y ∈ LinearMap.range f) :
    Nat.card {t : V // f t = y} = Nat.card (LinearMap.ker f) := by
  obtain ⟨t₀, rfl⟩ := hy
  refine Nat.card_congr
    { toFun := fun t => ⟨t.1 - t₀, by simp [LinearMap.mem_ker, t.2]⟩
      invFun := fun s => ⟨s.1 + t₀, by simp [LinearMap.mem_ker.mp s.2]⟩
      left_inv := fun t => by simp
      right_inv := fun s => by simp }

/-- A subspace of a finite space over a finite field has `q ^ dim` elements. -/
theorem natCard_submodule [Fintype F] {V : Type*} [AddCommGroup V] [Module F V] [Finite V]
    (p : Submodule F V) : Nat.card p = Nat.card F ^ Module.finrank F p := by
  classical
  haveI : Fintype p := Fintype.ofFinite p
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact card_eq_pow_finrank

/-- The seed-to-outputs map is multiplication by the matrix of shifted inputs. -/
theorem out_eq_mulVecLin (u : Fin d → Fin m → F) :
    out k u = (shiftMatrix k u).mulVecLin := by
  apply LinearMap.ext
  intro t
  funext p
  simp only [out, hankel, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVecLin_apply, Matrix.mulVec,
    Matrix.dotProduct, shiftMatrix, Matrix.of_apply, shiftVec, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single (idx p.2 j)]
  · simp [idx, mul_comm]
  · intro b _ hb
    rw [if_neg, zero_mul]
    intro h
    exact hb (Fin.ext h.symm)
  · simp

/-- The image of the seed-to-outputs map has dimension `D`, the rank of the shifted inputs
(row rank equals column rank). -/
theorem finrank_range_out (u : Fin d → Fin m → F) :
    Module.finrank F (LinearMap.range (out k u)) = shiftRank k u := by
  rw [out_eq_mulVecLin, ← Matrix.rank, Matrix.rank_eq_finrank_span_row]
  rfl

variable [Fintype F]

/-- **Theorem 1 (i), first half.** The joint output takes exactly `q^D` values. -/
theorem card_range_out (u : Fin d → Fin m → F) :
    Nat.card (LinearMap.range (out k u)) = Nat.card F ^ shiftRank k u := by
  rw [natCard_submodule, finrank_range_out]

/-- **Theorem 1 (i), second half.** Each of these values is produced by exactly `q^(n - D)` of
the `q^n` seeds, `n = m + k - 1`: the joint output is uniform on a subspace of dimension `D`. -/
theorem card_fiber (u : Fin d → Fin m → F) {y : Fin d × Fin k → F}
    (hy : y ∈ LinearMap.range (out k u)) :
    Nat.card {t : Fin (m + k - 1) → F // out k u t = y} =
      Nat.card F ^ (m + k - 1 - shiftRank k u) := by
  have h3 := LinearMap.finrank_range_add_finrank_ker (out k u)
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, finrank_range_out] at h3
  have h4 : Module.finrank F (LinearMap.ker (out k u)) = m + k - 1 - shiftRank k u := by omega
  rw [card_fiber_linear (out k u) hy, natCard_submodule, h4]

/-- The rank `D` never exceeds the number `kd` of output symbols nor the seed length. -/
theorem shiftRank_le (u : Fin d → Fin m → F) :
    shiftRank k u ≤ k * d ∧ shiftRank k u ≤ m + k - 1 := by
  rw [← finrank_range_out]
  constructor
  · have h := Submodule.finrank_le (LinearMap.range (out k u))
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin] at h
    rw [Nat.mul_comm]
    exact h
  · have h := LinearMap.finrank_range_add_finrank_ker (out k u)
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
    omega

/-- Joint uniformity on all of `F^(kd)` is the same as `D = kd`. -/
theorem out_surjective_iff_shiftRank (u : Fin d → Fin m → F) :
    Function.Surjective (out k u) ↔ shiftRank k u = k * d := by
  rw [← finrank_range_out, ← LinearMap.range_eq_top]
  have hc : Module.finrank F (Fin d × Fin k → F) = k * d := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, Nat.mul_comm]
  constructor
  · intro h
    rw [h, finrank_top, hc]
  · intro h
    exact Submodule.eq_top_of_finrank_eq (h.trans hc.symm)

/-- **Corollary 2.** If `kd > m + k - 1`, no choice of inputs is jointly uniform. -/
theorem not_surjective_of_lt (u : Fin d → Fin m → F) (h : m + k - 1 < k * d) :
    ¬ Function.Surjective (out k u) := by
  rw [out_surjective_iff_shiftRank]
  have := (shiftRank_le (k := k) u).2
  omega

end Counting

/-! ### Corollary 1 and Theorem 1 (iv) -/

/-- **Corollary 1 (classical).** One nonzero input gives a uniform output. -/
theorem one_input_surjective (u : Fin m → F) (hu : u ≠ 0) :
    Function.Surjective (out k (fun _ : Fin 1 => u)) := by
  rw [jointly_uniform_iff]
  intro f _ hrel
  funext l
  have hl : l = 0 := Subsingleton.elim l 0
  subst hl
  have hu' : toPoly u ≠ 0 := fun h => hu (toPoly_injective (by simpa [toPoly] using h))
  simpa [hu'] using hrel

/-- **Theorem 1 (iv), the relation.** An input and its shift by one place satisfy the relation
`x · u₁ - 1 · u₂ = 0`, so for `k ≥ 2` they are never jointly uniform. -/
theorem shifted_pair_not_surjective (u₁ u₂ : Fin m → F)
    (hshift : toPoly u₂ = X * toPoly u₁) (hk : 2 ≤ k) :
    ¬ Function.Surjective (out k ![u₁, u₂]) := by
  rw [jointly_uniform_iff]
  intro h
  have hk' : ((1 : ℕ) : WithBot ℕ) < (k : WithBot ℕ) := by exact_mod_cast hk
  have hf := h ![X, -1] (by
    intro l
    fin_cases l
    · simpa using hk'
    · simpa using lt_of_le_of_lt (by simp : (0 : WithBot ℕ) ≤ 1) hk') (by
    simp [Fin.sum_univ_two, hshift])
  have h0 := congrFun hf 0
  simp at h0

/-- The only column `j` with `c + j = r` is `j = r - c`. -/
theorem sum_ite_shift (v : Fin m → F) (c r : ℕ) :
    (∑ j : Fin m, if c + j = r then v j else 0) =
      if h : c ≤ r ∧ r - c < m then v ⟨r - c, h.2⟩ else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨r - c, h.2⟩ : Fin m)]
    · have e : c + (r - c) = r := by omega
      simp [e]
    · intro b _ hb
      rw [if_neg]
      intro hbr
      apply hb
      apply Fin.ext
      simp only
      omega
    · simp
  · apply Finset.sum_eq_zero
    intro b _
    rw [if_neg]
    intro hbr
    apply h
    have := b.isLt
    constructor <;> omega

/-- **Theorem 1 (iv), the overlap.** If `u₂` is `u₁` shifted one place, then under every seed the
output on `u₂` is the output on `u₁` shifted one place. -/
theorem hankel_shift (t : Fin (m + k - 1) → F) (u₁ u₂ : Fin m → F)
    (h0 : ∀ j : Fin m, (j : ℕ) = 0 → u₂ j = 0)
    (hs : ∀ j j' : Fin m, (j' : ℕ) = j + 1 → u₂ j' = u₁ j)
    (hlast : ∀ j : Fin m, (j : ℕ) + 1 = m → u₁ j = 0)
    (i i' : Fin k) (hi : (i' : ℕ) = i + 1) : hankel t u₂ i = hankel t u₁ i' := by
  have key : ∀ r : Fin (m + k - 1),
      (∑ j : Fin m, if (i : ℕ) + j = r then u₂ j else 0) =
        ∑ j : Fin m, if (i' : ℕ) + j = r then u₁ j else 0 := by
    intro r
    rw [sum_ite_shift, sum_ite_shift]
    split_ifs with h1 h2 h2
    · by_cases hz : (r : ℕ) - i = 0
      · omega
      · exact hs ⟨r - i', h2.2⟩ ⟨r - i, h1.2⟩ (by simp only; omega)
    · by_cases hz : (r : ℕ) - i = 0
      · exact h0 _ hz
      · exfalso
        apply h2
        constructor <;> omega
    · exact (hlast ⟨r - i', h2.2⟩ (by simp only; omega)).symm
    · rfl
  have expand : ∀ (v : Fin m → F) (c : Fin k),
      hankel t v c = ∑ r : Fin (m + k - 1), t r * ∑ j : Fin m, if (c : ℕ) + j = r then v j else 0 := by
    intro v c
    simp only [hankel, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single (idx c j)]
    · simp [idx]
    · intro b _ hb
      rw [if_neg, mul_zero]
      intro h
      exact hb (Fin.ext h.symm)
    · simp
  rw [expand, expand]
  exact Finset.sum_congr rfl fun r _ => by rw [key r]

end Toeplitz
