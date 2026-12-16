/-
AARD mechanism analysis -- words in several multipliers, pencils, residues, pure powers.

R94: the function `Δ(w) = u (A_w v)` on words vanishes identically exactly when `u` vanishes on the
span of the vectors `A_w v`, and the words of length below the dimension of that span decide.
R89: the box test for exponents of several multipliers, commuting or not.
R91: along a pencil of subspaces the window determinant is linear in the parameter, and two
shifts share their failing member exactly when one determinant vanishes.
R88: a residue certificate. R98: the window with pure powers.

Produced using Claude to execute and run the generator architecture built by Kareem Ibrahem.
-/
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Aard.Windows

open Module Matrix

namespace Aard

section Words

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The vector `A_w v` of a word `w = i₁ i₂ ⋯ i_r`, that is `A_{i₁} (A_{i₂} (⋯ (A_{i_r} v)))`. -/
def wordVec (A : ι → Module.End K V) (v : V) (w : List ι) : V := (w.map A).prod v

theorem wordVec_nil (A : ι → Module.End K V) (v : V) : wordVec A v [] = v := by
  simp [wordVec]

theorem wordVec_cons (A : ι → Module.End K V) (v : V) (i : ι) (w : List ι) :
    wordVec A v (i :: w) = A i (wordVec A v w) := by
  simp [wordVec]

/-- **R94, the criterion.** `Δ(w) = u (A_w v)` vanishes on every word exactly when `u` vanishes
on the reachable space, the span of the vectors `A_w v`. -/
theorem words_vanish_iff (A : ι → Module.End K V) (u : V →ₗ[K] K) (v : V) :
    (∀ w : List ι, u (wordVec A v w) = 0) ↔
      Submodule.span K (Set.range (wordVec A v)) ≤ LinearMap.ker u := by
  rw [Submodule.span_le]
  constructor
  · rintro h _ ⟨w, rfl⟩
    exact LinearMap.mem_ker.mpr (h w)
  · intro h w
    exact LinearMap.mem_ker.mp (h ⟨w, rfl⟩)

/-- `reach A v j` is the span of the vectors of the words of length at most `j`. -/
def reach (A : ι → Module.End K V) (v : V) (j : ℕ) : Submodule K V :=
  Submodule.span K {x | ∃ w : List ι, w.length ≤ j ∧ wordVec A v w = x}

theorem reach_mono (A : ι → Module.End K V) (v : V) {j k : ℕ} (h : j ≤ k) :
    reach A v j ≤ reach A v k := by
  apply Submodule.span_mono
  rintro x ⟨w, hw, rfl⟩
  exact ⟨w, hw.trans h, rfl⟩

theorem mem_reach_zero (A : ι → Module.End K V) (v : V) : v ∈ reach A v 0 :=
  Submodule.subset_span ⟨[], le_refl _, wordVec_nil A v⟩

/-- A letter moves the reachable space of level `j` into that of level `j + 1`. -/
theorem map_mem_reach (A : ι → Module.End K V) (v : V) (i : ι) (j : ℕ) {x : V}
    (hx : x ∈ reach A v j) : A i x ∈ reach A v (j + 1) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    exact Submodule.subset_span ⟨i :: w, by simpa using hw, wordVec_cons A v i w⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ a hx

/-- Once the reachable spaces stop growing, they contain the vector of every word. -/
theorem wordVec_mem_of_stable (A : ι → Module.End K V) (v : V) (j : ℕ)
    (hst : reach A v (j + 1) = reach A v j) (w : List ι) : wordVec A v w ∈ reach A v j := by
  induction w with
  | nil => rw [wordVec_nil]; exact reach_mono A v (Nat.zero_le j) (mem_reach_zero A v)
  | cons i w ih =>
    rw [wordVec_cons, ← hst]
    exact map_mem_reach A v i j ih

/-- While the reachable spaces grow, their dimension grows by at least one at each level. -/
theorem reach_finrank_growth [FiniteDimensional K V] (A : ι → Module.End K V) (v : V)
    (hv : v ≠ 0) (j : ℕ) (h : ∀ i < j, reach A v (i + 1) ≠ reach A v i) :
    j + 1 ≤ finrank K (reach A v j) := by
  induction j with
  | zero =>
    have hne : reach A v 0 ≠ ⊥ := fun hb =>
      hv ((Submodule.eq_bot_iff _).mp hb v (mem_reach_zero A v))
    have hlt := Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr hne)
    rw [finrank_bot] at hlt
    omega
  | succ j ih =>
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have hlt : reach A v j < reach A v (j + 1) :=
      lt_of_le_of_ne (reach_mono A v (Nat.le_succ j))
        (fun e => h j (Nat.lt_succ_self j) e.symm)
    have h2 := Submodule.finrank_lt_finrank_of_lt hlt
    omega

/-- The reachable spaces lie in the span of the vectors of all words. -/
theorem reach_le_span (A : ι → Module.End K V) (v : V) (j : ℕ) :
    reach A v j ≤ Submodule.span K (Set.range (wordVec A v)) := by
  apply Submodule.span_mono
  rintro x ⟨w, _, rfl⟩
  exact ⟨w, rfl⟩

theorem wordVec_zero (A : ι → Module.End K V) (w : List ι) : wordVec A (0 : V) w = 0 := by
  induction w with
  | nil => rw [wordVec_nil]
  | cons i w ih => rw [wordVec_cons, ih, map_zero]

/-- The reachable spaces stop growing before the level `d`, the dimension of the span of the
vectors of all words. -/
theorem exists_reach_stable [FiniteDimensional K V] (A : ι → Module.End K V) (v : V)
    (hv : v ≠ 0) :
    ∃ j, j < finrank K (Submodule.span K (Set.range (wordVec A v))) ∧
      reach A v (j + 1) = reach A v j := by
  by_contra hne
  have h1 := reach_finrank_growth A v hv
    (finrank K (Submodule.span K (Set.range (wordVec A v))))
    (fun i hi heq => hne ⟨i, hi, heq⟩)
  have h2 := Submodule.finrank_mono (reach_le_span A v
    (finrank K (Submodule.span K (Set.range (wordVec A v)))))
  omega

/-- **R94: `L_∞ = L_(d-1)`.** The words of length at most `d - 1` span the reachable space, where
`d` is its dimension. -/
theorem reach_pred_eq_span [FiniteDimensional K V] (A : ι → Module.End K V) (v : V) :
    reach A v (finrank K (Submodule.span K (Set.range (wordVec A v))) - 1)
      = Submodule.span K (Set.range (wordVec A v)) := by
  apply le_antisymm (reach_le_span A v _)
  rw [Submodule.span_le]
  rintro _ ⟨w, rfl⟩
  by_cases hv : v = 0
  · rw [hv, wordVec_zero]; exact Submodule.zero_mem _
  · obtain ⟨j, hj, hst⟩ := exists_reach_stable A v hv
    exact reach_mono A v (by omega) (wordVec_mem_of_stable A v j hst w)

/-- **R94, the length bound `d - 1`.** Let `d` be the dimension of the reachable space, the span
of the vectors `A_w v` over all words. If `Δ(w) = u (A_w v)` vanishes on every word of length
below `d`, it vanishes on every word. So a word with `Δ(w) ≠ 0`, if there is one, can be found
among the words of length at most `d - 1`. -/
theorem word_length_bound_reach [FiniteDimensional K V] (A : ι → Module.End K V)
    (u : V →ₗ[K] K) (v : V)
    (h : ∀ w : List ι, w.length < finrank K (Submodule.span K (Set.range (wordVec A v))) →
      u (wordVec A v w) = 0) :
    ∀ w : List ι, u (wordVec A v w) = 0 := by
  by_cases hv : v = 0
  · intro w
    rw [hv, wordVec_zero, map_zero]
  · obtain ⟨j, hj, hst⟩ := exists_reach_stable A v hv
    have hle : reach A v j ≤ LinearMap.ker u := by
      rw [reach, Submodule.span_le]
      rintro x ⟨w, hw, rfl⟩
      exact LinearMap.mem_ker.mpr (h w (lt_of_le_of_lt hw hj))
    intro w
    exact LinearMap.mem_ker.mp (hle (wordVec_mem_of_stable A v j hst w))

/-- **R94, the length bound `N - 1`.** If `Δ(w) = u (A_w v)` vanishes on every word of length
below the dimension `N` of the space, it vanishes on every word. -/
theorem word_length_bound [FiniteDimensional K V] (A : ι → Module.End K V) (u : V →ₗ[K] K)
    (v : V) (h : ∀ w : List ι, w.length < finrank K V → u (wordVec A v w) = 0) :
    ∀ w : List ι, u (wordVec A v w) = 0 :=
  word_length_bound_reach A u v
    (fun w hw => h w (lt_of_lt_of_le hw (Submodule.finrank_le _)))

end Words

section Box

variable {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]

/-- The product `A₁^(e₁) ⋯ A_t^(e_t)` of powers of a list of multipliers. -/
def powProd (L : List (Matrix n n R)) (e : List ℕ) : Matrix n n R :=
  (List.zipWith (· ^ ·) L e).prod

theorem powProd_cons (A : Matrix n n R) (L : List (Matrix n n R)) (a : ℕ) (e : List ℕ) :
    powProd (A :: L) (a :: e) = A ^ a * powProd L e := by
  simp [powProd]

/-- **R89, the box test.** Let `Δ(e) = u · A₁^(e₁) ⋯ A_t^(e_t) · v` for square matrices of size
`N` over a commutative ring, commuting or not. If `Δ` vanishes at every exponent vector with all
entries below `N`, it vanishes at every exponent vector. -/
theorem box_test (L : List (Matrix n n R)) : ∀ (u v : n → R),
    (∀ e : List ℕ, e.length = L.length → (∀ x ∈ e, x < Fintype.card n) →
      u ⬝ᵥ (powProd L e *ᵥ v) = 0) →
    ∀ e : List ℕ, e.length = L.length → u ⬝ᵥ (powProd L e *ᵥ v) = 0 := by
  induction L with
  | nil =>
    intro u v h e he
    have he0 : e = [] := List.length_eq_zero_iff.mp he
    subst he0
    exact h [] rfl (by simp)
  | cons A L ih =>
    intro u v h e he
    obtain ⟨a, e', rfl⟩ : ∃ a e', e = a :: e' := by
      cases e with
      | nil => simp at he
      | cons a e' => exact ⟨a, e', rfl⟩
    have he' : e'.length = L.length := by simpa using he
    have step1 : ∀ e'' : List ℕ, e''.length = L.length → (∀ x ∈ e'', x < Fintype.card n) →
        ∀ a, u ⬝ᵥ ((A ^ a) *ᵥ (powProd L e'' *ᵥ v)) = 0 := by
      intro e'' hl hb
      exact bilinSeq_eq_zero_of_first A u (powProd L e'' *ᵥ v) (by
        intro m hm
        have h1 := h (m :: e'') (by simp [hl]) (by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hm
          · exact hb x hx)
        rw [powProd_cons, ← Matrix.mulVec_mulVec] at h1
        exact h1)
    have key := ih (u ᵥ* A ^ a) v (by
      intro e'' hl hb
      rw [← Matrix.dotProduct_mulVec]
      exact step1 e'' hl hb a) e' he'
    rw [powProd_cons, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
    exact key

end Box

section Pencils

/-- **R91, one member for each shift.** Replacing a column `c` of a square matrix by `c + t c'`
makes the determinant linear in `t`. For the window of a pencil of subspaces this is
`Δ(t, m) = a₀(m) + t a₁(m)`. -/
theorem pencil_det_linear {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    (M : Matrix n n R) (j : n) (c c' : n → R) (t : R) :
    (M.updateCol j (c + t • c')).det = (M.updateCol j c).det + t * (M.updateCol j c').det := by
  rw [Matrix.det_updateCol_add, Matrix.det_updateCol_smul]

/-- **R91, failing twice.** With `a₁`, `b₁` not zero, the two equations `a₀ + t a₁ = 0` and
`b₀ + t b₁ = 0` have a common solution `t` exactly when `a₀ b₁ - b₀ a₁ = 0`. For a pencil this is
`F(m₁, m₂) = a₀(m₁) a₁(m₂) - a₀(m₂) a₁(m₁) = 0`. -/
theorem pencil_fail_twice_iff {F : Type*} [Field F] (a₀ a₁ b₀ b₁ : F) (ha : a₁ ≠ 0) :
    (∃ t : F, a₀ + t * a₁ = 0 ∧ b₀ + t * b₁ = 0) ↔ a₀ * b₁ - b₀ * a₁ = 0 := by
  constructor
  · rintro ⟨t, h1, h2⟩
    linear_combination b₁ * h1 - a₁ * h2
  · intro h
    refine ⟨-a₀ * a₁⁻¹, ?_, ?_⟩
    · rw [mul_assoc, inv_mul_cancel₀ ha]; ring
    · have key : (b₀ + -a₀ * a₁⁻¹ * b₁) * a₁ = 0 := by
        have e : (b₀ + -a₀ * a₁⁻¹ * b₁) * a₁ = b₀ * a₁ - a₀ * b₁ * (a₁⁻¹ * a₁) := by ring
        rw [e, inv_mul_cancel₀ ha]
        linear_combination -h
      exact (mul_eq_zero.mp key).resolve_right ha

end Pencils

section Residues

/-- **R88, a residue certificate.** If an integer sequence is periodic modulo `p` with period `L`
and has no zero residue on one period, then it has no zero at all. -/
theorem residue_certificate (f : ℕ → ℤ) (p L : ℕ) (hL : 0 < L)
    (hper : ∀ m, ((f (m + L) : ℤ) : ZMod p) = ((f m : ℤ) : ZMod p))
    (hres : ∀ m < L, ((f m : ℤ) : ZMod p) ≠ 0) : ∀ m, f m ≠ 0 := by
  have hmod : ∀ m, ((f m : ℤ) : ZMod p) = ((f (m % L) : ℤ) : ZMod p) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      by_cases hm : m < L
      · rw [Nat.mod_eq_of_lt hm]
      · have hle : L ≤ m := not_lt.mp hm
        have h1 := ih (m - L) (by omega)
        have h2 := hper (m - L)
        rw [Nat.sub_add_cancel hle] at h2
        rw [h2, h1, ← Nat.mod_eq_sub_mod hle]
  intro m hm
  have h := hres (m % L) (Nat.mod_lt m hL)
  rw [← hmod m, hm] at h
  exact h (by simp)

end Residues

section PurePowers

/-- **R98, the window with pure powers.** With the multipliers `diag(a,1,1)`, `diag(1,b,1)`,
`diag(1,1,c)`, the sketch `(1,1,1)` and the vector `(1,1,-1)`, the window at the exponents
`(m₁, m₂, m₃)` is `a^m₁ + b^m₂ - c^m₃`. -/
theorem purePower_window {R : Type*} [CommRing R] (a b c : R) (m₁ m₂ m₃ : ℕ) :
    (fun _ : Fin 3 => (1 : R)) ⬝ᵥ
      ((Matrix.diagonal ![a, 1, 1] ^ m₁ * Matrix.diagonal ![1, b, 1] ^ m₂
        * Matrix.diagonal ![1, 1, c] ^ m₃) *ᵥ ![1, 1, -1]) = a ^ m₁ + b ^ m₂ - c ^ m₃ := by
  rw [Matrix.diagonal_pow, Matrix.diagonal_pow, Matrix.diagonal_pow,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  simp [Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_three]
  ring

/-- **R98.** The window with pure powers fails exactly at the solutions of `a^x + b^y = c^z`. -/
theorem purePower_fails_iff {R : Type*} [CommRing R] (a b c : R) (m₁ m₂ m₃ : ℕ) :
    (fun _ : Fin 3 => (1 : R)) ⬝ᵥ
      ((Matrix.diagonal ![a, 1, 1] ^ m₁ * Matrix.diagonal ![1, b, 1] ^ m₂
        * Matrix.diagonal ![1, 1, c] ^ m₃) *ᵥ ![1, 1, -1]) = 0 ↔ a ^ m₁ + b ^ m₂ = c ^ m₃ := by
  rw [purePower_window, sub_eq_zero]

/-- **R98.** The bases 3 and 5 with `c = 2` have three failing exponent vectors. -/
theorem purePower_three_solutions :
    (3 : ℤ) ^ 1 + 5 ^ 1 = 2 ^ 3 ∧ (3 : ℤ) ^ 3 + 5 ^ 1 = 2 ^ 5 ∧ (3 : ℤ) ^ 1 + 5 ^ 3 = 2 ^ 7 := by
  norm_num

/-- **R89, failure along a lattice direction.** With the multipliers `diag(4,1)` and `diag(1,2)`,
the sketch `(1,1)` and the vector `(1,-1)`, the window at the exponents `(m₁, m₂)` is
`4^m₁ - 2^m₂`. -/
theorem lattice_window {R : Type*} [CommRing R] (m₁ m₂ : ℕ) :
    (fun _ : Fin 2 => (1 : R)) ⬝ᵥ
      ((Matrix.diagonal ![4, 1] ^ m₁ * Matrix.diagonal ![1, 2] ^ m₂) *ᵥ ![1, -1])
      = 4 ^ m₁ - 2 ^ m₂ := by
  rw [Matrix.diagonal_pow, Matrix.diagonal_pow, Matrix.diagonal_mul_diagonal]
  simp [Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_two]
  ring

/-- **R89.** That window fails exactly on the line `m₂ = 2 m₁`. -/
theorem lattice_fails_iff (m₁ m₂ : ℕ) : (4 : ℤ) ^ m₁ - 2 ^ m₂ = 0 ↔ m₂ = 2 * m₁ := by
  constructor
  · intro h
    have h1 : (4 : ℕ) ^ m₁ = 2 ^ m₂ := by exact_mod_cast sub_eq_zero.mp h
    have h2 : (2 : ℕ) ^ (2 * m₁) = 2 ^ m₂ := by rw [pow_mul]; exact h1
    exact (Nat.pow_right_injective (le_refl 2) h2).symm
  · rintro rfl
    rw [pow_mul]
    norm_num

end PurePowers

end Aard
