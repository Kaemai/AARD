/-
AARD mechanisms, addendum: identity tests for window sequences (R46 to R50).
Produced using Claude to execute and run the generator architecture built by Kareem Ibrahem.

A window determinant is a sequence `m ↦ u ⬝ᵥ (A ^ m *ᵥ v)`, with `A` the `k`-th compound of `Z`.

R46 (identity tests).  `bilinSeq_recurrence` is the Cayley–Hamilton recurrence of such a sequence, and
`bilinSeq_eq_zero_of_first` the identity test: if the first `card n` terms vanish, every term does.
`bilinSeq_eq_zero_of_run` is the same for a run that starts at any shift, and `class_identity_test` for the shifts
`a + L j` of one class modulo `L`.
`bilinSeq_kronecker` writes the product of two such sequences as a sequence of the same kind for the Kronecker product,
and `simultaneous_identity_test` is the consequence used for simultaneous preservation: if the product of two window
sequences vanishes at the first `card n * card k` shifts, it vanishes at every shift.  `IsWindowSeq N f` says that `f` is
such a sequence for a matrix of size `N`; `IsWindowSeq.mul` and `IsWindowSeq.list_prod` close this class under products,
and `family_identity_test` is the identity test for the product of any finite family, on the first `∏ N_i` shifts.

R47 (orders).  `sym_power_count` is the number `C(N + t - 1, t)` of multisets of size `t`, the dimension of the `t`-th
symmetric power.

R48 (period).  `class_nondegenerate`: if every root of unity of the form `a / b` has order dividing `L`, then the `L`-th
powers `a ^ L` and `b ^ L` are equal or their quotient is no root of unity.  So a class of shifts modulo `L` carries a
nondegenerate sequence.

R49 (one prime).  `progression_modulus_bound`: a set with at most `F` elements in every run of `P` consecutive integers
that contains the progression `a + d j` has `P ≤ d F`.  `window_gap` is the inequality behind `(p^n - 1)/F > p - 1`.

R50 (certificates).  `dominant_sum_ne_zero`: a term that is larger in absolute value than the sum of the absolute values
of the others cannot be cancelled.

Outside the Krylov family.  Every statement above is about a sequence `u ⬝ᵥ (A ^ m *ᵥ v)` for arbitrary `u`, `A`, `v`, so it
applies to the windows `S * M ^ m` of any sketch `S` moved by any matrix `M`.  `general_sketch_no_window` is the explicit
instance in which such a sketch preserves no window, although the eigenvalues of `M` have distinct absolute values.
-/
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Data.Sym.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum

namespace Aard

open Matrix Polynomial Finset
open scoped Kronecker

section Recurrence

variable {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]

/-- The sequence `m ↦ u ⬝ᵥ (A ^ m *ᵥ v)`. -/
def bilinSeq (A : Matrix n n R) (u v : n → R) (m : ℕ) : R := u ⬝ᵥ ((A ^ m) *ᵥ v)

omit [DecidableEq n] in
private theorem dot_sum_smul (u v : n → R) (s : Finset ℕ) (c : ℕ → R) (M : ℕ → Matrix n n R) :
    u ⬝ᵥ ((∑ j ∈ s, c j • M j) *ᵥ v) = ∑ j ∈ s, c j * (u ⬝ᵥ (M j *ᵥ v)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.add_mulVec, dotProduct_add, ih,
      Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- Cayley–Hamilton as a linear recurrence for `bilinSeq`. -/
theorem bilinSeq_recurrence (A : Matrix n n R) (u v : n → R) (m : ℕ) :
    ∑ j ∈ range (Fintype.card n + 1), A.charpoly.coeff j * bilinSeq A u v (m + j) = 0 := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim _ _
  have h := Matrix.aeval_self_charpoly A
  rw [Polynomial.aeval_eq_sum_range' (n := Fintype.card n + 1)
    (by rw [Matrix.charpoly_natDegree_eq_dim]; exact Nat.lt_succ_self _)] at h
  have h2 : ∑ j ∈ range (Fintype.card n + 1), A.charpoly.coeff j • (A ^ (m + j)) = 0 := by
    have h' := congrArg (fun M => A ^ m * M) h
    simp only [Finset.mul_sum, mul_zero, Matrix.mul_smul, ← pow_add] at h'
    exact h'
  have h3 := dot_sum_smul u v (range (Fintype.card n + 1)) (fun j => A.charpoly.coeff j) (fun j => A ^ (m + j))
  rw [h2, Matrix.zero_mulVec, dotProduct_zero] at h3
  exact h3.symm

/-- Identity test: a sequence `u ⬝ᵥ (A ^ m *ᵥ v)` whose first `card n` terms vanish is zero. -/
theorem bilinSeq_eq_zero_of_first (A : Matrix n n R) (u v : n → R)
    (h : ∀ m < Fintype.card n, bilinSeq A u v m = 0) : ∀ m, bilinSeq A u v m = 0 := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · intro m; exact Subsingleton.elim _ _
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases hm : m < Fintype.card n
    · exact h m hm
    · obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hm)
      have hrec := bilinSeq_recurrence A u v m'
      rw [Finset.sum_range_succ] at hrec
      have hlead : A.charpoly.coeff (Fintype.card n) = 1 := by
        have hmon := Matrix.charpoly_monic A
        rw [Polynomial.Monic, Polynomial.leadingCoeff, Matrix.charpoly_natDegree_eq_dim] at hmon
        exact hmon
      have hlow : ∑ j ∈ range (Fintype.card n), A.charpoly.coeff j * bilinSeq A u v (m' + j) = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        rw [ih (m' + j) (by have := Finset.mem_range.mp hj; omega), mul_zero]
      rw [hlow, hlead, zero_add, one_mul] at hrec
      rw [Nat.add_comm]
      exact hrec

/-- Moving the start: the sequence of `A ^ a *ᵥ v` is the sequence of `v` shifted by `a`. -/
theorem bilinSeq_shift (A : Matrix n n R) (u v : n → R) (a m : ℕ) :
    bilinSeq A u ((A ^ a) *ᵥ v) m = bilinSeq A u v (m + a) := by
  unfold bilinSeq
  rw [Matrix.mulVec_mulVec, ← pow_add]

/-- A run of `card n` consecutive zeros is followed by zeros only. -/
theorem bilinSeq_eq_zero_of_run (A : Matrix n n R) (u v : n → R) (a : ℕ)
    (h : ∀ m < Fintype.card n, bilinSeq A u v (m + a) = 0) : ∀ m, bilinSeq A u v (m + a) = 0 := by
  intro m
  rw [← bilinSeq_shift]
  apply bilinSeq_eq_zero_of_first
  intro m hm
  rw [bilinSeq_shift]
  exact h m hm

/-- The terms at the shifts `a + L j` form the sequence of `A ^ L`. -/
theorem bilinSeq_class (A : Matrix n n R) (u v : n → R) (a L j : ℕ) :
    bilinSeq (A ^ L) u ((A ^ a) *ᵥ v) j = bilinSeq A u v (a + L * j) := by
  unfold bilinSeq
  rw [Matrix.mulVec_mulVec, ← pow_mul, ← pow_add, Nat.add_comm]

/-- Identity test on a class of shifts: if the terms at `a + L j` vanish for `j < card n`, the whole class vanishes. -/
theorem class_identity_test (A : Matrix n n R) (u v : n → R) (a L : ℕ)
    (h : ∀ j < Fintype.card n, bilinSeq A u v (a + L * j) = 0) : ∀ j, bilinSeq A u v (a + L * j) = 0 := by
  intro j
  rw [← bilinSeq_class]
  apply bilinSeq_eq_zero_of_first
  intro j hj
  rw [bilinSeq_class]
  exact h j hj

variable {k : Type*} [Fintype k] [DecidableEq k]

theorem kronecker_pow' (A : Matrix n n R) (B : Matrix k k R) (m : ℕ) :
    (A ⊗ₖ B) ^ m = (A ^ m) ⊗ₖ (B ^ m) := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, ih, pow_succ, pow_succ, Matrix.mul_kronecker_mul]

omit [DecidableEq n] [DecidableEq k] in
theorem kronecker_mulVec_prod (A : Matrix n n R) (B : Matrix k k R) (v : n → R) (v' : k → R) :
    (A ⊗ₖ B) *ᵥ (fun p : n × k => v p.1 * v' p.2) = fun p => (A *ᵥ v) p.1 * (B *ᵥ v') p.2 := by
  funext p
  obtain ⟨i, i'⟩ := p
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  ring

omit [DecidableEq n] [DecidableEq k] in
theorem dotProduct_prod (u v : n → R) (u' v' : k → R) :
    (fun p : n × k => u p.1 * u' p.2) ⬝ᵥ (fun p => v p.1 * v' p.2) = (u ⬝ᵥ v) * (u' ⬝ᵥ v') := by
  simp only [dotProduct, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  ring

/-- The product of two sequences `u ⬝ᵥ (A ^ m *ᵥ v)` is the sequence of the Kronecker product. -/
theorem bilinSeq_kronecker (A : Matrix n n R) (B : Matrix k k R) (u v : n → R) (u' v' : k → R) (m : ℕ) :
    bilinSeq (A ⊗ₖ B) (fun p : n × k => u p.1 * u' p.2) (fun p => v p.1 * v' p.2) m
      = bilinSeq A u v m * bilinSeq B u' v' m := by
  unfold bilinSeq
  rw [kronecker_pow', kronecker_mulVec_prod, dotProduct_prod]

/-- Simultaneous preservation by identity test: if the product of two window sequences vanishes at the first
`card n * card k` shifts, it vanishes at every shift. -/
theorem simultaneous_identity_test (A : Matrix n n R) (B : Matrix k k R) (u v : n → R) (u' v' : k → R)
    (h : ∀ m < Fintype.card n * Fintype.card k, bilinSeq A u v m * bilinSeq B u' v' m = 0) :
    ∀ m, bilinSeq A u v m * bilinSeq B u' v' m = 0 := by
  intro m
  rw [← bilinSeq_kronecker]
  apply bilinSeq_eq_zero_of_first
  intro m hm
  rw [bilinSeq_kronecker]
  exact h m (by simpa [Fintype.card_prod] using hm)

end Recurrence

section Families

variable {R : Type*} [CommRing R]

/-- Sequences of the form `u ⬝ᵥ (A ^ m *ᵥ v)` with `A` of size `N`: window sequences of order at most `N`. -/
def IsWindowSeq (N : ℕ) (f : ℕ → R) : Prop :=
  ∃ (A : Matrix (Fin N) (Fin N) R) (u v : Fin N → R), ∀ m, f m = bilinSeq A u v m

theorem bilinSeq_reindex {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    (e : n ≃ k) (A : Matrix n n R) (u v : n → R) (m : ℕ) :
    bilinSeq (Matrix.reindex e e A) (u ∘ e.symm) (v ∘ e.symm) m = bilinSeq A u v m := by
  unfold bilinSeq
  have hpow : (Matrix.reindex e e A) ^ m = Matrix.reindex e e (A ^ m) := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ih, pow_succ]; simp [Matrix.submatrix_mul_equiv]
  rw [hpow]
  simp only [Matrix.reindex_apply]
  rw [Matrix.submatrix_mulVec_equiv]
  simp [dotProduct, Function.comp_def]
  exact Equiv.sum_comp e.symm (fun i => u i * (A ^ m *ᵥ v) i)

theorem IsWindowSeq.mul {N M : ℕ} {f g : ℕ → R} (hf : IsWindowSeq N f) (hg : IsWindowSeq M g) :
    IsWindowSeq (N * M) (fun m => f m * g m) := by
  obtain ⟨A, u, v, hA⟩ := hf
  obtain ⟨B, u', v', hB⟩ := hg
  refine ⟨Matrix.reindex finProdFinEquiv finProdFinEquiv (A ⊗ₖ B),
    (fun p : Fin N × Fin M => u p.1 * u' p.2) ∘ finProdFinEquiv.symm,
    (fun p : Fin N × Fin M => v p.1 * v' p.2) ∘ finProdFinEquiv.symm, fun m => ?_⟩
  rw [bilinSeq_reindex, bilinSeq_kronecker, ← hA m, ← hB m]

theorem IsWindowSeq.one : IsWindowSeq (R := R) 1 (fun _ => 1) :=
  ⟨1, fun _ => 1, fun _ => 1, fun m => by simp [bilinSeq, dotProduct]⟩

theorem IsWindowSeq.eq_zero_of_first {N : ℕ} {f : ℕ → R} (hf : IsWindowSeq N f)
    (h : ∀ m < N, f m = 0) : ∀ m, f m = 0 := by
  obtain ⟨A, u, v, hA⟩ := hf
  intro m
  rw [hA]
  apply bilinSeq_eq_zero_of_first
  intro m hm
  rw [← hA]
  exact h m (by simpa using hm)

theorem IsWindowSeq.list_prod (l : List (ℕ × (ℕ → R))) (hl : ∀ x ∈ l, IsWindowSeq x.1 x.2) :
    IsWindowSeq (l.map Prod.fst).prod (fun m => (l.map (fun x => x.2 m)).prod) := by
  induction l with
  | nil => simpa using IsWindowSeq.one
  | cons x l ih =>
    have h1 := hl x (by simp)
    have h2 := ih (fun y hy => hl y (by simp [hy]))
    simpa using h1.mul h2

/-- Any finite family of window sequences: if their product vanishes at the first `∏ N_i` shifts, it vanishes at every
shift. -/
theorem family_identity_test (l : List (ℕ × (ℕ → R))) (hl : ∀ x ∈ l, IsWindowSeq x.1 x.2)
    (h : ∀ m < (l.map Prod.fst).prod, (l.map (fun x => x.2 m)).prod = 0) :
    ∀ m, (l.map (fun x => x.2 m)).prod = 0 :=
  (IsWindowSeq.list_prod l hl).eq_zero_of_first h

end Families

/-- The number of multisets of size `t` on `N` elements: the dimension of the `t`-th symmetric power. -/
theorem sym_power_count (N t : ℕ) : Fintype.card (Sym (Fin N) t) = (N + t - 1).choose t := by
  rw [Sym.card_sym_eq_multichoose, Fintype.card_fin, Nat.multichoose_eq]

/-- If every root of unity of the form `a / b` has order dividing `L`, then `a ^ L` and `b ^ L` are equal or their
quotient is no root of unity. -/
theorem class_nondegenerate {K : Type*} [Field K] {a b : K} (hb : b ≠ 0) {L : ℕ} (hL : 0 < L)
    (htors : ∀ r : ℕ, 0 < r → (a / b) ^ r = 1 → (a / b) ^ L = 1)
    {r : ℕ} (hr : 0 < r) (h : (a ^ L / b ^ L) ^ r = 1) : a ^ L = b ^ L := by
  have h1 : (a / b) ^ (L * r) = 1 := by rw [pow_mul, div_pow]; exact h
  have h2 := htors (L * r) (Nat.mul_pos hL hr) h1
  rw [div_pow] at h2
  exact (div_eq_one_iff_eq (pow_ne_zero _ hb)).mp h2

/-- A set with at most `F` elements in every run of `P` consecutive integers that contains the whole progression
`a + d j` has `P ≤ d F`. -/
theorem progression_modulus_bound (E : ℕ → Prop) [DecidablePred E] (P F a d : ℕ) (hd : 0 < d)
    (hwin : ∀ b, ((Finset.Ico b (b + P)).filter E).card ≤ F)
    (hprog : ∀ j, E (a + d * j)) : P ≤ d * F := by
  have h1 : P ≤ ((Finset.Ico a (a + d * P)).filter E).card := by
    have hsub : (Finset.range P).image (fun j => a + d * j) ⊆ (Finset.Ico a (a + d * P)).filter E := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      rw [Finset.mem_filter, Finset.mem_Ico]
      have hjP : d * j < d * P := Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hj) hd
      exact ⟨⟨Nat.le_add_right _ _, by omega⟩, hprog j⟩
    have hinj : Function.Injective (fun j => a + d * j) := by
      intro x y hxy
      have h' : d * x = d * y := by simpa using hxy
      exact Nat.eq_of_mul_eq_mul_left hd h'
    calc P = (Finset.range P).card := (Finset.card_range P).symm
      _ = ((Finset.range P).image (fun j => a + d * j)).card := (Finset.card_image_of_injective _ hinj).symm
      _ ≤ _ := Finset.card_le_card hsub
  have h2 : ((Finset.Ico a (a + d * P)).filter E).card ≤ d * F := by
    have hsub : (Finset.Ico a (a + d * P)).filter E ⊆
        (Finset.range d).biUnion (fun i => (Finset.Ico (a + i * P) (a + i * P + P)).filter E) := by
      intro x hx
      rw [Finset.mem_filter, Finset.mem_Ico] at hx
      rw [Finset.mem_biUnion]
      have hP : 0 < P := by
        rcases Nat.eq_zero_or_pos P with h0 | h0
        · subst h0; omega
        · exact h0
      refine ⟨(x - a) / P, ?_, ?_⟩
      · rw [Finset.mem_range, Nat.div_lt_iff_lt_mul hP]; omega
      · rw [Finset.mem_filter, Finset.mem_Ico]
        have hdm := Nat.div_add_mod (x - a) P
        have hml := Nat.mod_lt (x - a) hP
        have hcomm : (x - a) / P * P = P * ((x - a) / P) := Nat.mul_comm _ _
        exact ⟨⟨by omega, by omega⟩, hx.2⟩
    calc ((Finset.Ico a (a + d * P)).filter E).card
        ≤ ((Finset.range d).biUnion (fun i => (Finset.Ico (a + i * P) (a + i * P + P)).filter E)).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ i ∈ Finset.range d, ((Finset.Ico (a + i * P) (a + i * P + P)).filter E).card := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ Finset.range d, F := Finset.sum_le_sum (fun i _ => hwin _)
      _ = d * F := by simp
  exact h1.trans h2

/-- `(a - 1)(b - 1) < a b - 1` for `a, b ≥ 2`; with `a = p ^ k`, `b = p ^ (n - k)` this gives `(p - 1) F < p ^ n - 1`. -/
theorem window_gap (p k n : ℕ) (hp : 2 ≤ p) (hk : 1 ≤ k) (hkn : k < n) :
    (p ^ k - 1) * (p ^ (n - k) - 1) < p ^ n - 1 := by
  have ha : 2 ≤ p ^ k := le_trans hp (Nat.le_self_pow (by omega) p)
  have hb : 2 ≤ p ^ (n - k) := le_trans hp (Nat.le_self_pow (by omega) p)
  have hn : p ^ n = p ^ k * p ^ (n - k) := by rw [← pow_add]; congr 1; omega
  obtain ⟨a, ha'⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨b, hb'⟩ := Nat.exists_eq_add_of_le hb
  rw [hn, ha', hb']
  have e1 : 2 + a - 1 = a + 1 := by omega
  have e2 : 2 + b - 1 = b + 1 := by omega
  rw [e1, e2]
  have e3 : (2 + a) * (2 + b) = a * b + 2 * a + 2 * b + 4 := by ring
  have e4 : (a + 1) * (b + 1) = a * b + a + b + 1 := by ring
  rw [e3, e4]
  omega

/-- A term whose absolute value exceeds the sum of the absolute values of the others is not cancelled by them. -/
theorem dominant_sum_ne_zero {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {ι : Type*}
    (s : Finset ι) (f : ι → K) (a : K) (h : ∑ i ∈ s, |f i| < |a|) : a + ∑ i ∈ s, f i ≠ 0 := by
  intro h0
  have ha : a = -∑ i ∈ s, f i := eq_neg_of_add_eq_zero_left h0
  have h1 : |a| ≤ ∑ i ∈ s, |f i| := by
    rw [ha, abs_neg]
    exact Finset.abs_sum_le_sum_abs _ _
  exact absurd h (not_lt.mpr h1)

/-- Outside the Krylov family. For `M = diag(8, 4, 2, 1)`, the sketch `S` with the rows `(1, 1, 0, 0)` and `(0, 0, 1, 1)` and the
subspace `W` spanned by `(1, 0, 1, 0)` and `(0, 1, 0, 1)`, the window matrix `S * M ^ m * B_W` is singular at every shift `m`:
no window preserves `W`, although the eigenvalues of `M` have pairwise distinct absolute values. -/
theorem general_sketch_no_window (m : ℕ) :
    (!![(1:ℤ), 1, 0, 0; 0, 0, 1, 1] * (Matrix.diagonal (![8, 4, 2, 1] : Fin 4 → ℤ)) ^ m *
      !![(1:ℤ), 0; 0, 1; 1, 0; 0, 1]).det = 0 := by
  have h : (8:ℤ) ^ m = 4 ^ m * 2 ^ m := by rw [← mul_pow]; norm_num
  rw [Matrix.diagonal_pow, Matrix.det_fin_two]
  simp [Matrix.mul_apply, Fin.sum_univ_four, Matrix.vecMul_diagonal, Pi.pow_apply, h]

end Aard
