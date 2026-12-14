/-
The linear bound for two-sided rank preservation (Theorem 8 (ii)), and exact separation for a
matrix whose characteristic polynomial is a power of an irreducible polynomial (Proposition 12,
item 1).
-/
import OrbitSketch.TwoSided

open Matrix Module Polynomial

namespace OrbitSketch

/-- The leading block of order `k` of the two-sided matrix of order `r` is the two-sided matrix of
order `k`.  In particular the leading principal minors of `O_n(Z, s) A O_n(Z', s')ᵀ` are the
determinants `det (twoSided (k := k) Z A Z' s s')`. -/
theorem twoSided_submatrix_castLE {F : Type*} [CommRing F] {n k r : ℕ} (h : k ≤ r)
    (Z A Z' : Matrix (Fin n) (Fin n) F) (s s' : Fin n → F) :
    (twoSided (k := r) Z A Z' s s').submatrix (Fin.castLE h) (Fin.castLE h)
      = twoSided (k := k) Z A Z' s s' := by
  ext i j
  simp only [Matrix.submatrix_apply, twoSided_apply, Fin.val_castLE]

/-- A union bound for counting: the elements satisfying one of finitely many conditions. -/
theorem card_exists_le_sum {α ι : Type*} [Finite α] [Fintype ι] (P : ι → α → Prop) :
    Nat.card {a // ∃ i, P i a} ≤ ∑ i, Nat.card {a // P i a} := by
  classical
  have := Fintype.ofFinite α
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  calc (Finset.univ.filter fun a => ∃ i, P i a).card
      ≤ (Finset.univ.biUnion fun i => Finset.univ.filter fun a => P i a).card := by
        apply Finset.card_le_card
        intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        obtain ⟨i, hi⟩ := ha
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, by simp [hi]⟩
    _ ≤ ∑ i, (Finset.univ.filter fun a => P i a).card := Finset.card_biUnion_le

variable {F : Type*} [Field F] [Finite F] {n : ℕ}

/-- **The linear bound (Theorem 8 (ii)).**  Suppose that no irreducible factor of the characteristic
polynomial of `Z` or of `Z'` has degree below `r`, and that `A` has rank at least `r`.  Among the
`q^n * q^n` pairs of seeds, the pairs for which some leading minor of order `1, ..., r` of
`O_n(Z, s) A O_n(Z', s')ᵀ` vanishes number at most `2 r q^n q^n / (q - 1)`.  In other words all of
these minors are nonzero with probability at least `1 - 2r/(q - 1)`. -/
theorem linear_bound_charpoly (Z Z' A : Matrix (Fin n) (Fin n) F) {r : ℕ}
    (hfac : ∀ z : F[X], Irreducible z → z ∣ Z.charpoly → r ≤ z.natDegree)
    (hfac' : ∀ z : F[X], Irreducible z → z ∣ Z'.charpoly → r ≤ z.natDegree)
    (hA : r ≤ A.rank) :
    (Nat.card F - 1) * Nat.card {p : (Fin n → F) × (Fin n → F) //
        ∃ k : Fin r, (twoSided (k := (k : ℕ) + 1) Z A Z' p.1 p.2).det = 0}
      ≤ 2 * r * (Nat.card F ^ n * Nat.card F ^ n) := by
  have hrn : r ≤ n := by
    have h := Matrix.rank_le_width A
    omega
  have hq : 0 < Nat.card F := Nat.card_pos
  -- the bound for one order
  have hone : ∀ k : Fin r, (Nat.card F - 1) * Nat.card {p : (Fin n → F) × (Fin n → F) //
      (twoSided (k := (k : ℕ) + 1) Z A Z' p.1 p.2).det = 0}
        ≤ 2 * (Nat.card F ^ n * Nat.card F ^ n) := by
    intro k
    have hk : (k : ℕ) + 1 ≤ r := k.2
    have h := two_sided_bound_charpoly (k := (k : ℕ) + 1) Z Z' A
      (fun z hz hd => le_trans hk (hfac z hz hd)) (fun z hz hd => le_trans hk (hfac' z hz hd))
      (le_trans hk hA)
    refine le_trans h ?_
    have hpow : (Nat.card F ^ ((k : ℕ) + 1) - 1) * Nat.card F ^ (n - ((k : ℕ) + 1))
        ≤ Nat.card F ^ n := by
      calc (Nat.card F ^ ((k : ℕ) + 1) - 1) * Nat.card F ^ (n - ((k : ℕ) + 1))
          ≤ Nat.card F ^ ((k : ℕ) + 1) * Nat.card F ^ (n - ((k : ℕ) + 1)) :=
            Nat.mul_le_mul_right _ (Nat.sub_le _ _)
        _ = Nat.card F ^ n := by
            rw [← pow_add]
            congr 1
            omega
    exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hpow)
  calc (Nat.card F - 1) * Nat.card {p : (Fin n → F) × (Fin n → F) //
        ∃ k : Fin r, (twoSided (k := (k : ℕ) + 1) Z A Z' p.1 p.2).det = 0}
      ≤ (Nat.card F - 1) * ∑ k : Fin r, Nat.card {p : (Fin n → F) × (Fin n → F) //
          (twoSided (k := (k : ℕ) + 1) Z A Z' p.1 p.2).det = 0} :=
        Nat.mul_le_mul_left _ (card_exists_le_sum _)
    _ = ∑ k : Fin r, (Nat.card F - 1) * Nat.card {p : (Fin n → F) × (Fin n → F) //
          (twoSided (k := (k : ℕ) + 1) Z A Z' p.1 p.2).det = 0} := Finset.mul_sum _ _ _
    _ ≤ ∑ _k : Fin r, 2 * (Nat.card F ^ n * Nat.card F ^ n) :=
        Finset.sum_le_sum fun k _ => hone k
    _ = 2 * r * (Nat.card F ^ n * Nat.card F ^ n) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        ring

/-- **Exact separation with repeated blocks (Proposition 12, item 1).**  If the characteristic
polynomial of `Z` is a power of an irreducible polynomial `p`, then with at most `deg p` rows
every nonzero input has exactly `q^(n-m)` colliding seeds among the `q^n`. -/
theorem exact_separation_of_charpoly_eq_pow {m c : ℕ} (Z : Matrix (Fin n) (Fin n) F) (p : F[X])
    (hp : Irreducible p) (hchar : Z.charpoly = p ^ c) (hm : m ≤ p.natDegree) (x : Fin n → F)
    (hx : x ≠ 0) :
    Nat.card {s : Fin n → F // ∀ j : Fin m, ((Z ^ (j : ℕ)) *ᵥ x) ⬝ᵥ s = 0}
      = Nat.card F ^ (n - m) := by
  refine exact_separation_charpoly Z (fun z hz hd => ?_) x hx
  rw [hchar] at hd
  have h1 : z ∣ p := hz.prime.dvd_of_dvd_pow hd
  have h2 : p ∣ z := (hz.associated_of_dvd hp h1).symm.dvd
  exact le_trans hm (Polynomial.natDegree_le_of_dvd h2 hz.ne_zero)

end OrbitSketch
