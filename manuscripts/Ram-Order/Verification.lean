import Statement
import Mathlib.Data.Nat.Init

namespace RestrictionOrder

private theorem localStep (t u a b r s R S : Nat)
    (ua : u ≤ a) (ub : u ≤ b)
    (hr : min a t ≤ r ∧ r ≤ t) (hs : min b t ≤ s ∧ s ≤ t)
    (hr' : R ≤ r ∨ (r = t ∧ R = t+1))
    (hs' : S ≤ s ∨ (s = t ∧ S = t+1)) :
    let x := max (min u t) (r+s-t)
    let X := max (min u (t+1)) (R+S-(t+1))
    (X ≤ x ∨ (x = t ∧ X = t+1)) ∧
    (R+S-X ≤ r+s-x ∨ (r+s-x = t ∧ R+S-X = t+1)) := by
  dsimp
  by_cases h : r = t ∧ s = t
  · omega
  · have : u ≤ t := by omega
    have : R+S ≤ r+s+1 := by omega
    by_cases h' : r+s ≥ t+u
    · omega
    · have : R ≤ r ∧ S ≤ s := by omega
      omega

theorem replacePair : LocalReplacement := by
  intro a b u v r s D ua ub sum hr hs hD hE
  obtain ⟨N, hn⟩ := hr.tail
  obtain ⟨M, hm⟩ := hs.tail
  have tail : ∀ t, N+M+a+b ≤ t → small u r s t = u ∧ large u r s t = v := by
    intro t ht
    unfold large small
    rw [hn t (by omega), hm t (by omega)]
    omega
  have steps := fun t => localStep t u a b (r t) (s t) (r (t+1)) (s (t+1))
    ua ub (hr.bounds t) (hs.bounds t) (hr.step t) (hs.step t)
  refine ⟨⟨?_, ?_, ?_, fun t => (steps t).1, ⟨N+M+a+b, fun t h => (tail t h).1⟩⟩,
          ⟨?_, ?_, ?_, fun t => (steps t).2, ⟨N+M+a+b, fun t h => (tail t h).2⟩⟩, ?_, ?_⟩
  · simp [small, hr.zero, hs.zero]
  · simp [small, hr.first, hs.first]
  · intro t
    have := hr.bounds t
    have := hs.bounds t
    unfold small
    omega
  · simp [large, small, hr.zero, hs.zero]
  · simp [large, small, hr.first, hs.first]
  · intro t
    have := hr.bounds t
    have := hs.bounds t
    unfold large small
    omega
  · intro t
    have h₁ := hD t
    have h₂ := hE t
    have h₃ := hr.bounds (t+1)
    have h₄ := hs.bounds (t+1)
    dsimp [small] at *
    by_cases hu : u ≤ t
    · omega
    · omega
  · intro t
    have := hr.bounds t
    have := hs.bounds t
    unfold large small
    omega

theorem forcedPrefixes : PrefixLaw := by
  intro d t L P hL hP b adj j hj
  have bounds : ∀ i, i ≤ d → L i ≤ P i := by
    intro i
    induction i with
    | zero => omega
    | succ i ih =>
      intro hi
      have := b i hi
      specialize ih (by omega)
      omega
  have past : ∀ i, i < d → L i < P i → P (i+1) = P i + t := by
    intro i
    induction i with
    | zero => omega
    | succ i ih =>
      intro hi h
      have h₁ := b i (by omega)
      have h₂ := b (i+1) hi
      have h₃ := adj i hi
      have h₄ := bounds i (by omega)
      by_cases he : L i < P i
      · specialize ih (by omega) he
        omega
      · omega
  have suf : ∀ k, j ≤ k → k ≤ d →
      P k ≤ P j + (k-j)*t ∧ (L j < P j → P k = P j + (k-j)*t) := by
    intro k lo
    induction k, lo using Nat.le_induction with
    | base => simp
    | succ k le ih =>
      intro hk
      have h := b k hk
      obtain ⟨upper, eq⟩ := ih (by omega)
      rw [show k+1-j = (k-j)+1 by omega, Nat.succ_mul]
      refine ⟨by omega, ?_⟩
      intro he
      have gap : ∀ i, j ≤ i → i ≤ d → L i < P i := by
        intro i lo
        induction i, lo using Nat.le_induction with
        | base => exact fun _ => he
        | succ i le ih =>
          intro hi
          have := b i hi
          specialize ih (by omega)
          omega
      have := past k hk (gap k le (by omega))
      specialize eq he
      omega
  have := bounds j hj
  have := suf d hj (Nat.le_refl _)
  omega

theorem shelling : ShellingCriterion := by
  intro C V dec earlier F D sub first repair f g h
  obtain ⟨i,hd,hn⟩ : ∃ i ∈ D g, i ∉ F f := by
    by_contra! bad
    exact first f g h (fun _ hx => bad _ hx)
  obtain ⟨k,he,hr⟩ := repair g i hd
  refine ⟨k,he,?_,i,sub g hd,hr⟩
  rw [hr]
  intro j hj
  obtain ⟨hf,hg⟩ := Finset.mem_inter.mp hj
  exact Finset.mem_erase.mpr ⟨fun eq => hn (eq ▸ hf),hg⟩

private theorem singleFlag (D J : Finset ℕ) :
    (∑ I ∈ J.powerset, if D ⊆ J \ I then (-1 : ℤ)^I.card else 0) =
    if D = J then (1 : ℤ) else 0 := by
  by_cases h : D ⊆ J
  · have eq : J.powerset.filter (fun I => D ⊆ J \ I) = (J \ D).powerset := by
      ext I
      rw [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powerset]
      constructor
      · rintro ⟨hi,hd⟩ x hx
        exact Finset.mem_sdiff.mpr ⟨hi hx, fun hy => (Finset.mem_sdiff.mp (hd hy)).2 hx⟩
      · intro hi
        constructor
        · exact fun _ hx => (Finset.mem_sdiff.mp (hi hx)).1
        · exact fun _ hx => Finset.mem_sdiff.mpr ⟨h hx, fun hy => (Finset.mem_sdiff.mp (hi hy)).2 hx⟩
    rw [← Finset.sum_filter, eq, Finset.sum_powerset_neg_one_pow_card]
    have iff : J \ D = ∅ ↔ D = J := by
      rw [Finset.sdiff_eq_empty_iff_subset]
      exact ⟨fun h' => Finset.Subset.antisymm h h', fun e => e ▸ Finset.Subset.refl _⟩
    simp only [iff]
  · have neg : ∀ I : Finset ℕ, ¬ D ⊆ J \ I :=
      fun I hi => h (fun _ hx => (Finset.mem_sdiff.mp (hi hx)).1)
    have ne : D ≠ J := by rintro rfl; exact h (Finset.Subset.refl _)
    simp [neg,ne]

theorem flagNumbers : FlagInversion := by
  intro C fin D J
  simp_rw [Finset.mul_sum, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun g _ => singleFlag (D g) J

theorem main : ChainLaws := ⟨replacePair, forcedPrefixes, shelling, flagNumbers⟩
#print axioms main
end RestrictionOrder
