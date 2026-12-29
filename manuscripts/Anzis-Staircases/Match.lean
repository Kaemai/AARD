import Observe
noncomputable section
open scoped Classical
open Fintype
namespace Anzis
variable {K : Type} [Field K] {k : ℕ}
variable (T : Aug K k →ₗ[K] Aug K k) (B : Finset (Fin k))

theorem first (x y : Tape K k) (h : ∀ j, (y j).2 = (x j).2) :
    row T B y 0 = observeRow (filled T B x) 0 := by
  rw [row,observeRow]
  apply LinearMap.ext
  intro v
  let s := LinearMap.snd K (E K k) K
  change s (filled T B y (v,0)) = s (filled T B x (v,0))
  simp only [filled, LinearMap.add_apply,LinearMap.sum_apply, map_add,map_sum,
    LinearMap.smulRight_apply,map_smul]
  change _ + ∑ j ∈ B, col K j (v,0) • (y j).2 = _ + ∑ j ∈ B, col K j (v,0) • (x j).2
  simp_rw [h]

theorem step (x y : Tape K k) {n : ℕ} (hn : n < k)
    (ih : row T B y n = observeRow (filled T B x) n)
    (h : ∀ j, (y j).1 ⟨n,hn⟩ = observeRow (filled T B x) n (x j).1) :
    row T B y (n+1) = observeRow (filled T B x) (n+1) := by
  rw [row,observeRow,ih]
  apply LinearMap.ext
  intro v
  let s := LinearMap.fst K (E K k) K
  let f := observeRow (filled T B x) n
  change (f (s (T (v,0))) + _) = f (s (filled T B x (v,0)))
  unfold filled
  rw [LinearMap.add_apply,LinearMap.sum_apply,LinearMap.sum_apply,map_add,map_sum,map_add,map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [LinearMap.smulRight_apply,LinearMap.smulRight_apply,dif_pos hn,h,map_smul,map_smul]
  rfl

def transform (x : Tape K k) : Tape K k :=
  fun j => (observe (filled T B x) (x j).1,(x j).2)

theorem forward (x : Tape K k) :
    hankel T B (transform T B x) = observe (filled T B x) := by
  have aux (n : ℕ) (hn : n < k) :
      row T B (transform T B x) n = observeRow (filled T B x) n := by
    induction n with
    | zero => exact first T B x _ (fun _ => rfl)
    | succ n ih =>
      have h0 := Nat.lt_of_succ_lt hn
      exact step T B x _ h0 (ih h0) (fun _ => rfl)
  exact LinearMap.ext fun v => funext fun i => LinearMap.congr_fun (aux i.val i.isLt) v

theorem backward (x y : Tape K k)
    (h₁ : ∀ j, hankel T B y (x j).1 = (y j).1)
    (h₂ : ∀ j, (y j).2 = (x j).2) :
    hankel T B y = observe (filled T B x) := by
  have aux (n : ℕ) (hn : n < k) :
      row T B y n = observeRow (filled T B x) n := by
    induction n with
    | zero => exact first T B x _ h₂
    | succ n ih =>
      have h0 := Nat.lt_of_succ_lt hn
      apply step T B x _ h0 (ih h0)
      intro j
      rw [← h₁, ← ih h0]
      rfl
  exact LinearMap.ext fun v => funext fun i => LinearMap.congr_fun (aux i.val i.isLt) v

theorem matching [Fintype K] :
    card {y : Tape K k // Function.Injective (hankel T B y)} =
      card {x : Tape K k // ¬Bad (domainOf K (∅ : Finset (Fin k))) (filled T B x)} := by
  let f : {x : Tape K k // ¬Bad (domainOf K (∅ : Finset (Fin k))) (filled T B x)} →
      {y : Tape K k // Function.Injective (hankel T B y)} :=
    fun x => ⟨transform T B x.val,by rw [forward,injective_iff]; exact x.property⟩
  symm
  apply card_congr
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro x y he
    have eq : transform T B x.val = transform T B y.val := congrArg Subtype.val he
    have eo : observe (filled T B y.val) = observe (filled T B x.val) := by
      rw [← forward,← forward,eq]
    apply Subtype.ext
    funext j
    have he' := congrFun eq j
    apply Prod.ext
    · apply (injective_iff _).mpr x.property
      rw [← eo]
      have hh := congrArg Prod.fst he'
      change observe (filled T B x.val) _ = observe (filled T B y.val) _ at hh
      rw [← eo] at hh
      exact hh
    · have hh := congrArg Prod.snd he'
      exact hh
  · intro y
    have surj := LinearMap.injective_iff_surjective.mp y.property
    choose inv hi using surj
    let x : Tape K k := fun j => (inv (y.val j).1,(y.val j).2)
    have eq := backward T B x y.val (fun j => hi _) (fun _ => rfl)
    refine ⟨⟨x, by rw [← injective_iff,← eq]; exact y.property⟩, ?_⟩
    apply Subtype.ext
    change transform T B x = y.val
    funext j
    unfold transform
    rw [← eq]
    exact Prod.ext (hi _) rfl
end Anzis
