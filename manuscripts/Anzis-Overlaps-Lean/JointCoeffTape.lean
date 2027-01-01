import JointCoeff
import JointWindows
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Prod

/-!
# From the original tape to the three normalized residue classes

Every length-(4r-1) tape corresponds to its r-1 divisor digits and three
independent length-r lists. Division by the unit series is carried out on
power series, followed by truncation. All fiber counts use finite objects.
-/

noncomputable section
namespace Anzis.Joint
open PowerSeries

variable {K : Type*} [Field K] {r : ℕ}

abbrev ResidueLists (K : Type*) (r : ℕ) :=
  (Fin r → K) × (Fin r → K) × (Fin r → K)

def residueSplit (r : ℕ) (x : Fin (4*r-1) → K) : (Fin (r-1) → K) × ResidueLists K r :=
  (fun i => tape x (4*i.val+4), fun i => tape x (4*i.val+1),
    fun i => tape x (4*i.val+2), fun i => tape x (4*i.val+3))

theorem residueSplit_injective (r : ℕ) :
    Function.Injective (residueSplit (K := K) r) := by
  intro x y h
  obtain ⟨hD,hA,hB,hC⟩ := by
    simpa only [residueSplit, Prod.mk.injEq] using h
  funext i
  have eq (n : ℕ) (he : n = i.val+1) (hxy : tape x n = tape y n) : x i = y i := by
    subst n
    simpa [tape,i.isLt] using hxy
  by_cases h0 : i.val % 4 = 0
  · exact eq (4*(i.val/4)+1) (by omega) (congrFun hA ⟨i.val/4,by omega⟩)
  by_cases h1 : i.val % 4 = 1
  · exact eq (4*(i.val/4)+2) (by omega) (congrFun hB ⟨i.val/4,by omega⟩)
  by_cases h2 : i.val % 4 = 2
  · exact eq (4*(i.val/4)+3) (by omega) (congrFun hC ⟨i.val/4,by omega⟩)
  · exact eq (4*(i.val/4)+4) (by omega) (congrFun hD ⟨i.val/4,by omega⟩)

/-- Append zero coefficients outside a finite list. -/
def jetSeries (x : Fin r → K) : PowerSeries K :=
  mk fun i => if h : i < r then x ⟨i,h⟩ else 0

def jetProduct (f : PowerSeries K) (x : Fin r → K) : Fin r → K :=
  fun i => coeff K i.val (f * jetSeries x)

theorem jetProduct_spec (f : PowerSeries K) (x : Fin r → K) :
    (X : PowerSeries K)^r ∣ jetSeries (jetProduct f x) - f * jetSeries x := by
  apply X_pow_dvd_iff.mpr
  intro m hm
  simp [jetSeries, coeff_mk, hm, jetProduct]

theorem jetProduct_inv (f g : PowerSeries K) (h : f*g = 1) (x : Fin r → K) :
    jetProduct f (jetProduct g x) = x := by
  have hd := dvd_mul_of_dvd_right (jetProduct_spec g x) f
  rw [mul_sub, ← mul_assoc f g, h, one_mul, X_pow_dvd_iff] at hd
  funext i
  have hh := sub_eq_zero.mp (show
    coeff K i.val (f * jetSeries (jetProduct g x)) - coeff K i.val (jetSeries x) = 0 by
      rw [← map_sub]
      exact hd _ i.isLt)
  exact hh.trans (by simp [jetSeries, coeff_mk, i.isLt])

/-- Divide by a fixed unit series and truncate at length r. -/
def jetDivision (r : ℕ) (d : PowerSeries K) (hd : constantCoeff K d ≠ 0) :
    (Fin r → K) ≃ (Fin r → K) where
  toFun := jetProduct d⁻¹
  invFun := jetProduct d
  left_inv := jetProduct_inv d d⁻¹ (PowerSeries.mul_inv_cancel d hd)
  right_inv := jetProduct_inv d⁻¹ d (PowerSeries.inv_mul_cancel d hd)

/-- Conditional on fixed divisor digits, this is the change of
coordinates on the other three classes in Section 3. -/
def residueNormalize (d : Fin (r-1) → K) : ResidueLists K r ≃ ResidueLists K r :=
  let e := jetDivision r (1 + X * jetSeries d) (by simp)
  e.prodCongr (e.prodCongr e)

variable [Fintype K]

theorem residueSplit_bijective (r : ℕ) :
    Function.Bijective (residueSplit (K := K) r) := by
  classical
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨residueSplit_injective r, ?_⟩
  simp only [ResidueLists, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← pow_add]
  congr 1
  omega

/-- The original finite experiment and its fully normalized coordinates. -/
def normalizedTapeEquiv (K : Type*) [Field K] [Fintype K] (r : ℕ) :
    (Fin (4*r-1) → K) ≃ (Fin (r-1) → K) × ResidueLists K r :=
  (Equiv.ofBijective _ (residueSplit_bijective r)).trans
    (Equiv.prodShear (Equiv.refl _) residueNormalize)

/-- Every fixed normalized triple occurs exactly q^(r-1) times in the
original experiment. -/
theorem normalizedTape_count (r : ℕ) (u : ResidueLists K r) :
    Nat.card {x : Fin (4*r-1) → K // (normalizedTapeEquiv K r x).2 = u} =
      (Fintype.card K)^(r-1) := by
  let e := normalizedTapeEquiv K r
  let iso : {x : Fin (4*r-1) → K // (e x).2 = u} ≃ (Fin (r-1) → K) := {
    toFun := fun x => (e x.val).1
    invFun := fun d => ⟨e.symm (d,u), by simp⟩
    left_inv := by
      rintro ⟨x,hx⟩
      apply Subtype.ext
      change e.symm ((e x).1,u) = x
      rw [← hx]
      exact e.symm_apply_apply x
    right_inv := fun d => by simp }
  rw [Nat.card_congr iso, Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin]

end Anzis.Joint
