import JointSixBase
import JointCases

/-!
# Width six on the original eleven coefficients

Permute the two prescribed pivot columns to the front. A lower block
triangular matrix implements the clearing. Its determinant and that of
the two by two pivot block equal one. After a triangular change of tape
coordinates, the remaining four by four block is exactly sixMat.
-/

noncomputable section
namespace Anzis.Joint

open Matrix Finset
open scoped Classical
variable {K : Type*} [Field K]

private abbrev SixIndex := Fin 2 ⊕ Fin 4
private def sixRows : SixIndex ≃ Fin 6 := finSumFinEquiv

private def sixCols : SixIndex ≃ Fin 6 :=
  sixRows.trans (show Fin 6 ≃ Fin 6 from
    { toFun := ![2,3,0,1,4,5]
      invFun := ![2,3,0,1,4,5]
      left_inv := by intro i; fin_cases i <;> rfl
      right_inv := by intro i; fin_cases i <;> rfl })

private def sixA (a : K) := !![(1:K),0; a,1]
private def sixB (a b c : K) := !![b,a,0,0; c,b,0,0]
private def sixC (d c e h g i : K) := !![d,c; e,d; h,g; i,h]
private def sixD (a b c e f g i j l : K) := !![f,e,b,a; g,f,c,b; j,i,f,e; l,j,g,f]
private def sixP (a c d e g h i : K) := !![d-c*a,c; e-d*a,d; h-g*a,g; i-h*a,h]

set_option maxRecDepth 4096 in
private theorem sixBlocks (a b c d e f g h i j l : K) :
    (windows 6 2 ![a,b,c,d,e,f,g,h,i,j,l]).submatrix sixRows sixCols =
      fromBlocks (sixA a) (sixB a b c) (sixC d c e h g i) (sixD a b c e f g i j l) := by
  ext r z
  rcases r with r|r <;> rcases z with z|z <;> fin_cases r <;> fin_cases z <;> rfl

private theorem sixPA (a c d e g h i : K) :
    sixP a c d e g h i * sixA a = sixC d c e h g i := by
  ext r z
  rw [Matrix.mul_apply,Fin.sum_univ_two]
  fin_cases r <;> fin_cases z <;> simp [sixP,sixA,sixC]

private theorem sixReduce (A : Matrix (Fin 2) (Fin 2) K)
    (B : Matrix (Fin 2) (Fin 4) K) (P : Matrix (Fin 4) (Fin 2) K)
    (D : Matrix (Fin 4) (Fin 4) K) (ha : A.det = 1) :
    (fromBlocks A B (P*A) D).det = (D-P*B).det := by
  have fact :
      fromBlocks A B (P*A) D =
        (fromBlocks 1 0 P 1) * (fromBlocks A B 0 (D-P*B)) := by
    rw [fromBlocks_multiply]
    simp
  rw [fact, Matrix.det_mul, det_fromBlocks_zero₁₂, det_fromBlocks_zero₂₁, ha,
    Matrix.det_one, Matrix.det_one, one_mul, one_mul, one_mul]

private theorem sixRaw (a b c d e f g h i j l : K) :
    (windows 6 2 ![a,b,c,d,e,f,g,h,i,j,l]).det ≠ 0 ↔
      (sixD a b c e f g i j l - sixP a c d e g h i * sixB a b c).det ≠ 0 := by
  have ha : (sixA a).det = 1 := by simp [sixA, det_fin_two]
  rw [← isUnit_iff_ne_zero, ← isUnit_iff_isUnit_det,
      ← isUnit_submatrix_equiv sixRows sixCols, sixBlocks, ← sixPA,
      isUnit_iff_isUnit_det, sixReduce _ _ _ _ ha, isUnit_iff_ne_zero]

private abbrev SixDigits (K : Type*) := K × K × K × K × K × K × K × K × K × K × K

private def sixPack (h d a b c v u w i j l : K) : Fin 11 → K :=
  let e := v+(d-c*a)*a+c*b
  let f := u+(d-c*a)*b+c*c
  let g := w+(e-d*a)*b+d*c
  let I := i+(h-g*a)*a+g*b
  let J := j+(h-g*a)*b+g*c
  let L := l+(I-h*a)*b+h*c
  ![a,b,c,d,e,f,g,h,I,J,L]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem sixPacked (h d a b c v u w i j l : K) :
    (windows 6 2 (sixPack h d a b c v u w i j l)).det ≠ 0 ↔
      (sixMat a b c d v u w i j l).det ≠ 0 := by
  unfold sixPack
  rw [sixRaw]
  suffices
      (let e := v+(d-c*a)*a+c*b
       let f := u+(d-c*a)*b+c*c
       let g := w+(e-d*a)*b+d*c
       let I := i+(h-g*a)*a+g*b
       let J := j+(h-g*a)*b+g*c
       let L := l+(I-h*a)*b+h*c
       sixD a b c e f g I J L - sixP a c d e g h I * sixB a b c =
         sixMat a b c d v u w i j l) by rw [this]
  ext r z
  simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases r <;> fin_cases z <;> simp [sixD,sixP,sixB,sixMat,sixH] <;> ring

set_option maxRecDepth 4096 in
private def sixChart (K : Type*) [Field K] : SixDigits K ≃ (Fin 11 → K) where
  toFun := fun ⟨h,d,a,b,c,v,u,w,i,j,l⟩ => sixPack h d a b c v u w i j l
  invFun x := (x 7, x 3, x 0, x 1, x 2,
    x 4 - x 2*x 1 - (x 3-x 2*x 0)*x 0,
    x 5 - x 2*x 2 - (x 3-x 2*x 0)*x 1,
    x 6 - x 3*x 2 - (x 4-x 3*x 0)*x 1,
    x 8 - x 6*x 1 - (x 7-x 6*x 0)*x 0,
    x 9 - x 6*x 2 - (x 7-x 6*x 0)*x 1,
    x 10 - x 7*x 2 - (x 8-x 7*x 0)*x 1)
  left_inv := by
    rintro ⟨h,d,a,b,c,v,u,w,i,j,l⟩
    simp [sixPack]
  right_inv x := by
    funext i
    fin_cases i <;> simp [sixPack]

private def sixTapeHit (x : Fin 11 → K) : ℚ := sixHit (windows 6 2 x).det

private theorem sixChart_apply (h d a b c v u w i j l : K) :
    sixChart K (h,d,a,b,c,v,u,w,i,j,l) = sixPack h d a b c v u w i j l := rfl

private theorem sixTapeHit_apply (h d a b c v u w i j l : K) :
    sixTapeHit (sixChart K (h,d,a,b,c,v,u,w,i,j,l)) =
      sixHit (sixMat a b c d v u w i j l).det := by
  rw [sixChart_apply, sixTapeHit]
  have he := not_iff_not.mp (sixPacked h d a b c v u w i j l)
  simp only [sixHit,he]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
/-- The six-row probability in terms of the reduced counts. The unused
coordinate h gives the single factor q outside the sums. -/
theorem six_sum (K : Type*) [Field K] [Fintype K] :
    prob K 6 2 11 =
      ((∑ d : K, ∑ a : K, ∑ b : K, ∑ c : K, sixCount a b c d) *
        (Fintype.card K : ℚ)) / (Fintype.card K : ℚ)^11 := by
  unfold prob
  have f (x : Fin 11 → K) :
      (if (windows 6 2 x).det ≠ 0 then (1 : ℚ) else 0) = sixTapeHit x := by
    simp [sixTapeHit, sixHit,ite_not]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← sum_boole]
  simp only [f]
  rw [← Equiv.sum_comp (sixChart K) sixTapeHit]
  simp only [SixDigits, Fintype.sum_prod_type]
  simp only [sixTapeHit_apply, sum_const, card_univ, nsmul_eq_mul]
  rw [mul_comm (Fintype.card K : ℚ)]
  rfl

end Anzis.Joint
