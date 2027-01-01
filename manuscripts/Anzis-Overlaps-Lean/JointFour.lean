import JointCases
import JointWindows
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
Width four with two free digits. A direct injection of independent
invertible two-by-two matrices with three extra field coordinates
gives the bound B₂ without the state recursion.
-/

namespace Anzis.Joint

open Matrix
open scoped Classical

noncomputable section
variable {K : Type*} [Field K]

private def offset (a b c : K) : K := c * (c + a^3 - 2*a*b)

private def pack (a b d c u v w : K) : Fin 7 → K :=
  let e := v + (d-c*a)*a + c*b
  ![a,b,c,d,e,u + (d-c*a)*b + c*c,w + (e-d*a)*b + d*c]

private def unpack (x : Fin 7 → K) : K × K × K × K × K × K × K :=
  (x 0, x 1, x 3, x 2, x 5 - ((x 3 - x 2*x 0)*x 1 + x 2*x 2),
    x 4 - ((x 3 - x 2*x 0)*x 0 + x 2*x 1),
    x 6 - ((x 4 - x 3*x 0)*x 1 + x 3*x 2))

private theorem unpack_pack (a b d c u v w : K) :
    unpack (pack a b d c u v w) = (a,b,d,c,u,v,w) := by
  simp [unpack, pack, add_assoc]

set_option maxHeartbeats 800000 in
private theorem det_raw (a b c d e f g : K) :
    (windows 4 2 ![a,b,c,d,e,f,g]).det =
    (f-(d-c*a)*b-c*c)*(f-(e-d*a)*a-d*b) - (e-(d-c*a)*a-c*b)*(g-(e-d*a)*b-d*c) := by
  have h : windows 4 2 ![a,b,c,d,e,f,g] = !![b,a,1,0;c,b,a,1;f,e,d,c;g,f,e,d] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [h, det_succ_row_zero]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply]
  change (-1 : K)^0 * b * (b*d*d-b*c*e-a*e*d+a*c*f+1*e*e-1*d*f) +
    ((-1 : K)^1 * a * (c*d*d-c*c*e-a*f*d+a*c*g+1*f*e-1*d*g) +
    ((-1 : K)^2 * 1 * (c*e*d-c*c*f-b*f*d+b*c*g+1*f*f-1*e*g) +
    (-1 : K)^3 * 0 * (c*e*e-c*d*f-b*f*e+b*d*g+a*f*f-a*e*g))) = _
  ring

private theorem det_pack (a b d c u v w : K) :
    (windows 4 2 (pack a b d c u v w)).det = u*(u-a*v+offset a b c)-v*w := by
  unfold pack
  rw [det_raw]
  unfold offset
  ring

/-- Preserve the determinant when the off-diagonal entry is nonzero
by adjusting the lower left entry. For a triangular input, reserve c=0
for the one exceptional diagonal value at each D. -/
private def encode (a b d A B C D : K) : Fin 7 → K :=
  if B = 0 then
    if A + offset a b D = 0 then pack a b d 0 D 0 C else pack a b d D A 0 C
  else pack a b d D A B (C + A * (A-a*B+offset a b D-D) / B)

private def decode (x : Fin 7 → K) : K × K × K × K × K × K × K :=
  let (a,b,d,c,u,v,w) := unpack x
  if v = 0 then
    if c = 0 then (a,b,d,-offset a b u,0,w,u) else (a,b,d,u,0,w,c)
  else (a,b,d,u,v,w-u*(u-a*v+offset a b c-c)/v,c)

private theorem decode_encode (a b d A B C D : K) (h : A*D-B*C ≠ 0) :
    decode (encode a b d A B C D) = (a,b,d,A,B,C,D) := by
  by_cases hb : B = 0
  · subst B
    have hd : D ≠ 0 := by intro hd; simp [hd] at h
    by_cases ha : A + offset a b D = 0
    · have he : -offset a b D = A := (eq_neg_of_add_eq_zero_left ha).symm
      simp [decode, encode, ha, unpack_pack, he]
    · simp [decode, encode, ha, unpack_pack, hd]
  · simp [decode, encode, hb, unpack_pack]

private theorem success_encode (a b d A B C D : K) (h : A*D-B*C ≠ 0) :
    (windows 4 2 (encode a b d A B C D)).det ≠ 0 := by
  by_cases hb : B = 0
  · subst B
    have hd : D ≠ 0 := by intro hd; simp [hd] at h
    have hu : A ≠ 0 := by intro hu; simp [hu] at h
    by_cases ha : A + offset a b D = 0
    · rw [encode, if_pos rfl, if_pos ha, det_pack]
      simp [offset, hd]
    · rw [encode, if_pos rfl, if_neg ha, det_pack]
      simp [hu, ha]
  · rw [encode, if_neg hb, det_pack, mul_add B, mul_div_cancel₀ _ hb]
    convert h using 1
    ring

private def sendTape (x : GL (Fin 2) K × K × K × K) :
    {x : Fin 7 → K // (windows 4 2 x).det ≠ 0} :=
  let (M,a,b,d) := x
  let h : M.val 0 0 * M.val 1 1 - M.val 0 1 * M.val 1 0 ≠ 0 := by
    rw [← Matrix.det_fin_two]
    exact ((isUnit_iff_isUnit_det _).mp M.isUnit).ne_zero
  ⟨_,success_encode a b d _ _ _ _ h⟩

private theorem send_injective : Function.Injective (sendTape (K := K)) := by
  rintro ⟨M,a,b,d⟩ ⟨N,e,f,g⟩ h
  have hM := ((isUnit_iff_isUnit_det _).mp M.isUnit).ne_zero
  have hN := ((isUnit_iff_isUnit_det _).mp N.isUnit).ne_zero
  rw [Matrix.det_fin_two] at hM hN
  have key := congrArg (fun t => decode t.val) h
  simp only [sendTape, decode_encode a b d _ _ _ _ hM, decode_encode e f g _ _ _ _ hN,
      Prod.mk.injEq] at key
  obtain ⟨rfl,rfl,rfl,h00,h01,h10,h11⟩ := key
  have hMN : M = N := Units.ext (by
    ext i j
    fin_cases i <;> fin_cases j <;> assumption)
  rw [hMN]

/-- There are at least q³ times as many successful width-four tapes as elements of GL₂. -/
theorem four_two_count (K : Type*) [Field K] [Fintype K] :
    ((Fintype.card K)^2 - 1) * ((Fintype.card K)^2 - Fintype.card K) *
      (Fintype.card K * (Fintype.card K * Fintype.card K)) ≤
      Nat.card {x : Fin 7 → K // (windows 4 2 x).det ≠ 0} := by
  have h := Nat.card_le_card_of_injective _ (send_injective (K := K))
  rw [Nat.card_prod, Nat.card_prod, Nat.card_prod, Matrix.card_GL_field,
    Fin.prod_univ_two, Nat.card_eq_fintype_card] at h
  simpa using h

/-- A stronger comparison than B₄. The injection gives at least the
width-three probability on the same field. -/
theorem four_two_bound (K : Type*) [Field K] [Fintype K] :
    B (Fintype.card K) 2 ≤ prob K 4 2 7 := by
  have h :
      Nat.card {x : Fin 6 → K // (windows 3 2 x).det ≠ 0} * Fintype.card K ≤
      Nat.card {x : Fin 7 → K // (windows 4 2 x).det ≠ 0} := by
    rw [three_count]
    simpa only [mul_assoc] using four_two_count K
  rw [← three_exact K]
  unfold prob
  have hq : (0 : ℚ) < Fintype.card K := by positivity
  rw [show (7 : ℕ) = 6+1 by rfl, pow_succ _ 6, div_mul_eq_div_div_swap]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [le_div_iff₀ hq]
  exact_mod_cast h

/-- The strict comparison in Theorem 1(i) at width four. -/
theorem four_two_strict (K : Type*) [Field K] [Fintype K] :
    B (Fintype.card K) 4 < prob K 4 2 7 := by
  have hq : (1 : ℚ) < Fintype.card K := by exact_mod_cast Fintype.one_lt_card (α := K)
  exact lt_of_lt_of_le (lt_trans (B_step _ hq 3) (B_step _ hq 2)) (four_two_bound K)

end
end Anzis.Joint
