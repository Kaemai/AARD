import WeightedPositive
import Separated

/-!
# Wide arrays with a prescribed prefix

Section 6, first case. We keep the probability on the original tape, then
shorten the tape at each insertion. No separation is assumed in the core.
-/

noncomputable section
open scoped Classical
open Finset
namespace Anzis.Weighted

variable {K : Type} [Field K] [Fintype K] {m n : ℕ}

/-- A longer tape gives the same uniform distribution on every initial segment. -/
private theorem trunc_avg (h : m ≤ n) (f : Tape K m → ℚ) :
    avg (fun x : Tape K n => f (fun j => x (Fin.castLE h j))) = avg f := by
  let cut (x : Tape K n) : Tape K m := fun j => x (Fin.castLE h j)
  let pad (a : Tape K m) : Tape K n := fun j => if hj : j.val < m then a ⟨j,hj⟩ else 0
  have add (x : Tape K n) (a : Tape K m) : cut (x + pad a) = cut x + a := by
    funext j
    simp [cut,pad]
  have ha (x : Tape K n) : avg (fun a => f (cut x + a)) = avg f := by
    unfold avg
    rw [show (∑ a, f (cut x + a)) = ∑ a, f a from Equiv.sum_comp (Equiv.addLeft _) f]
  have hx (a : Tape K m) : avg (fun x => f (cut x + a)) = avg (fun x => f (cut x)) := by
    simp_rw [← add]
    unfold avg
    rw [show (∑ x, f (cut (x + pad a))) = ∑ x, f (cut x) from
      Equiv.sum_comp (Equiv.addRight _) (fun x => f (cut x))]
  have e := avg_swap (fun x a => f (cut x + a))
  simp_rw [ha,hx,avg_const] at e
  exact e.symm

theorem success_shorten (K : Type) [Field K] [Fintype K]
    (S : Finset ℕ) (k p m n : ℕ) (h : m ≤ n) (hs : ∀ i ∈ S, i+k ≤ m) :
    success K S k p n = success K S k p m := by
  unfold success
  rw [← trunc_avg h (fun x : Tape K m => bit (full (rows S k p x)))]
  apply avg_congr
  intro x
  have he : rows S k p x = rows S k p (fun j => x (Fin.castLE h j)) := by
    ext i j
    have hv := hs i i.property
    have ha : i.val+j.val < m := by omega
    have hb : i.val+j.val < n := by omega
    simp [rows,read,ha,hb]
  rw [he]

/-- A coarse insertion estimate valid without a separation hypothesis. -/
theorem basic_insert (K : Type) [Field K] [Fintype K] (S : Finset ℕ) (k p y n : ℕ)
    (hm : S.card ≤ k) (hp : p ≤ k) (hn : y+k ≤ n) (hs : ∀ i ∈ S, i < y) :
    success K S k p n - (order K)⁻¹ ^ (k-S.card) ≤ success K (insert y S) k p n := by
  by_cases hy : p ≤ y
  · have hi : y ∉ S := fun h => lt_irrefl y (hs y h)
    have hlo : ∀ i ∈ S, i+k ≤ y+k := fun i h => Nat.add_le_add_right (hs i h).le k
    have hhi : ∀ i ∈ insert y S, i+k ≤ y+k := by
      simpa only [forall_mem_insert] using And.intro (le_refl (y+k)) hlo
    have eq : success K (insert y S) k p (y+k) = Q K S k p y := by
      unfold success Q
      exact avg_congr _ _ fun x => by rw [full_insert S hi]
    rw [success_shorten K S k p (y+k) n hn hlo,
      success_shorten K _ k p (y+k) n hn hhi,eq,weighted_identity _ _ _ _ _ hs hy hm]
    exact le_add_of_nonneg_right (J_nonneg _ _ _ _ _)
  · have hlo : ∀ i ∈ S, i < p := fun i h => by have := hs i h; omega
    have hhi : ∀ i ∈ insert y S, i < p := (forall_mem_insert _ _ _).mpr ⟨by omega,hlo⟩
    simp only [success, prescribed_full hp hhi, prescribed_full hp hlo, bit_true,
      avg_const]
    exact sub_le_self _ (pow_nonneg (inv_nonneg.mpr (order_pos K).le) _)

/-- The sum of the independent one-row costs at the first h steps. -/
def lineMass (q : ℚ) (k h : ℕ) : ℚ :=
  ∑ i ∈ range h, q⁻¹ ^ (k-i)

lemma lineMass_step (q : ℚ) (k h : ℕ) :
    lineMass q k (h+1) = lineMass q k h + q⁻¹ ^ (k-h) := sum_range_succ _ _

/-- The line at start zero cannot vanish, saving exactly its term in
the union bound. No other impossible lines are needed. -/
theorem prescribed_union (K : Type) [Field K] [Fintype K] (S : Finset ℕ)
    (k p n : ℕ) (hm : S.card ≤ k) (hp : 0 < p) (hw : p ≤ k) (hz : 0 ∈ S)
    (hn : ∀ i ∈ S, i+k ≤ n) :
    1 - lineMass (order K) k S.card + (order K)⁻¹ ^ k ≤ success K S k p n := by
  induction S using Finset.induction_on_max with
  | h0 => simp at hz
  | step y T hlt ih =>
    have ny : y ∉ T := fun h => lt_irrefl y (hlt y h)
    rw [card_insert_of_not_mem ny] at hm ⊢
    rw [lineMass_step]
    by_cases he : T = ∅
    · subst T
      have hy : y = 0 := by simpa [eq_comm] using hz
      subst y
      have high : ∀ i ∈ insert 0 (∅ : Finset ℕ), i < p := by simpa
      simp only [success, prescribed_full hw high, bit_true, avg_const, lineMass,
        card_empty, range_zero, sum_empty, Nat.sub_zero]
      exact le_of_eq (by ring)
    · have h0 : 0 ∈ T := by
        rcases mem_insert.mp hz with e | h
        · obtain ⟨j,hj⟩ := nonempty_iff_ne_empty.mpr he
          have := hlt j hj
          omega
        exact h
      have old := ih (by omega) h0 (fun j hj => hn j (mem_insert_of_mem hj))
      have add := basic_insert K T k p y n (by omega) hw (hn y (mem_insert_self ..)) hlt
      linarith


open Anzis.Joint (B_pos)

/-- The product and the sum are compared before any specialization of q. -/
private theorem product_upper (q : ℚ) (hq : 1 < q) (k h : ℕ) (hh : h ≤ k) :
    Joint.B q k ≤
      (1-lineMass q k h+(lineMass q k h)^2) * Joint.B q (k-h) := by
  have hq0 : 0 < q := by linarith
  induction h with
  | zero => simp [lineMass]
  | succ h ih =>
    have e := ih (by omega)
    have hs : 0 ≤ lineMass q k h := sum_nonneg fun i _ => by positivity
    have ht : 0 ≤ q⁻¹ ^ (k-h) := by positivity
    have step : Joint.B q (k-h) = Joint.B q (k-(h+1)) * (1-q⁻¹^(k-h)) := by
      have hd : k-h = k-(h+1)+1 := by omega
      rw [hd, Joint.B, inv_pow, one_div]
    rw [step] at e
    refine e.trans ?_
    rw [lineMass_step, ← mul_assoc, mul_right_comm]
    apply mul_le_mul_of_nonneg_right _ (B_pos _ hq _).le
    nlinarith [mul_nonneg hs ht, mul_nonneg (sq_nonneg (lineMass q k h)) ht]

private theorem lineMass_bound (q : ℚ) (hq : 2 ≤ q) (k h : ℕ) (hh : h ≤ k) :
    lineMass q k h < q^h * q⁻¹ ^ k := by
  have hq0 : 0 < q := by linarith
  induction h with
  | zero => simpa [lineMass] using (show 0 < q⁻¹ ^ k by positivity)
  | succ h ih =>
    have e := ih (by omega)
    have eq : q⁻¹ ^ (k-h) = q^h * q⁻¹ ^ k := by
      conv_rhs => rhs; rw [← Nat.add_sub_of_le (show h ≤ k by omega), pow_add]
      rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hq0.ne', one_pow, one_mul]
    rw [lineMass_step,eq,pow_succ]
    have hn : 0 ≤ q^h * q⁻¹ ^ k := by positivity
    linarith [mul_le_mul_of_nonneg_right hq hn]

set_option maxHeartbeats 600000 in
/-- First branch of the wide-core theorem. The comparison is strict for
every positive prescription, even when twice the height equals the width. -/
theorem prescribed_wide (K : Type) [Field K] [Fintype K] (S : Finset ℕ)
    (k p n : ℕ) (hw : 2*S.card ≤ k) (hp : 0 < p) (hp' : p < k)
    (hz : 0 ∈ S) (hn : ∀ i ∈ S, i+k ≤ n) :
    Joint.B (order K) k / Joint.B (order K) (k-S.card) < success K S k p n := by
  let q := order K
  have hm : S.card ≤ k := by omega
  have hq : 1 < q := one_lt_order K
  have hq2 : 2 ≤ q := by
    change (2 : ℚ) ≤ Fintype.card K
    exact_mod_cast (show 2 ≤ Fintype.card K from Fintype.one_lt_card)
  have hq0 : 0 < q := order_pos K
  have ht := lineMass_bound q hq2 k S.card hm
  have hs : 0 ≤ lineMass q k S.card := sum_nonneg fun i _ => by positivity
  have hsq : (lineMass q k S.card)^2 < q⁻¹ ^ k := by
    calc
      _ < (q^S.card * q⁻¹ ^ k)^2 := pow_lt_pow_left₀ ht hs (by decide)
      _ = q^(2*S.card) * (q⁻¹ ^ k)^2 := by rw [mul_pow, ← pow_mul,mul_comm S.card 2]
      _ ≤ q^k * (q⁻¹ ^ k)^2 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hq.le hw) (sq_nonneg _)
      _ = _ := by
        rw [sq, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hq0.ne', one_pow, one_mul]
  have lower := prescribed_union K S k p n hm hp hp'.le hz hn
  have upper := product_upper q hq k S.card hm
  apply (div_lt_iff₀ (B_pos q hq (k-S.card))).mpr
  refine upper.trans_lt (mul_lt_mul_of_pos_right ?_ (B_pos q hq (k-S.card)))
  refine lt_of_lt_of_le ?_ lower
  change 1-lineMass q k S.card+(lineMass q k S.card)^2 < 1-lineMass q k S.card+q⁻¹ ^ k
  exact add_lt_add_left hsq _

/-- Benchmark conventions in the two manuscripts coincide. -/
theorem benchmark_eq (K : Type) [Fintype K] (k : ℕ) :
    B K k = Joint.B (order K) k := by
  induction k with
  | zero => simp [B,Joint.B]
  | succ k ih =>
    unfold B at ih ⊢
    rw [prod_range_succ, ih, Joint.B, inv_pow, one_div]

end Anzis.Weighted
