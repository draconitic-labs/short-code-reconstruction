module

public import Gain.Scalar
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

/-!
# A positive product component survives in the density
-/

@[expose] public section
noncomputable section
open Finset

namespace Gain

variable {D m : ℕ} {a b z r : ℝ}

theorem lowSum_positive (hm : (m:ℝ) + 1 ≤ b) (hb : (D : ℝ)*a^2 ≤ b)
    (hz : 6*b ≤ z) : 2 * lowSum D a z m ≤ Real.exp (z - 2*b) := by
  have h0 : 0 ≤ z := by linarith [(Nat.cast_nonneg (α := ℝ) m)]
  have ht : lowSum D a z m ≤ (2:ℝ)^m * Real.exp (z/2) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (Real.sum_le_exp_of_nonneg (show 0 ≤ z/2 by positivity) (m+1)) (by positivity))
    unfold lowSum
    rw [mul_sum]
    refine sum_le_sum ?_
    intro j hj
    have he := Nat.lt_succ_iff.mp (mem_range.mp hj)
    apply le_trans (level_upper hm hb hz j he)
    calc
      _ = 2^j * ((z/2)^j / j.factorial) := by
        rw [← mul_div_assoc, ← mul_pow, mul_div_cancel₀ _ (by norm_num)]
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) he) (by positivity)
  have hf : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  calc
    _ ≤ 2 * (2^m * Real.exp (z/2)) := by linarith
    _ = 2^(m+1) * Real.exp (z/2) := by ring
    _ ≤ Real.exp 1 ^ (m+1) * Real.exp (z/2) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hf _) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp, Nat.cast_succ]
      linarith

theorem exp_unit (x : ℝ) (h : -(1/2) ≤ x) : Real.exp (x-2*x^2) ≤ 1+x := by
  have hl : 0 ≤ 1+x := by linarith
  have u := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(x-2*x^2))) hl
  have v : 1 ≤ (1+x) * (-(x-2*x^2)+1) := by
    nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 1+2*x by linarith)]
  have w := v.trans u
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), one_mul] at w
  exact w

variable {I : Type*} [Fintype I]

theorem tilt_lower (ha : 0 ≤ a) (ha' : a ≤ 1/2) (x : Cube I) :
    Real.exp (zed a x - 2 * ((Fintype.card I : ℝ) * a^2)) ≤ tilt a x := by
  have eqn : zed a x - 2 * ((Fintype.card I : ℝ) * a^2) =
      ∑ i : I, (a * sign (x i) - 2*a^2) := by
    rw [sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
    unfold zed
    ring
  rw [eqn, Real.exp_sum]
  unfold tilt
  apply prod_le_prod₀ (fun i _ => (Real.exp_pos _).le)
  intro i _
  have h := exp_unit (a * sign (x i)) (by cases e : x i <;> simp [sign] <;> linarith)
  rw [mul_pow, pow_two (sign _), sq_sign, mul_one] at h
  exact h

theorem density_floor (ha : 0 ≤ a) (ha' : a ≤ 1/2) (ho : Odd m)
    (b : ℝ) (hm : (m:ℝ) + 1 ≤ b) (hb : (Fintype.card I : ℝ) * a^2 = b)
    (hr : 0 < r) (hbound : ((m:ℝ)+1) * (7*b)^m ≤ r) (x : Cube I) :
    (1/(2*r)) * tilt a x ≤ density a r⁻¹ m x := by
  have h1 : 1 ≤ b := by linarith [(Nat.cast_nonneg (α := ℝ) m)]
  have h0 := tilt_nonneg ha (by linarith) x
  have hp : lowSum (Fintype.card I) a (zed a x) m ≤ r + tilt a x / 2 := by
    rcases le_or_gt |zed a x| (6*b) with h | h
    · exact (lowSum_middle h1 hb.le h hbound).trans (by linarith)
    rcases lt_abs.mp h with h' | h'
    · have ht := tilt_lower ha ha' x
      rw [hb] at ht
      linarith [lowSum_positive hm hb.le h'.le]
    · linarith [lowSum_negative ho hm hb.le (show zed a x ≤ -(6*b) by linarith)]
  unfold density
  field_simp
  linarith

end Gain
