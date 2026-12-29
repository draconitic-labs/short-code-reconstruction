module

public import Gain.Barrier
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

/-!
# Explicit parameters for arbitrarily large polynomial query budgets
-/

@[expose] public section
noncomputable section
open Finset

namespace Gain

def rows (m : ℕ) := 2^(4*m*m)
def width (m : ℕ) := 2^(12*m*m)
def ambient (m : ℕ) : ℝ := 2^(16*m*m)
def bias (m : ℕ) : ℝ := ((2:ℝ)^(6*m*m-m))⁻¹
def energy (m : ℕ) : ℝ := 2^(2*m)

variable {m q : ℕ}

theorem bounds (hm : 7 ≤ m) :
    16 ≤ ambient m ∧
    0 ≤ bias m ∧ bias m ≤ 1/2 ∧ (bias m)^4 ≤ (ambient m)⁻¹ ∧
    16 ≤ energy m ∧ (m:ℝ)+1 ≤ energy m ∧
    (width m : ℝ) * bias m^2 = energy m ∧
    ((m:ℝ)+1) * (7*energy m)^m ≤ (rows m : ℝ) := by
  have h2 (i j : ℕ) (h : i ≤ j) : (2:ℝ)^i ≤ 2^j := pow_le_pow_right₀ (by norm_num) h
  have hm1 : (m:ℝ)+1 ≤ 2^m := by exact_mod_cast m.lt_two_pow_self.succ_le
  have h3 : 4*m ≤ m*m := by nlinarith
  have h4 : 16*m*m ≤ 4*(6*m*m-m) := by
    rw [Nat.mul_sub, Nat.le_sub_iff_add_le (by nlinarith)]
    nlinarith
  unfold rows width ambient energy bias
  push_cast
  refine ⟨?_, by positivity, ?_, ?_, ?_, hm1.trans (h2 _ _ (by omega)), ?_, ?_⟩
  · exact (show (16:ℝ) ≤ 2^4 by norm_num).trans (h2 _ _ (by nlinarith))
  · rw [one_div]
    apply (inv_le_inv₀ (by norm_num) (by positivity)).mpr
    simpa using h2 1 (6*m*m-m) (by nlinarith)
  · rw [inv_pow, ← pow_mul]
    apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
    exact h2 _ _ (by rw [Nat.mul_comm _ 4]; exact h4)
  · exact (show (16:ℝ) ≤ 2^4 by norm_num).trans (h2 _ _ (by omega))
  · rw [inv_pow, ← div_eq_mul_inv, div_eq_iff (by positivity), ← pow_mul, ← pow_add]
    congr 1
    have hh : m ≤ 6*m*m := by nlinarith
    have he : 12*m*m = 2*(6*m*m) := by ring
    rw [he, Nat.mul_comm (6*m*m-m), ← Nat.left_distrib, Nat.add_sub_of_le hh]
  · calc
      _ ≤ 2^m * ((2:ℝ)^3 * 2^(2*m))^m := by gcongr; norm_num
      _ = 2^(m + (3 + 2*m)*m) := by rw [pow_add (2:ℝ) m, pow_mul (2:ℝ) (3+2*m) m, pow_add (2:ℝ) 3]
      _ ≤ _ := h2 _ _ (by nlinarith)

theorem error_power (hm : 8*q+7 ≤ m) (d a p : ℝ)
    (ha : 0 ≤ a) (ha' : a ≤ 1/2)
    (he : a^4 ≤ d⁻¹) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    (p * a^(m+1))^2 ≤ (d^(4*q+4))⁻¹ := by
  calc
    _ ≤ (a^(m+1))^2 := by
      apply pow_le_pow_left₀ (by positivity)
      exact mul_le_of_le_one_left (by positivity) hp'
    _ = a^((m+1)*2) := (pow_mul _ _ _).symm
    _ ≤ a^(4*(4*q+4)) := pow_le_pow_of_le_one ha (by linarith) (by omega)
    _ = (a^4)^(4*q+4) := pow_mul _ _ _
    _ ≤ (d⁻¹)^(4*q+4) := pow_le_pow_left₀ (by positivity) he _
    _ = _ := inv_pow _ _

theorem query_rate {d b e n : ℝ} (hd : 16 ≤ d) (hb : 16 ≤ b) (he : 0 ≤ e)
    (he' : e ≤ (d^(4*q+4))⁻¹) (hn : n ≤ d^q) :
    n * (e / ((d^q)⁻¹)^2) + e / (b/(8*d))^2 ≤ 2/d := by
  have h0 : 0 < d := by linarith
  have hb' : 0 < b := by linarith
  have hh : 1 ≤ d := by linarith
  have hp : d ≤ d^(q+1) := by simpa using pow_le_pow_right₀ hh (show 1 ≤ q+1 by omega)
  have hn1 : d^q ≤ d^(q+1) := pow_le_pow_right₀ hh (by omega)
  have eq : e / (b/(8*d))^2 = e * (8*d/b)^2 := by field_simp
  have hbx : 8*d / b ≤ d^(q+1) := by
    apply le_trans _ hp
    rw [div_le_iff₀ hb']
    nlinarith
  rw [eq, inv_pow, div_inv_eq_mul]
  calc
    _ ≤ d^(q+1) * (e * (d^(q+1))^2) + e * (d^(q+1))^2 := by
      have hh' := hn.trans hn1
      gcongr
    _ ≤ 2 * (d^(q+1) * (e * (d^(q+1))^2)) := by
      have h' := le_mul_of_one_le_left (show 0 ≤ e * (d^(q+1))^2 by positivity)
        (one_le_pow₀ hh (n := q+1))
      linarith
    _ = 2 * (e * d^(3*(q+1))) := by ring
    _ ≤ 2 * ((d^(4*q+4))⁻¹ * d^(3*(q+1))) := by gcongr
    _ ≤ 2 * ((d^(4*q+4))⁻¹ * d^(4*q+3)) := by gcongr; omega
    _ = 2/d := by rw [pow_succ d (4*q+3)]; field_simp

end Gain
