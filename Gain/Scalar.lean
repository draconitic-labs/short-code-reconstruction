module

public import Gain.Levels
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

/-!
# Estimates for the cancelled polynomial
-/

@[expose] public section
noncomputable section
open Finset

namespace Gain

variable {D : ℕ} {a b z : ℝ}

theorem mass_tail (hb : (D : ℝ) * a^2 ≤ b) (j : ℕ) :
    ((D - j : ℕ) : ℝ) * a^2 ≤ b :=
  le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le D j)) (sq_nonneg _)) hb

theorem level_more (D : ℕ) (a z : ℝ) (j : ℕ) :
    level D a z (j+2) =
      (z * level D a z (j+1) - ((D-j : ℕ) : ℝ) * a^2 * level D a z j) / (j+2 : ℝ) := by
  rw [level]

theorem level_neg (D : ℕ) (a z : ℝ) (j : ℕ) :
    level D a (-z) j = (-1 : ℝ)^j * level D a z j := by
  induction j using Nat.twoStepInduction with
  | zero => simp [level]
  | one => simp [level]
  | more n h k =>
    rw [level_more, level_more D a z n, h, k, pow_succ, pow_succ]
    ring

theorem level_middle (h1 : 1 ≤ b) (hb : (D : ℝ) * a^2 ≤ b)
    (hz : |z| ≤ 6*b) (j : ℕ) : |level D a z j| ≤ (7*b)^j := by
  have h0 : 0 ≤ b := by linarith
  have h7 : 1 ≤ 7*b := by linarith
  induction j using Nat.twoStepInduction with
  | zero => simp [level]
  | one => rw [level, pow_one]; linarith
  | more n h k =>
    let c := ((D - n : ℕ) : ℝ) * a^2
    have hc : 0 ≤ c := by unfold c; positivity
    have he : |level D a z n| ≤ (7*b)^(n+1) := h.trans (pow_le_pow_right₀ h7 (by omega))
    rw [level, abs_div, abs_of_nonneg (show (0:ℝ) ≤ n + 2 by positivity)]
    calc
      _ ≤ |z * level D a z (n+1) - c * level D a z n| :=
        div_le_self (by positivity) (by linarith [(Nat.cast_nonneg (α := ℝ) n)])
      _ ≤ |z| * |level D a z (n+1)| + c * |level D a z n| := by
        simpa only [abs_mul, abs_of_nonneg hc] using
          abs_sub (z * level D a z (n+1)) (c * level D a z n)
      _ ≤ 6*b * (7*b)^(n+1) + b * (7*b)^(n+1) :=
        add_le_add (mul_le_mul hz k (abs_nonneg _) (by positivity))
          (mul_le_mul (mass_tail hb n) he (abs_nonneg _) h0)
      _ = _ := by ring

theorem lowSum_middle {m : ℕ} {r : ℝ} (h1 : 1 ≤ b) (hb : (D : ℝ)*a^2 ≤ b)
    (hz : |z| ≤ 6*b) (hr : ((m:ℝ) + 1) * (7*b)^m ≤ r) :
    lowSum D a z m ≤ r := by
  have h7 : 1 ≤ 7*b := by linarith
  unfold lowSum
  apply le_trans _ hr
  apply le_trans (b := ∑ _j ∈ range (m+1), (7*b)^m)
  · apply sum_le_sum
    intro j hj
    exact (le_abs_self _).trans ((level_middle h1 hb hz j).trans
      (pow_le_pow_right₀ h7 (Nat.lt_succ_iff.mp (mem_range.mp hj))))
  simp

/-- In the right tail every term grows at least twofold up to the cut. -/
theorem level_step {m : ℕ} (hm : (m:ℝ) + 1 ≤ b) (hb : (D : ℝ)*a^2 ≤ b)
    (hz : 6*b ≤ z) (j : ℕ) (hj : j < m) :
    0 ≤ level D a z j ∧
    2 * level D a z j ≤ level D a z (j+1) ∧
    ((j:ℝ)+1) * level D a z (j+1) ≤ z * level D a z j := by
  have h0 : 1 ≤ b := by linarith [(Nat.cast_nonneg (α := ℝ) m)]
  induction j with
  | zero =>
    simp only [level, Nat.cast_zero]
    constructor
    · norm_num
    constructor <;> linarith
  | succ j ih =>
    obtain ⟨hp,hu,_⟩ := ih (by omega)
    have he : 0 ≤ level D a z (j+1) := by linarith
    have hj' : (j:ℝ)+1 < m := by exact_mod_cast hj
    let c := ((D - j : ℕ) : ℝ) * a^2
    have hc : 0 ≤ c := by unfold c; positivity
    have hb' : c ≤ b := mass_tail hb j
    have hm' : c * level D a z j ≤ b * level D a z (j+1) :=
      mul_le_mul hb' (by linarith) hp (by linarith)
    refine ⟨he, ?_, ?_⟩
    · rw [level_more D a z j, le_div_iff₀ (by positivity)]
      have h' := mul_le_mul_of_nonneg_right
        (show 2*((j:ℝ)+2)+b ≤ z by linarith) he
      unfold c at hm'
      linarith
    · rw [level_more D a z j, Nat.cast_succ, show (j:ℝ)+1+1 = j+2 by ring,
        mul_div_cancel₀ _ (by positivity)]
      exact sub_le_self _ (mul_nonneg hc hp)

theorem lowSum_negative {m : ℕ} (hodd : Odd m) (hm : (m:ℝ) + 1 ≤ b)
    (hb : (D : ℝ)*a^2 ≤ b) (hz : z ≤ -(6*b)) : lowSum D a z m ≤ 0 := by
  have grow := level_step hm hb (show 6*b ≤ -z by linarith)
  have hp (i : ℕ) (h : 2*i < m) : level D a z (2*i) + level D a z (2*i+1) ≤ 0 := by
    obtain ⟨h1,h2,_⟩ := grow (2*i) h
    rw [show z = - -z by ring, level_neg D a (-z) (2*i), level_neg D a (-z) (2*i+1), pow_succ, pow_mul]
    norm_num
    linarith
  have he (l : ℕ) (h : 2*l ≤ m+1) : (∑ j ∈ range (2*l), level D a z j) ≤ 0 := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [Nat.mul_succ] at h ⊢
      rw [sum_range_succ, sum_range_succ, add_assoc]
      exact add_nonpos (ih (by omega)) (hp l (by omega))
  obtain ⟨k, hk⟩ := hodd
  unfold lowSum
  rw [show m+1 = 2*(k+1) by omega]
  exact he _ (by omega)

theorem level_upper {m : ℕ} (hm : (m:ℝ) + 1 ≤ b) (hb : (D : ℝ)*a^2 ≤ b)
    (hz : 6*b ≤ z) (j : ℕ) (hj : j ≤ m) :
    level D a z j ≤ z^j / (j.factorial:ℝ) := by
  have h0 : 0 ≤ z := by linarith [(Nat.cast_nonneg (α := ℝ) m)]
  induction j with
  | zero => simp [level]
  | succ j ih =>
    have h := (level_step hm hb hz j hj).2.2
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ, mul_comm ((j:ℝ)+1), ← div_div]
    apply (le_div_iff₀ (by positivity)).mpr
    specialize ih (by omega)
    have hq := mul_le_mul_of_nonneg_left ih h0
    rw [← mul_div_assoc, mul_comm z (z^j)] at hq
    linarith

end Gain
