module

public import Gain.Tilt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

/-!
# Cancelling the first Walsh levels
-/

@[expose] public section
noncomputable section
open Finset

namespace Gain

/-- Degree polynomials, with the linear statistic as the last parameter. -/
def level (D : ℕ) (a z : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => z
  | k+2 => (z * level D a z (k+1) - ((D-k : ℕ) : ℝ) * a^2 * level D a z k) / (k+2 : ℝ)

def lowSum (D : ℕ) (a z : ℝ) (m : ℕ) := ∑ k ∈ range (m+1), level D a z k

variable {I : Type*} [Fintype I] [DecidableEq I]

def layer (a : ℝ) (k : ℕ) (x : Cube I) := level (Fintype.card I) a (zed a x) k

theorem coefficient_step (f : Cube I → ℝ) (a : ℝ) (k : ℕ)
    (hf : ∀ s, coefficient f s = if s.card = k then a^k else 0) (s : Finset I) :
    coefficient (fun x => zed a x * f x) s =
      a * ((s.card : ℝ) * (if s.card = k + 1 then a^k else 0) +
        ((Fintype.card I - s.card : ℕ) : ℝ) * (if s.card + 1 = k then a^k else 0)) := by
  rw [coefficient_zed]
  congr 1
  rw [← sum_add_sum_compl s]
  congr 1
  · refine (sum_congr rfl (g := fun _ => if s.card = k + 1 then a^k else (0:ℝ)) ?_).trans ?_
    · intro i hi
      have hpos : 0 < s.card := card_pos.mpr ⟨i, hi⟩
      rw [ite_eq_left hi, hf, card_erase_of_mem hi]
      simp only [show (s.card - 1 = k) = (s.card = k + 1) from propext (by omega)]
    · simp
  · refine (sum_congr rfl (g := fun _ => if s.card + 1 = k then a^k else (0:ℝ)) ?_).trans ?_
    · intro i hi
      have hn := mem_compl.mp hi
      rw [ite_eq_right hn, hf, card_insert_of_notMem hn]
    · simp [card_compl]

theorem coefficient_layer (a : ℝ) (k : ℕ) (s : Finset I) :
    coefficient (layer a k) s = if s.card = k then a^k else 0 := by
  induction k using Nat.twoStepInduction generalizing s with
  | zero =>
    change coefficient (fun _ => 1) s = _
    rw [coefficient_one, pow_zero]
  | one =>
    have h := coefficient_step (fun _ : Cube I => 1) a 0
      (fun t => by simpa using coefficient_one t) s
    simp only [mul_one, pow_zero, Nat.zero_add, Nat.succ_ne_zero, ↓reduceIte,
      mul_zero, add_zero] at h
    change coefficient (zed a) s = _
    rw [h]
    split
    · rename_i hs
      simp [hs]
    · simp_all
  | more n hn hn1 =>
    change coefficient (fun x => (zed a x * layer a (n+1) x -
      ((Fintype.card I - n : ℕ) : ℝ) * a^2 * layer a n x) / ((n:ℝ)+2)) s = _
    have ht := coefficient_linear 1 (((Fintype.card I - n : ℕ) : ℝ) * a^2) ((n:ℝ)+2)
      (fun x : Cube I => zed a x * layer a (n+1) x) (layer a n) s
    simp only [one_mul] at ht
    rw [ht, coefficient_step _ a (n+1) hn1, hn]
    by_cases h : s.card = n + 2
    · simp [h]
      field_simp
      ring
    by_cases h' : s.card = n
    · simp [h', show n ≠ n + 2 by omega]
      left
      ring
    simp [h, h']

/-- Remove the low frequencies of a product and restore exactly the constant mode. -/
def density (a p : ℝ) (m : ℕ) (x : Cube I) :=
  1 + p * (tilt a x - lowSum (Fintype.card I) a (zed a x) m)

theorem coefficient_lowSum (a : ℝ) (m : ℕ) (s : Finset I) :
    coefficient (fun x => lowSum (Fintype.card I) a (zed a x) m) s =
      if s.card ≤ m then a ^ s.card else 0 := by
  calc
    _ = ∑ k ∈ range (m+1), coefficient (layer a k) s := by
      simp only [coefficient, layer, lowSum, sum_mul, avg_finset]
    _ = _ := by simp [coefficient_layer, Nat.lt_succ_iff]

theorem coefficient_density (a p : ℝ) (m : ℕ) (s : Finset I) :
    coefficient (density a p m) s =
      if s.card = 0 then 1 else if s.card ≤ m then 0 else p * a^s.card := by
  have h : coefficient (density a p m) s = coefficient (fun _ => 1) s +
      p * (coefficient (tilt a) s -
        coefficient (fun x => lowSum (Fintype.card I) a (zed a x) m) s) := by
    simp only [density, coefficient, add_mul, mul_assoc, sub_mul, avg_add, avg_left, avg_sub]
  rw [h, coefficient_one, coefficient_tilt, coefficient_lowSum]
  by_cases hs : s.card = 0
  · simp [hs]
  by_cases ht : s.card ≤ m <;> simp [hs, ht]

@[simp] theorem avg_density (a p : ℝ) (m : ℕ) :
    avg (density a p m : Cube I → ℝ) = 1 := by
  simpa [coefficient] using coefficient_density a p m (∅ : Finset I)

end Gain
