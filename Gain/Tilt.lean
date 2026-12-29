module

public import Gain.Fourier
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

/-!
# A biased product on one sign block
-/

@[expose] public section
noncomputable section
open Finset

namespace Gain

variable {I : Type*}

def coefficient [Fintype I] [DecidableEq I] (f : Cube I → ℝ) (s : Finset I) : ℝ :=
  avg fun x => f x * chi s x

variable [Fintype I]

def tilt (a : ℝ) (x : Cube I) := ∏ i, (1 + a * sign (x i))

def zed (a : ℝ) (x : Cube I) := a * ∑ i, sign (x i)

theorem tilt_nonneg {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1) (x : Cube I) :
    0 ≤ tilt a x := by
  apply prod_nonneg
  intro i _
  cases h : x i <;> simp [sign] <;> linarith

@[simp] theorem tilt_zero (x : Cube I) : tilt 0 x = 1 := by simp [tilt]

variable [DecidableEq I]

@[simp] theorem coefficient_tilt (a : ℝ) (s : Finset I) :
    coefficient (tilt a) s = a ^ s.card := by
  unfold coefficient
  simp only [tilt, chi_prod, ← prod_mul_distrib]
  rw [avg_prod (fun (i : I) (b : Bool) => (1 + a * sign b) *
    if i ∈ s then sign b else 1)]
  have h (i : I) :
      avg (fun b : Bool => (1 + a * sign b) * if i ∈ s then sign b else 1) =
        if i ∈ s then a else 1 := by
    by_cases hi : i ∈ s <;> simp [hi, avg, sign] <;> ring
  simp_rw [h]
  simp

@[simp] theorem avg_tilt (a : ℝ) : avg (tilt a : Cube I → ℝ) = 1 := by
  simpa [coefficient] using coefficient_tilt a (∅ : Finset I)

theorem coefficient_one (s : Finset I) :
    coefficient (fun _ => 1) s = if s.card = 0 then 1 else 0 := by
  have he := coefficient_tilt 0 s
  rw [show (tilt 0 : Cube I → ℝ) = fun _ => 1 from funext tilt_zero] at he
  rw [he]
  split
  next h => rw [h, pow_zero]
  next h => exact zero_pow h

theorem coefficient_linear (a b c : ℝ) (f g : Cube I → ℝ) (s : Finset I) :
    coefficient (fun x => (a * f x - b * g x) / c) s =
      (a * coefficient f s - b * coefficient g s) / c := by
  unfold coefficient
  calc
    _ = avg (fun x => (a * (f x * chi s x) - b * (g x * chi s x)) * c⁻¹) :=
      avg_congr fun _ => by ring
    _ = _ := by rw [avg_right, avg_sub, avg_left, avg_left, div_eq_mul_inv]

/-- Multiplication by a sign toggles its coordinate in a Walsh character. -/
theorem coefficient_bit (f : Cube I → ℝ) (s : Finset I) (i : I) :
    coefficient (fun x => sign (x i) * f x) s =
      if i ∈ s then coefficient f (s.erase i) else coefficient f (insert i s) := by
  by_cases hi : i ∈ s
  · rw [ite_eq_left hi]
    apply avg_congr
    intro x
    have h : chi s x = sign (x i) * chi (s.erase i) x :=
      (mul_prod_erase s (fun j => sign (x j)) hi).symm
    rw [h]
    calc
      _ = sign (x i) * sign (x i) * (f x * chi (s.erase i) x) := by ring
      _ = _ := by rw [sq_sign, one_mul]
  rw [ite_eq_right hi]
  apply avg_congr
  intro x
  simp only [chi, prod_insert hi]
  ring

theorem coefficient_zed (a : ℝ) (f : Cube I → ℝ) (s : Finset I) :
    coefficient (fun x => zed a x * f x) s =
      a * ∑ i, if i ∈ s then coefficient f (s.erase i) else coefficient f (insert i s) := by
  unfold zed
  calc
    _ = a * ∑ i, coefficient (fun x => sign (x i) * f x) s := by
      simp only [coefficient, ← avg_finset, ← avg_left, ← sum_mul, mul_assoc]
    _ = _ := by simp_rw [coefficient_bit]

theorem avg_zed_tilt (a : ℝ) :
    avg (fun x : Cube I => zed a x * tilt a x) = (Fintype.card I : ℝ) * a^2 := by
  have h := coefficient_zed a (tilt a) (∅ : Finset I)
  simp only [coefficient_tilt, notMem_empty, ↓reduceIte, insert_empty_eq,
    card_singleton, pow_one, sum_const, card_univ, nsmul_eq_mul] at h
  simp only [coefficient, chi_empty, mul_one] at h
  rw [h]
  ring

end Gain
