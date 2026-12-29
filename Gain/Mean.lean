module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Uniform averages on finite types
-/

@[expose] public section
noncomputable section
open Finset

namespace Gain

variable {A B : Type*} [Fintype A] [Fintype B]

def avg (f : A → ℝ) : ℝ := (Fintype.card A : ℝ)⁻¹ * ∑ a, f a

theorem avg_congr {f g : A → ℝ} (h : ∀ a, f a = g a) : avg f = avg g :=
  congrArg avg (funext h)

theorem avg_le {f g : A → ℝ} (h : ∀ a, f a ≤ g a) : avg f ≤ avg g :=
  mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => h a) (by positivity)

theorem avg_nonneg {f : A → ℝ} (h : ∀ a, 0 ≤ f a) : 0 ≤ avg f :=
  mul_nonneg (by positivity) (sum_nonneg fun a _ => h a)

@[simp] theorem avg_zero : avg (fun _ : A => (0 : ℝ)) = 0 := by simp [avg]

@[simp] theorem avg_const [Nonempty A] (b : ℝ) :
    avg (fun _ : A => b) = b := by
  have h : (Fintype.card A : ℝ) ≠ 0 := by positivity
  simp [avg, h]

theorem avg_add (f g : A → ℝ) :
    avg (fun x => f x + g x) = avg f + avg g := by simp [avg, sum_add_distrib, mul_add]

theorem avg_sub (f g : A → ℝ) :
    avg (fun x => f x - g x) = avg f - avg g := by simp [avg, sum_sub_distrib, mul_sub]

theorem avg_left (c : ℝ) (f : A → ℝ) :
    avg (fun x => c * f x) = c * avg f := by
  simp only [avg, ← mul_sum]
  ring

theorem avg_right (f : A → ℝ) (c : ℝ) :
    avg (fun x => f x * c) = avg f * c := by
  simp only [avg, ← sum_mul, mul_assoc]

theorem avg_finset {ι : Type*} (s : Finset ι) (f : A → ι → ℝ) :
    avg (fun a => ∑ i ∈ s, f a i) = ∑ i ∈ s, avg (fun a => f a i) := by
  simp only [avg, ← mul_sum]
  rw [sum_comm]

theorem avg_swap (f : A → B → ℝ) :
    avg (fun x => avg (fun y => f x y)) = avg (fun y => avg (fun x => f x y)) := by
  simp only [avg, ← mul_sum]
  rw [sum_comm]
  ring

theorem avg_eqv (e : A ≃ A) (f : A → ℝ) :
    avg (fun x => f (e x)) = avg f := by simp only [avg, Equiv.sum_comp]

theorem avg_prod [DecidableEq A] (g : A → B → ℝ) :
    avg (fun x : A → B => ∏ i, g i (x i)) = ∏ i, avg (g i) := by
  simp only [avg, ← Fintype.prod_sum, Fintype.card_fun, Nat.cast_pow,
    prod_mul_distrib, prod_const, card_univ, inv_pow]

end Gain
