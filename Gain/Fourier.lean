module

public import Gain.Mean
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Walsh characters

The sign of a bit is multiplicative under the hidden mask. We use an explicit
finite resolution of the identity to avoid any complex-valued transforms.
-/

@[expose] public section
noncomputable section
open Finset

namespace Gain

abbrev Cube (I : Type*) := I → Bool
abbrev Points (J I : Type*) := J → Cube I
def sign (x : Bool) : ℝ := if x then -1 else 1

@[simp] theorem sq_sign (x : Bool) : sign x * sign x = 1 := by cases x <;> simp [sign]
@[simp] theorem sign_xor (x y : Bool) : sign (x ^^ y) = sign x * sign y := by
  cases x <;> cases y <;> simp [sign]

variable {I J : Type*}

def chi (s : Finset I) (x : Cube I) : ℝ := ∏ i ∈ s, sign (x i)
@[simp] theorem chi_empty (x : Cube I) : chi ∅ x = 1 := by simp [chi]

def mask (u x : Points J I) : Points J I := fun j i => u j i ^^ x j i

theorem mask_self (u x : Points J I) : mask u (mask u x) = x := by
  funext j i
  simp [mask]

def maskPerm (u : Points J I) : Equiv.Perm (Points J I) :=
  ⟨mask u, mask u, mask_self u, mask_self u⟩

variable [Fintype I] [DecidableEq I]

theorem chi_prod (s : Finset I) (x : Cube I) :
    chi s x = ∏ i, if i ∈ s then sign (x i) else 1 := by
  simp [chi]

theorem resolution (x y : Cube I) :
    ∑ s, chi s x * chi s y = if x = y then (Fintype.card (Cube I) : ℝ) else 0 := by
  have h : (∑ s, chi s x * chi s y) = ∏ i, (sign (x i) * sign (y i) + 1) := by
    rw [Fintype.prod_add]
    simp [chi, prod_mul_distrib]
  rw [h]
  by_cases hx : x = y
  · subst y
    simp [Cube]
    norm_num
  rw [ite_eq_right hx]
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ y i := Function.ne_iff.mp hx
  apply prod_eq_zero (mem_univ i)
  cases xi : x i <;> cases yi : y i <;> simp_all [sign]

variable [Fintype J] [DecidableEq J]

def character (s : J → Finset I) (x : Points J I) : ℝ := ∏ j, chi (s j) (x j)

omit [Fintype I] [DecidableEq I] [DecidableEq J] in
theorem character_mask (s : J → Finset I) (u x : Points J I) :
    character s (mask u x) = character s u * character s x := by
  simp only [character, chi, mask, sign_xor, prod_mul_distrib]

theorem resolution_blocks (x y : Points J I) :
    ∑ s, character s x * character s y =
      if x = y then (Fintype.card (Points J I) : ℝ) else 0 := by
  simp only [character, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : J => Finset I) (fun j s => chi s (x j) * chi s (y j))]
  simp only [resolution]
  by_cases hx : x = y
  · subst y
    simp [Points]
  rw [ite_eq_right hx]
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ y i := Function.ne_iff.mp hx
  exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

def hat (f : Points J I → ℝ) (s : J → Finset I) :=
  avg fun x => f x * character s x

theorem inversion (f : Points J I → ℝ) (y : Points J I) :
    ∑ s, hat f s * character s y = f y := by
  simp only [hat, ← avg_right, ← avg_finset, mul_assoc, ← mul_sum, resolution_blocks]
  simp [avg, mul_ite]
  field_simp

theorem parseval (f : Points J I → ℝ) :
    ∑ s, (hat f s)^2 = avg (fun x => f x ^ 2) := by
  simp only [pow_two]
  calc
    _ = ∑ s, avg (fun x => f x * (hat f s * character s x)) := by
      apply sum_congr rfl
      intro s _
      conv => lhs; rhs; unfold hat
      rw [← avg_left]
      exact avg_congr fun x => by ring
    _ = _ := by
      rw [← avg_finset]
      simp only [← mul_sum, inversion]

end Gain
