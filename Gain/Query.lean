module

public import Gain.Levels
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

/-!
# Query deviations for the whole product
-/

@[expose] public section
noncomputable section
open Finset

namespace Gain

variable {J I : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def blocks (f : Cube I → ℝ) (x : Points J I) := ∏ j, f (x j)

def shift (F : Points J I → ℝ) (u : Points J I) (q : Points J I → ℝ) :=
  avg fun x => F (mask u x) * q x

def corr (F q : Points J I → ℝ) (u : Points J I) := shift F u q

theorem avg_mask (F : Points J I → ℝ) (u : Points J I) :
    avg (fun x => F (mask u x)) = avg F := avg_eqv (maskPerm u) F

theorem avg_blocks (f : Cube I → ℝ) :
    avg (blocks f : Points J I → ℝ) = (avg f)^(Fintype.card J) := by
  unfold blocks
  simpa using avg_prod (fun (_ : J) => f)

theorem hat_blocks (f : Cube I → ℝ) (s : J → Finset I) :
    hat (blocks f) s = ∏ j, coefficient f (s j) := by
  simp only [hat, blocks, character, ← prod_mul_distrib]
  exact avg_prod (fun (j : J) (x : Cube I) => f x * chi (s j) x)

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem mask_comm (x y : Points J I) : mask x y = mask y x := by
  funext j i
  simp only [mask, Bool.xor_comm]

theorem hat_corr (F q : Points J I → ℝ) (s : J → Finset I) :
    hat (corr F q) s = hat F s * hat q s := by
  have raw (x : Points J I) :
      avg (fun u => F (mask u x) * q x * character s u) =
        hat F s * (q x * character s x) := by
    rw [← avg_mask _ x]
    unfold hat
    rw [← avg_right]
    apply avg_congr
    intro u
    rw [mask_comm (mask x u) x, mask_self, character_mask]
    ring
  conv => lhs; unfold hat corr shift; simp only [← avg_right]
  rw [avg_swap]
  simp_rw [raw]
  exact avg_left (hat F s) (fun x => q x * character s x)

theorem hat_offset (F : Points J I → ℝ) (s : J → Finset I) :
    hat (fun x => F x - 1) s = hat F s - hat (fun _ => 1) s := by
  simp only [hat, sub_mul, avg_sub]

theorem density_coeff_le {a p : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (m : ℕ) (s : J → Finset I) :
    |hat (fun x => blocks (density a p m) x - 1) s| ≤ p * a^(m+1) := by
  rw [hat_offset, hat_blocks, show (fun _ : Points J I => (1:ℝ)) =
    blocks (fun _ => 1) from by ext; simp [blocks], hat_blocks]
  simp only [coefficient_density, coefficient_one]
  by_cases h : ∀ j, (s j).card = 0
  · simp [h]
    positivity
  obtain ⟨j,hj⟩ := not_forall.mp h
  rw [prod_eq_zero (f := fun j => if (s j).card = 0 then (1:ℝ) else 0)
    (mem_univ j) (ite_eq_right hj), sub_zero]
  let g (i : J) : ℝ := if (s i).card = 0 then 1 else if (s i).card ≤ m then 0
    else p * a^(s i).card
  have hg (i : J) : 0 ≤ g i ∧ g i ≤ 1 := by
    unfold g
    split_ifs
    · simp
    · simp
    exact ⟨by positivity, (mul_le_of_le_one_right hp (pow_le_one₀ ha ha')).trans hp'⟩
  have hv : g j ≤ p * a^(m+1) := by
    unfold g
    rw [ite_eq_right hj]
    split
    · positivity
    next hlt =>
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ha ha' (by omega)) hp
  change |∏ i, g i| ≤ _
  rw [abs_of_nonneg (prod_nonneg fun i _ => (hg i).1),
    ← mul_prod_erase _ g (mem_univ j)]
  exact (mul_le_of_le_one_right (hg j).1
    (prod_le_one₀ (fun i _ => (hg i).1) (fun i _ => (hg i).2))).trans hv

theorem corr_bound (F q : Points J I → ℝ) (e : ℝ)
    (hF : ∀ s, |hat F s| ≤ e) (hq : ∀ x, |q x| ≤ 1) :
    avg (fun u => corr F q u ^ 2) ≤ e^2 := by
  rw [← parseval]
  calc
    _ ≤ ∑ s, e^2 * hat q s ^ 2 := by
      apply sum_le_sum
      intro s _
      rw [hat_corr, mul_pow]
      exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr ((hF s).trans (le_abs_self _))) (sq_nonneg _)
    _ ≤ e^2 := by
      rw [← mul_sum, parseval]
      apply mul_le_of_le_one_right (sq_nonneg _)
      rw [← avg_const (A := Points J I) 1]
      exact avg_le (fun x => by simpa using pow_le_one₀ (abs_nonneg _) (hq x) (n := 2))

/-- Uniform second-moment control for a single bounded test, over all hidden signs. -/
theorem mean_square {a p : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (m : ℕ)
    (q : Points J I → ℝ) (hq : ∀ x, |q x| ≤ 1) :
    avg (fun u => (shift (blocks (density a p m)) u q - avg q)^2) ≤
        (p * a^(m+1))^2 := by
  have he := corr_bound (fun x => blocks (density a p m) x - 1) q _
      (density_coeff_le ha ha' hp hp' m) hq
  simpa only [corr, shift, sub_mul, one_mul, avg_sub] using he

end Gain
