module

public import Gain.Fourier
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

/-!
# Best reconstruction from a finite codebook on uniform signs
-/

@[expose] public section
noncomputable section
open Finset

namespace Gain

variable {A : Type*} [Fintype A] [Nonempty A]

theorem exp_avg (f : A → ℝ) : Real.exp (avg f) ≤ avg (fun x => Real.exp (f x)) := by
  have h : (1:ℝ) ≤ avg (fun x => Real.exp (f x - avg f)) := by
    have le := avg_le (fun x : A => Real.add_one_le_exp (f x - avg f))
    simpa only [avg_add, avg_sub, avg_const, sub_self, zero_add] using le
  simp only [Real.exp_sub, div_eq_mul_inv, avg_right] at h
  rwa [← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), one_mul] at h

theorem exp_score_bit (c : ℝ) :
    avg (fun b : Bool => Real.exp ((2*c*sign b - c^2) / 2)) ≤ 1 := by
  have he : (avg fun b : Bool => Real.exp ((2*c*sign b - c^2) / 2)) =
      Real.cosh c / Real.exp (c^2/2) := by
    have e (b : Bool) : (2*c*sign b - c^2)/2 = c * sign b - c^2/2 := by ring
    simp only [e, Real.exp_sub]
    simp [avg, sign, Real.cosh_eq]
    ring
  rw [he, div_le_iff₀ (Real.exp_pos _), one_mul]
  exact Real.cosh_le_exp_half_sq c

variable {J I K : Type*} [Fintype I] [Fintype J] [Fintype K]

abbrev Center (J I : Type*) := J → I → ℝ

def dim (J I : Type*) [Fintype J] [Fintype I] : ℝ :=
  Fintype.card J * (Fintype.card I : ℝ)

/-- In sign units, this equals dimension minus squared reconstruction error. -/
def score (c : Center J I) (x : Points J I) : ℝ :=
  ∑ j, ∑ i, (2 * c j i * sign (x j i) - c j i ^ 2)

def loss (c : Center J I) (x : Points J I) : ℝ :=
  ∑ j, ∑ i, (sign (x j i) - c j i)^2

theorem score_loss (c : Center J I) (x : Points J I) :
    score c x + loss c x = dim J I := by
  have h (b : Bool) (v : ℝ) : 2*v*sign b - v^2 + (sign b - v)^2 = 1 := by
    nlinarith [sq_sign b]
  simp only [score, loss, ← sum_add_distrib, h]
  simp [dim]

theorem score_dim (c : Center J I) (x : Points J I) : score c x ≤ dim J I := by
  have h : 0 ≤ loss c x := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  linarith [score_loss c x]

@[simp] theorem score_zero (x : Points J I) : score 0 x = 0 := by simp [score]

/-- Always include the origin. Adding a word can only help the learner. -/
def book (c : K → Center J I) (x : Points J I) :=
  univ.sup' univ_nonempty (fun k : Option K => score (k.elim 0 c) x)

theorem book_le (c : K → Center J I) (x : Points J I) : book c x ≤ dim J I := by
  unfold book
  rw [sup'_le_iff]
  exact fun _ _ => score_dim _ _

theorem book_ge (c : K → Center J I) (x : Points J I) (k : K) : score (c k) x ≤ book c x :=
  le_sup' (fun k : Option K => score (k.elim 0 c) x) (mem_univ (some k))

theorem book_zero (c : K → Center J I) (x : Points J I) : 0 ≤ book c x := by
  rw [← score_zero x]
  exact le_sup' (fun k : Option K => score (k.elim 0 c) x) (mem_univ none)

variable [DecidableEq I] [DecidableEq J]

theorem exp_score (c : Center J I) :
    avg (fun x => Real.exp (score c x / 2)) ≤ 1 := by
  let h (j : J) (i : I) (b : Bool) := Real.exp ((2*c j i * sign b - c j i ^ 2)/2)
  have eqn (x : Points J I) :
      Real.exp (score c x / 2) = ∏ j, ∏ i, h j i (x j i) := by
    simp only [score, sum_div, Real.exp_sum, h]
  simp_rw [eqn]
  rw [avg_prod (fun j (y : Cube I) => ∏ i, h j i (y i))]
  apply prod_le_one₀ (fun _ _ => avg_nonneg fun _ => prod_nonneg fun _ _ => (Real.exp_pos _).le)
  intro j _
  rw [avg_prod (h j)]
  exact prod_le_one₀ (fun _ _ => avg_nonneg fun _ => (Real.exp_pos _).le)
    (fun _ _ => exp_score_bit _)

theorem avg_book (c : K → Center J I) (b : ℝ)
    (hsize : (Fintype.card K : ℝ) + 1 ≤ Real.exp (b/2)) :
    avg (book c) ≤ b := by
  let h (x : Points J I) (k : Option K) := Real.exp (score (k.elim 0 c) x / 2)
  have ht (x : Points J I) : Real.exp (book c x / 2) ≤ ∑ k, h x k := by
    obtain ⟨k, hk, he⟩ := exists_mem_eq_sup' univ_nonempty
      (fun k : Option K => score (k.elim 0 c) x)
    unfold book
    rw [he]
    exact single_le_sum (f := h x) (fun _ _ => (Real.exp_pos _).le) hk
  suffices Real.exp (avg (book c)/2) ≤ Real.exp (b/2) by
    rw [Real.exp_le_exp] at this
    linarith
  calc
    _ = Real.exp (avg (fun x => book c x / 2)) := by rw [div_eq_mul_inv, ← avg_right]; rfl
    _ ≤ _ := (exp_avg _).trans (avg_le ht)
    _ = ∑ k, avg (fun x => h x k) := avg_finset univ h
    _ ≤ ∑ _ : Option K, (1:ℝ) := sum_le_sum fun _ _ => exp_score _
    _ ≤ _ := by simpa using hsize

end Gain
