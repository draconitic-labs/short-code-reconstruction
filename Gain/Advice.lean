module

public import Gain.Decision
public import Gain.Uniform
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Giving a fixed decoder a message about the training data
-/

@[expose] public section
noncomputable section
open Finset

namespace Gain

variable {A C T K J I W : Type*} [Fintype A] [DecidableEq A] [Fintype C] [Nonempty C]
    [Fintype T] [Fintype K] [Fintype J] [Fintype I] [DecidableEq J] [DecidableEq I]
    [Fintype W]

theorem tuple_moment (w : A → Center J I) :
    avg (fun x : A → Points J I => Real.exp ((∑ i, score (w i) (x i)) / 2)) ≤ 1 := by
  simp only [sum_div, Real.exp_sum]
  rw [avg_prod (fun i (y : Points J I) => Real.exp (score (w i) y / 2))]
  exact prod_le_one₀ (fun _ _ => avg_nonneg fun _ => (Real.exp_pos _).le)
    (fun _ _ => exp_score _)

theorem tuple_cover (w : W → A → Center J I) (z : ℝ) :
    avg (fun x : A → Points J I => flag (∃ j, ∑ i, loss (w j i) (x i) ≤ z)) ≤
      Fintype.card W * Real.exp ((z - Fintype.card A * dim J I) / 2) := by
  let b := (z - Fintype.card A * dim J I) / 2
  let v (x : A → Points J I) (j : W) :=
    Real.exp ((∑ i, score (w j i) (x i)) / 2) * Real.exp b
  have hp (x : A → Points J I) :
      flag (∃ j, ∑ i, loss (w j i) (x i) ≤ z) ≤ ∑ j, v x j := by
    by_cases h : ∃ j, ∑ i, loss (w j i) (x i) ≤ z
    · rw [flag_true h]
      obtain ⟨j,hj⟩ := h
      apply le_trans _ (single_le_sum (f := v x) (fun _ _ => by unfold v; positivity) (mem_univ j))
      have he : (∑ i, score (w j i) (x i)) + ∑ i, loss (w j i) (x i) =
          Fintype.card A * dim J I := by
        simp [← sum_add_distrib, score_loss]
      unfold v b
      rw [← Real.exp_add, Real.one_le_exp_iff]
      linarith
    rw [flag_false h]
    exact sum_nonneg fun _ _ => by unfold v; positivity
  apply le_trans (avg_le hp)
  rw [avg_finset univ v]
  calc
    _ ≤ ∑ _ : W, Real.exp b := by
      apply sum_le_sum
      intro j _
      unfold v
      rw [avg_right]
      exact mul_le_of_le_one_left (Real.exp_pos _).le (tuple_moment (w j))
    _ = _ := by simp [b]

/-- A decoder indexed by public randomness c receives a single message in T
about the distribution and one label in K per point. Even if the encoder
knows the entire support tuple x, some x is covered with low probability. -/
theorem advice_bound (D : C → T → K → Center J I) (z : ℝ) :
    ∃ x : A → Points J I,
      avg (fun c => flag (∃ t : T, ∃ k : A → K, ∑ i, loss (D c t (k i)) (x i) ≤ z)) ≤
        Fintype.card T * (Fintype.card K : ℝ) ^ Fintype.card A *
          Real.exp ((z - Fintype.card A * dim J I) / 2) := by
  let g (x : A → Points J I) (c : C) :=
    flag (∃ t : T, ∃ k : A → K, ∑ i, loss (D c t (k i)) (x i) ≤ z)
  have hu (c : C) : avg (fun x => g x c) ≤
        Fintype.card T * (Fintype.card K : ℝ) ^ Fintype.card A *
          Real.exp ((z - Fintype.card A * dim J I) / 2) := by
    simpa [g, Prod.exists, Fintype.card_prod, Fintype.card_fun] using
      tuple_cover (fun (j : T × (A → K)) i => D c j.1 (j.2 i)) z
  obtain ⟨x,_,hx⟩ := exists_min_image univ (fun x => avg (g x)) univ_nonempty
  refine ⟨x, ?_⟩
  have hv := avg_le (fun y => hx y (mem_univ y))
  rw [avg_const, avg_swap g] at hv
  have ht := avg_le hu
  rw [avg_const] at ht
  exact hv.trans ht

end Gain
