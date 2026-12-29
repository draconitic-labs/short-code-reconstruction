module

public import Gain.Mean
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

/-!
# Adaptive statistical queries over a finite sample space
-/

@[expose] public section
noncomputable section
open Finset

namespace Gain

open Classical

def flag (P : Prop) : ℝ := if P then 1 else 0

@[simp] theorem flag_true {P : Prop} (h : P) : flag P = 1 := ite_eq_left h
@[simp] theorem flag_false {P : Prop} (h : ¬P) : flag P = 0 := ite_eq_right h
theorem flag_nonneg (P : Prop) : 0 ≤ flag P := by unfold flag; split <;> norm_num
theorem flag_le (P : Prop) : flag P ≤ 1 := by unfold flag; split <;> norm_num

/-- One expectation of a function bounded in absolute value by one. -/
abbrev Test (X : Type*) := {f : X → ℝ // ∀ x, |f x| ≤ 1}
abbrev Oracle (X : Type*) := Test X → ℝ

/-- A deterministic strategy may stop early. Its next step can depend on
the exact real answer to the previous query. -/
inductive Budget {X B : Type*} : (Oracle X → B) → ℕ → Prop where
  | done (b : B) (n : ℕ) : Budget (fun _ => b) n
  | ask {n : ℕ} (t : Test X) (k : ℝ → Oracle X → B)
      (sub : ∀ y, Budget (k y) n) : Budget (fun o => k (o t) o) (n+1)

variable {X V B C : Type*} [Fintype V] [Fintype C]

theorem tail (f : V → ℝ) {a t : ℝ} (ht : 0 < t)
    (hf : avg (fun v => (f v)^2) ≤ a) :
    avg (fun v => flag (t ≤ |f v|)) ≤ a/t^2 := by
  rw [le_div_iff₀ (by positivity), ← avg_right]
  apply le_trans _ hf
  apply avg_le
  intro v
  by_cases h : t ≤ |f v|
  · rw [flag_true h, one_mul]
    exact sq_le_sq.mpr (by rwa [abs_of_pos ht])
  rw [flag_false h, zero_mul]
  exact sq_nonneg _

/-- Answer with the reference expectation whenever tolerance allows. -/
def reply (O : Oracle X) (F : V → Oracle X) (t : ℝ) (u : V) : Oracle X :=
  fun q => if |F u q - O q| ≤ t then O q else F u q

omit [Fintype V] in
theorem reply_legal (O : Oracle X) (F : V → Oracle X) {t : ℝ} (ht : 0 < t)
    (u : V) (q : Test X) : |reply O F t u q - F u q| ≤ t := by
  unfold reply
  split
  next h => rwa [abs_sub_comm]
  next => simpa using ht.le

theorem divergence (O : Oracle X) (F : V → Oracle X) {t a : ℝ} (ht : 0 < t)
    (ha : 0 ≤ a) (hs : ∀ q, avg (fun u => (F u q - O q)^2) ≤ a)
    {L : Oracle X → B} {n : ℕ} (h : Budget L n) :
    avg (fun u => flag (L (reply O F t u) ≠ L O)) ≤ n * (a/t^2) := by
  induction h with
  | done b n =>
    simp only [ne_eq, not_true_eq_false, flag_false (not_false), avg_zero]
    positivity
  | @ask n q k _ ih =>
    have hq := tail (fun u => F u q - O q) ht (hs q)
    have hc (u : V) : flag (k (reply O F t u q) (reply O F t u) ≠ k (O q) O) ≤
        flag (t ≤ |F u q - O q|) + flag (k (O q) (reply O F t u) ≠ k (O q) O) := by
      by_cases hn : t ≤ |F u q - O q|
      · rw [flag_true hn]
        exact (flag_le _).trans (le_add_of_nonneg_right (flag_nonneg _))
      have he : reply O F t u q = O q := ite_eq_left (le_of_not_ge hn)
      rw [he]
      exact le_add_of_nonneg_left (flag_nonneg _)
    apply le_trans (avg_le hc)
    rw [avg_add, Nat.cast_succ]
    linarith [ih (O q)]

/-- A fixed output that beats the reference bound must itself distinguish.
Average over the learner's random seed and choose one hard instance. -/
theorem hard_instance [Nonempty V]
    (O : Oracle X) (F : V → Oracle X) {t a : ℝ} (ht : 0 < t)
    (ha : 0 ≤ a) (hs : ∀ q, avg (fun u => (F u q - O q)^2) ≤ a)
    (win : V → B → Prop) {b : ℝ} (hw : ∀ y, avg (fun u => flag (win u y)) ≤ b)
    (L : C → Oracle X → B) {n : ℕ} (h : ∀ c, Budget (L c) n) [Nonempty C] :
    ∃ u, avg (fun c => flag (win u (L c (reply O F t u)))) ≤ n * (a/t^2) + b := by
  let g (u : V) (c : C) := flag (win u (L c (reply O F t u)))
  have h1 (c : C) : avg (fun u => g u c) ≤ n * (a/t^2) + b := by
    apply le_trans (b := avg (fun u => flag (L c (reply O F t u) ≠ L c O) + flag (win u (L c O)))) _
    · rw [avg_add]
      exact add_le_add (divergence O F ht ha hs (h c)) (hw _)
    apply avg_le
    intro u
    by_cases hne : L c (reply O F t u) ≠ L c O
    · rw [flag_true hne]
      exact (flag_le _).trans (le_add_of_nonneg_right (flag_nonneg _))
    unfold g
    rw [not_ne_iff.mp hne]
    exact le_add_of_nonneg_left (flag_nonneg _)
  obtain ⟨u,_,hu⟩ := exists_min_image univ (fun u => avg (g u)) univ_nonempty
  refine ⟨u, ?_⟩
  have hav := avg_le (fun v : V => hu v (mem_univ v))
  rw [avg_const, avg_swap g] at hav
  have hav' := avg_le h1
  rw [avg_const] at hav'
  exact hav.trans hav'

end Gain
