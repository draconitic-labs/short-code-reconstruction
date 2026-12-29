module

public import Gain.Scale
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

/-!
# Polynomial query budgets at explicit dimensions
-/

@[expose] public section
noncomputable section
open Finset

namespace Gain

variable {J I K C : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype C]
    [DecidableEq I] [DecidableEq J] [Nonempty I] [Nonempty J] [Nonempty C]

/-- Fix any polynomial exponent q. Every odd m ≥ 8q+7 gives a dimension
d = 2^(16m²) where success is at most 2/d for some input law and some
legal oracle. This theorem concerns statistical queries. -/
theorem polynomial_barrier {m q : ℕ} (ho : Odd m) (hm : 8*q+7 ≤ m)
    (hJ : Fintype.card J = rows m) (hI : Fintype.card I = width m)
    (hK : (Fintype.card K : ℝ) + 1 ≤ Real.exp (energy m/32))
    (L : C → Oracle (Points J I) → K → Center J I) {n : ℕ}
    (hs : ∀ c, Budget (L c) n) (hn : (n:ℝ) ≤ ambient m ^ q) :
    let F : Points J I → ℝ := blocks (density (bias m) (Fintype.card J : ℝ)⁻¹ m)
    ∃ (u : Points J I) (O : Oracle (Points J I)),
      (∀ x, 0 ≤ F (mask u x)) ∧
      avg (fun x => F (mask u x)) = 1 ∧
      (∀ test, |O test - shift F u test.val| ≤ (ambient m ^ q)⁻¹) ∧
      energy m / 4 ≤ shift F u (book (witness u (bias m))) ∧
      avg (fun c => flag (shift F u (book (witness u (bias m))) ≤
        shift F u (book (L c O)) + 1)) ≤ 2 / ambient m := by
  intro F
  obtain ⟨hd, ha, ha', he, hb, hm', hm0, hr⟩ := bounds (m := m) (by omega)
  have hdim : dim J I = ambient m := by
    rw [dim, ambient, hI, hJ, rows, width]
    push_cast
    rw [← pow_add, show 4*m*m+12*m*m = 16*m*m by ring]
  have hd0 : 0 < ambient m := by linarith
  rw [← hI] at hm0
  rw [← hJ] at hr
  obtain ⟨u,O,hpos,hmass,ht,hlo,hwin⟩ := sq_bound ha ha' ho hm' hb hm0 hr hK L hs
    (show 0 < (ambient m ^ q)⁻¹ by positivity)
  refine ⟨u,O,hpos,hmass,ht,hlo,hwin.trans ?_⟩
  rw [hdim]
  have h1 : 1 ≤ (Fintype.card J : ℝ) :=
    by exact_mod_cast (show 1 ≤ Fintype.card J from Fintype.card_pos)
  exact query_rate hd hb (sq_nonneg _)
    (error_power hm _ _ _ ha ha' he (by positivity) (inv_le_one_of_one_le₀ h1)) hn

end Gain
