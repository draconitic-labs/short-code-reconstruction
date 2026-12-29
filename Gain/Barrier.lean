module

public import Gain.Witness
public import Gain.Decision
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

/-!
# Lower bound for improper learning by statistical queries
-/

@[expose] public section
noncomputable section
open Finset

namespace Gain

variable {J I K : Type*} [Fintype I] [Fintype J] [Fintype K] [DecidableEq I] [DecidableEq J]
    [Nonempty I] [Nonempty J]

theorem dim_pos (J I : Type*) [Fintype I] [Fintype J] [Nonempty I] [Nonempty J] :
    0 < dim J I := by unfold dim; positivity

def bookTest (c : K → Center J I) : Test (Points J I) :=
  ⟨fun x => book c x / dim J I, fun x => by
    have hd := dim_pos J I
    rw [abs_of_nonneg (div_nonneg (book_zero _ _) hd.le), div_le_iff₀ hd, one_mul]
    exact book_le c x⟩

theorem fixed_book (F : Points J I → ℝ) {e b : ℝ}
    (hs : ∀ q : Test (Points J I), avg (fun u => (shift F u q.val - avg q.val)^2) ≤ e)
    (hb : 16 ≤ b)
    (W : Points J I → J → Center J I) (hw : ∀ u, b/4 ≤ shift F u (book (W u)))
    (c : K → Center J I) (hsize : (Fintype.card K : ℝ) + 1 ≤ Real.exp (b/32)) :
    avg (fun u => flag (shift F u (book (W u)) ≤ shift F u (book c) + 1)) ≤
      e / (b/(8 * dim J I))^2 := by
  let q := bookTest c
  have hd := dim_pos J I
  have h0 := avg_book c (b/16) (by rw [show b/16/2=b/32 by ring]; exact hsize)
  have hbpos : 0 < b := by linarith
  apply le_trans _ (tail (fun u => shift F u q.val - avg q.val)
    (show 0 < b/(8*dim J I) by positivity) (hs q))
  apply avg_le
  intro u
  by_cases h : shift F u (book (W u)) ≤ shift F u (book c) + 1
  · have he : shift F u q.val - avg q.val =
        (shift F u (book c) - avg (book c)) / dim J I := by
      simp only [q, bookTest, shift, div_eq_mul_inv, ← mul_assoc, avg_right, sub_mul]
    have h' : b/(8 * dim J I) ≤ |shift F u q.val - avg q.val| := by
      rw [he]
      apply le_trans _ (le_abs_self _)
      rw [← div_div]
      apply div_le_div_of_nonneg_right _ hd.le
      linarith [hw u]
    rw [flag_true h, flag_true h']
  rw [flag_false h]
  exact flag_nonneg _

/-- The null oracle simply integrates against independent fair signs. -/
def reference (J I : Type*) [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] :
    Oracle (Points J I) := fun q => avg q.val

def truth (F : Points J I → ℝ) (u : Points J I) : Oracle (Points J I) :=
  fun q => shift F u q.val

/-- Exact finite-sample-space bound. The learner outputs an arbitrary table
of `card K` centres, supplemented for free by zero. Its random seed is uniform
in `C`. Even the best encoding into its table is compared only to the
explicit, much smaller table `witness`, also supplemented by zero.

All gains are in sign units, so the slack of one corresponds to error
`1/dim J I` after scaling the vectors to the unit sphere. The entire oracle
is chosen before the learner draws its seed. -/
theorem sq_bound {C : Type*} [Fintype C] [Nonempty C]
    {a b : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/2)
    {m : ℕ} (ho : Odd m) (hm : (m:ℝ) + 1 ≤ b) (hb : 16 ≤ b)
    (hmass : (Fintype.card I : ℝ) * a^2 = b)
    (hbound : ((m:ℝ)+1) * (7*b)^m ≤ Fintype.card J)
    (hsize : (Fintype.card K : ℝ) + 1 ≤ Real.exp (b/32))
    (L : C → Oracle (Points J I) → K → Center J I) {n : ℕ} (h : ∀ c, Budget (L c) n)
    {t : ℝ} (ht : 0 < t) :
    let r := (Fintype.card J : ℝ)
    let F : Points J I → ℝ := blocks (density a r⁻¹ m)
    let e := (r⁻¹ * a^(m+1))^2
    ∃ (u : Points J I) (O : Oracle (Points J I)),
      (∀ x, 0 ≤ F (mask u x)) ∧
      avg (fun x => F (mask u x)) = 1 ∧
      (∀ q, |O q - shift F u q.val| ≤ t) ∧
      b / 4 ≤ shift F u (book (witness u a)) ∧
      avg (fun c => flag (shift F u (book (witness u a)) ≤ shift F u (book (L c O)) + 1)) ≤
        n * (e / t^2) + e / (b/(8*dim J I))^2 := by
  intro r F e
  have hr : 1 ≤ r := by
    unfold r
    exact_mod_cast (show 1 ≤ Fintype.card J from Fintype.card_pos)
  have hp : 0 < r := by linarith
  have hs (q : Test (Points J I)) :
      avg (fun u => (shift F u q.val - avg q.val)^2) ≤ e :=
    mean_square ha (by linarith) (inv_nonneg.mpr hp.le) (inv_le_one_of_one_le₀ hr) m q.val q.property
  have hw (u : Points J I) : b / 4 ≤ shift F u (book (witness u a)) :=
    planted u ha ha' ho b hm hmass hbound
  obtain ⟨u,hu⟩ := hard_instance (reference J I) (truth F) ht (sq_nonneg _) hs
    (fun u y => shift F u (book (witness u a)) ≤ shift F u (book y) + 1)
    (fun y => fixed_book F hs hb _ hw y hsize) L h
  refine ⟨u, reply (reference J I) (truth F) t u, ?_, ?_, reply_legal _ _ ht u, hw u, hu⟩
  · intro x
    apply prod_nonneg
    intro j _
    exact le_trans (mul_nonneg (by positivity) (tilt_nonneg ha (by linarith) _))
      (density_floor ha ha' ho b hm hmass hp hbound _)
  · rw [avg_mask]
    simp only [F, avg_blocks, avg_density, one_pow]

end Gain
