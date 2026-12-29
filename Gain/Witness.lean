module

public import Gain.Query
public import Gain.Uniform
public import Gain.Positive
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

/-!
# A short codebook in every planted instance
-/

@[expose] public section
noncomputable section
open Finset

namespace Gain

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- One centre parallel to the hidden signs in each block. -/
def witness (u : Points J I) (a : ℝ) (j : J) : Center J I :=
  fun k i => if k = j then a * sign (u j i) else 0

def blockGain (a : ℝ) (x : Cube I) :=
  2 * zed a x - (Fintype.card I : ℝ) * a^2

omit [DecidableEq I] in
theorem score_witness (u : Points J I) (a : ℝ) (j : J) (x : Points J I) :
    score (witness u a j) (mask u x) = blockGain a (x j) := by
  unfold score
  rw [sum_eq_single_of_mem j (mem_univ j)]
  · have h (b c : Bool) :
        2 * (a * sign b) * sign (b ^^ c) - (a * sign b)^2 = 2 * a * sign c - a^2 := by
      rw [sign_xor, mul_pow, pow_two (sign _), sq_sign]
      calc
        _ = 2*a*sign c*(sign b * sign b) - a^2 := by ring
        _ = _ := by rw [sq_sign, mul_one]
    simp only [witness, mask, ↓reduceIte, h, sum_sub_distrib, ← mul_sum, sum_const,
      nsmul_eq_mul, card_univ, blockGain, zed]
    ring
  · intro k _ hk
    simp [witness, hk]

theorem avg_blockGain (a : ℝ) :
    avg (fun x : Cube I => tilt a x * blockGain a x) = Fintype.card I * a^2 := by
  have he (x : Cube I) : tilt a x * blockGain a x =
      2 * (zed a x * tilt a x) - ((Fintype.card I : ℝ) * a^2) * tilt a x := by
    unfold blockGain
    ring
  simp_rw [he]
  rw [avg_sub, avg_left, avg_left, avg_zed_tilt, avg_tilt]
  ring

omit [Fintype I] [DecidableEq I] in
theorem single_success (f g : J → ℝ) (hf : ∀ j, 0 ≤ f j) (hg : ∀ j, 0 ≤ g j) :
    (∑ j, f j * ∏ k ∈ univ.erase j, g k) ≤ ∏ j, (f j + g j) := by
  let W (s : Finset J) := (∏ i ∈ s, f i) * ∏ i ∈ sᶜ, g i
  have h (j : J) : f j * ∏ k ∈ univ.erase j, g k = W {j} := by
    simp [W, compl_eq_univ_sdiff, sdiff_singleton_eq_erase]
  rw [Fintype.prod_add]
  simp_rw [h]
  change _ ≤ ∑ s, W s
  have hi : Set.InjOn (fun j : J => ({j} : Finset J)) (univ : Finset J) :=
    fun _ _ _ _ eq => by simpa using eq
  rw [← sum_image (f := W) hi]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun s _ _ =>
    mul_nonneg (prod_nonneg fun j _ => hf j) (prod_nonneg fun j _ => hg j)

theorem one_block (F G : Cube I → ℝ) (j : J) :
    avg (fun x : Points J I => F (x j) * ∏ k ∈ univ.erase j, G (x k)) =
      avg F * (avg G)^(Fintype.card J - 1) := by
  let B (k : J) := if k = j then F else G
  have hb (x : Points J I) :
      F (x j) * ∏ k ∈ univ.erase j, G (x k) = ∏ k, B k (x k) := by
    rw [← mul_prod_erase _ _ (mem_univ j)]
    simp only [B, ↓reduceIte]
    congr 1
    exact prod_congr rfl fun k hk => by rw [ite_eq_right (mem_erase.mp hk).1]
  simp_rw [hb]
  rw [avg_prod B, ← mul_prod_erase _ _ (mem_univ j)]
  simp only [B, ↓reduceIte]
  congr 1
  calc
    _ = ∏ _k ∈ univ.erase j, avg G :=
      prod_congr rfl fun k hk => by rw [ite_eq_right (mem_erase.mp hk).1]
    _ = _ := by simp

/-- No inference of the latent mixture component is required. Nearest-centre
selection is at least as good in expectation as using a successful block. -/
theorem lower_book (F : Cube I → ℝ) (c : J → Center J I) (u : Points J I)
    (D : Cube I → ℝ) (f : Cube I → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hg : ∀ x, f x ≤ F x) (hs : ∀ x j, score (c j) (mask u x) = D (x j)) :
    (Fintype.card J : ℝ) * (avg (fun x => f x * D x) *
      (avg (fun x => F x - f x))^(Fintype.card J - 1)) ≤
      shift (blocks F) u (book c) := by
  unfold shift
  rw [← avg_mask _ u]
  simp only [mask_self]
  let W (x : Points J I) (j : J) :=
    f (x j) * ∏ k ∈ univ.erase j, (F (x k) - f (x k))
  have hw (x : Points J I) : ∑ j, W x j ≤ blocks F x := by
    simpa [W, blocks] using single_success (fun j => f (x j))
      (fun k => F (x k) - f (x k)) (fun j => hf _) (fun k => sub_nonneg.mpr (hg _))
  have hi (x : Points J I) :
      ∑ j, (f (x j) * D (x j)) * ∏ k ∈ univ.erase j, (F (x k) - f (x k))
      ≤ blocks F x * book c (mask u x) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (hw x) (book_zero _ _))
    rw [sum_mul]
    apply sum_le_sum
    intro j _
    have hn : 0 ≤ W x j := mul_nonneg (hf _)
      (prod_nonneg fun _ _ => sub_nonneg.mpr (hg _))
    rw [← hs x j]
    refine le_trans (b := W x j * score (c j) (mask u x)) ?_
      (mul_le_mul_of_nonneg_left (book_ge _ _ _) hn)
    unfold W
    exact le_of_eq (by ring)
  have le := avg_le hi
  rw [avg_finset] at le
  simp_rw [one_block (fun x => f x * D x) (fun x => F x - f x)] at le
  simpa only [sum_const, card_univ, nsmul_eq_mul] using le

theorem bernoulli_half {r : ℕ} (hr : 0 < r) :
    (1:ℝ)/2 ≤ (1 - 1/(2*(r:ℝ)))^(r-1) := by
  have h : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have hh : 0 < (r:ℝ) := by linarith
  have ht : (1:ℝ)/(2*r) ≤ 1/2 := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  rw [sub_eq_add_neg]
  apply le_trans _ (one_add_mul_le_pow (by linarith) (r-1))
  have h' : ((r-1 : ℕ) : ℝ) ≤ r := Nat.cast_le.mpr (Nat.sub_le _ _)
  field_simp
  linarith

variable [Nonempty J]

theorem planted (u : Points J I) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/2)
    {m : ℕ} (ho : Odd m) (b : ℝ) (hm : (m:ℝ) + 1 ≤ b)
    (hb : (Fintype.card I : ℝ) * a^2 = b)
    (hbound : ((m:ℝ)+1) * (7*b)^m ≤ Fintype.card J) :
    b/4 ≤ shift (blocks (density a (Fintype.card J : ℝ)⁻¹ m)) u (book (witness u a)) := by
  let r : ℝ := Fintype.card J
  have hr : 0 < r := by unfold r; positivity
  have h0 : 0 ≤ b := by rw [← hb]; positivity
  have h := lower_book (density a r⁻¹ m) (witness u a) u (blockGain a)
    (fun x => 1/(2*r) * tilt a x)
    (fun x => mul_nonneg (by positivity) (tilt_nonneg ha (by linarith) x))
    (density_floor ha ha' ho b hm hb hr hbound) (fun x j => score_witness u a j x)
  apply le_trans _ h
  simp only [mul_assoc, avg_left, avg_sub, avg_density, avg_tilt, avg_blockGain, mul_one, hb]
  have ht := bernoulli_half (r := Fintype.card J) Fintype.card_pos
  change b/4 ≤ r * (1/(2*r) * (b * (1 - 1/(2*r))^(Fintype.card J-1)))
  rw [← mul_assoc, show r * (1/(2*r)) = (1:ℝ)/2 by field_simp]
  change 1/2 ≤ (1 - 1/(2*r))^(Fintype.card J-1) at ht
  linarith [mul_le_mul_of_nonneg_left ht h0]

end Gain
