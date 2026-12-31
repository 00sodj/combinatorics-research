import Mathlib.Tactic.GCongr
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat

/-! Deterministic product estimates for the interval allocation lemma.
The key estimate is a two-line recurrence for 1 - 2X + P, with no
probability space for an auxiliary Bernoulli experiment. -/

noncomputable section
open Finset
open scoped Classical
namespace FixedSpacing

variable {α : Type} {S T : Finset α} {i : α} {y z : α → ℝ}

def pairs (S : Finset α) (y : α → ℝ) : ℝ :=
  ((∑ i ∈ S, y i)^2 - ∑ i ∈ S, (y i)^2) / 2

lemma pairs_empty (y : α → ℝ) : pairs ∅ y = 0 := by simp [pairs]

lemma pairs_insert (hi : i ∉ S) (y : α → ℝ) :
    pairs (insert i S) y = pairs S y + y i * ∑ j ∈ S, y j := by
  rw [pairs,pairs,sum_insert hi,sum_insert hi]
  ring

lemma pairs_nn (hy : ∀ i ∈ S, 0 ≤ y i) : 0 ≤ pairs S y := by
  induction S using Finset.induction_on with
  | empty => rw [pairs_empty]
  | @insert i S hi ih =>
    have h : ∀ j ∈ S, 0 ≤ y j := fun j hj => hy j (mem_insert_of_mem hj)
    rw [pairs_insert hi]
    exact add_nonneg (ih h) (mul_nonneg (hy i (mem_insert_self ..)) (sum_nonneg h))

lemma pairs_le (y : α → ℝ) (S : Finset α) :
    pairs S y ≤ (∑ i ∈ S, y i)^2 / 2 := by
  unfold pairs
  exact div_le_div_of_nonneg_right
    (sub_le_self _ (sum_nonneg (fun _ _ => sq_nonneg _))) (by norm_num)

lemma pairs_mono (hy : ∀ i ∈ S, 0 ≤ y i) (hz : ∀ i ∈ S, y i ≤ z i) :
    pairs S y ≤ pairs S z := by
  induction S using Finset.induction_on with
  | empty => rw [pairs_empty,pairs_empty]
  | @insert i S hi ih =>
    have h1 : ∀ j ∈ S, 0 ≤ y j := fun j hj => hy j (mem_insert_of_mem hj)
    have h2 : ∀ j ∈ S, y j ≤ z j := fun j hj => hz j (mem_insert_of_mem hj)
    have hi' := mem_insert_self i S
    rw [pairs_insert hi,pairs_insert hi]
    exact add_le_add (ih h1 h2) (mul_le_mul (hz i hi') (sum_le_sum h2)
      (sum_nonneg h1) ((hy i hi').trans (hz i hi')))

lemma pairs_scale (S : Finset α) (c : ℝ) (y : α → ℝ) :
    pairs S (fun i => c * y i) = c^2 * pairs S y := by
  simp only [pairs,mul_pow,←mul_sum]
  ring

lemma prod_lower (hy : ∀ i ∈ S, 0 ≤ y i) :
    1 + ∑ i ∈ S, y i ≤ ∏ i ∈ S, (1 + y i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have h1 : ∀ j ∈ S, 0 ≤ y j := fun j hj => hy j (mem_insert_of_mem hj)
    have h2 := hy i (mem_insert_self i S)
    rw [sum_insert hi,prod_insert hi]
    nlinarith only [mul_nonneg h2 (sum_nonneg h1),
      mul_le_mul_of_nonneg_left (ih h1) (by linarith : 0 ≤ 1 + y i)]

lemma prod_union_bound (hy : ∀ i ∈ S, 0 ≤ y i) (hu : ∀ i ∈ S, y i ≤ 1) :
    1 - ∑ i ∈ S, y i ≤ ∏ i ∈ S, (1 - y i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have h1 : ∀ j ∈ S, 0 ≤ y j := fun j hj => hy j (mem_insert_of_mem hj)
    have h2 : ∀ j ∈ S, y j ≤ 1 := fun j hj => hu j (mem_insert_of_mem hj)
    have h3 := hy i (mem_insert_self i S)
    have h4 := sub_nonneg.mpr (hu i (mem_insert_self i S))
    rw [sum_insert hi,prod_insert hi]
    nlinarith only [mul_nonneg h3 (sum_nonneg h1),mul_le_mul_of_nonneg_left (ih h1 h2) h4]

lemma prod_factor (hy : ∀ i ∈ S, 0 ≤ y i) (hz : ∀ i ∈ S, 0 ≤ z i)
    {w : α → ℝ} (h : ∀ i ∈ S, y i * (1+z i) ≤ w i) :
    (∏ i ∈ S, y i) * (1 + ∑ i ∈ S, z i) ≤ ∏ i ∈ S, w i := by
  refine le_trans (mul_le_mul_of_nonneg_left (prod_lower hz) (prod_nonneg hy)) ?_
  rw [←prod_mul_distrib]
  exact prod_le_prod₀ (fun i hi => mul_nonneg (hy i hi) (by linarith [hz i hi])) h

def cubic (x : ℝ) := 1 + x + x^2/2 + x^3/6

lemma cubic_step {s u : ℝ} (hs : 0 ≤ s) (hu : 0 ≤ u) :
    cubic (u+s) * (1-u) ≤ cubic s := by
  have h : cubic s - cubic (u+s) * (1-u) =
      u*s^3/6 + u^2*((1+s)/2 + s^2/2) + u^3*(1/3+s/2) + u^4/6 := by
    unfold cubic
    ring
  rw [←sub_nonneg,h]
  positivity

lemma cubic_prod (hy : ∀ i ∈ S, 0 ≤ y i) (hu : ∀ i ∈ S, y i ≤ 1) :
    cubic (∑ i ∈ S, y i) * (∏ i ∈ S, (1 - y i)) ≤ 1 := by
  induction S using Finset.induction_on with
  | empty => simp [cubic]
  | @insert i S hi ih =>
    have h1 : ∀ j ∈ S, 0 ≤ y j := fun j hj => hy j (mem_insert_of_mem hj)
    have h2 : ∀ j ∈ S, y j ≤ 1 := fun j hj => hu j (mem_insert_of_mem hj)
    rw [sum_insert hi,prod_insert hi,←mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_right
      (cubic_step (sum_nonneg h1) (hy i (mem_insert_self i S)))
      (prod_nonneg (fun j hj => sub_nonneg.mpr (h2 j hj)))) (ih h1 h2)

lemma cubic_mono {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : cubic s ≤ cubic t := by
  unfold cubic
  gcongr

/-- A convenient rational replacement for an exponential tail estimate. -/
lemma sum_small (hy : ∀ i ∈ S, 0 ≤ y i) (hu : ∀ i ∈ S, y i ≤ 1)
    (hp : 24/100 ≤ ∏ i ∈ S, (1 - (1-1/10000)*y i)) :
    (∑ i ∈ S, y i) ≤ 3/2 := by
  have hn (i : α) (hi : i ∈ S) : 0 ≤ (1-1/10000)*y i :=
    mul_nonneg (by norm_num) (hy i hi)
  have hm (i : α) (hi : i ∈ S) : (1-1/10000)*y i ≤ 1 := by linarith [hu i hi]
  have h := cubic_prod hn hm
  rw [←mul_sum] at h
  by_contra! he
  have hc : 417/100 ≤ cubic ((1-1/10000) * ∑ i ∈ S, y i) :=
    le_trans (b := cubic ((1-1/10000)*(3/2))) (by norm_num [cubic])
      (cubic_mono (by norm_num) (by linarith))
  linarith only [h,mul_le_mul hc hp (by norm_num) (by linarith)]

def X (S : Finset α) (y : α → ℝ) := ∏ i ∈ S, (1-y i)
def P (S : Finset α) (y : α → ℝ) := ∏ i ∈ S, (1-2*y i)
def Y (S : Finset α) (y : α → ℝ) := 1-2*X S y+P S y

lemma X_nn (hu : ∀ i ∈ S, y i ≤ 1) : 0 ≤ X S y :=
  prod_nonneg (fun i hi => sub_nonneg.mpr (hu i hi))

lemma P_nn (hu : ∀ i ∈ S, y i ≤ 1/2) : 0 ≤ P S y :=
  prod_nonneg (fun i hi => by linarith [hu i hi])

lemma P_le_X (hy : ∀ i ∈ S, 0 ≤ y i) (hu : ∀ i ∈ S, y i ≤ 1/2) :
    P S y ≤ X S y :=
  prod_le_prod₀ (fun i hi => by linarith [hu i hi]) (fun i hi => by linarith [hy i hi])

lemma X_insert (hi : i ∉ S) (y : α → ℝ) : X (insert i S) y = (1-y i)*X S y := by
  unfold X
  rw [prod_insert hi]

lemma P_insert (hi : i ∉ S) (y : α → ℝ) : P (insert i S) y = (1-2*y i)*P S y := by
  unfold P
  rw [prod_insert hi]

lemma Y_insert (hi : i ∉ S) (y : α → ℝ) :
    Y (insert i S) y = Y S y + 2*y i*(X S y-P S y) := by
  unfold Y
  rw [X_insert hi,P_insert hi]
  ring

lemma Y_nn (hy : ∀ i ∈ S, 0 ≤ y i) (hu : ∀ i ∈ S, y i ≤ 1/2) :
    0 ≤ Y S y := by
  induction S using Finset.induction_on with
  | empty => norm_num [Y,X,P]
  | @insert i S hi ih =>
    have h1 : ∀ j ∈ S, 0 ≤ y j := fun j hj => hy j (mem_insert_of_mem hj)
    have h2 : ∀ j ∈ S, y j ≤ 1/2 := fun j hj => hu j (mem_insert_of_mem hj)
    rw [Y_insert hi]
    exact add_nonneg (ih h1 h2)
      (mul_nonneg (mul_nonneg (by norm_num) (hy i (mem_insert_self ..)))
        (sub_nonneg.mpr (P_le_X h1 h2)))

lemma X_P_gap (hy : ∀ i ∈ S, 0 ≤ y i) (hu : ∀ i ∈ S, y i ≤ 1/2)
    (hs : (∑ i ∈ S, y i) ≤ 3/2) (hx : 239/1000 ≤ X S y) :
    (∑ i ∈ S, y i) / 12 ≤ X S y - P S y := by
  have h : P S y * (1 + ∑ i ∈ S, y i) ≤ X S y := by
    unfold P X
    apply prod_factor (fun i hi => by linarith [hu i hi]) hy
    intro i _
    nlinarith [sq_nonneg (y i)]
  have h0 := sub_nonneg.mpr (P_le_X hy hu)
  have h1 := mul_le_mul_of_nonneg_left hs h0
  have h2 := mul_le_mul_of_nonneg_right hx (sum_nonneg hy)
  linarith only [h,h0,h1,h2,sum_nonneg hy]

theorem Y_lower (hy : ∀ i ∈ S, 0 ≤ y i) (hu : ∀ i ∈ S, y i ≤ 1/2)
    (hs : (∑ i ∈ S, y i) ≤ 3/2) (hx : 239/1000 ≤ X S y) :
    pairs S y / 6 ≤ Y S y := by
  induction S using Finset.induction_on with
  | empty => norm_num [Y,X,P,pairs]
  | @insert i S hi ih =>
    have h1 : ∀ j ∈ S, 0 ≤ y j := fun j hj => hy j (mem_insert_of_mem hj)
    have h2 : ∀ j ∈ S, y j ≤ 1/2 := fun j hj => hu j (mem_insert_of_mem hj)
    have hz := hy i (mem_insert_self i S)
    rw [sum_insert hi] at hs
    rw [X_insert hi] at hx
    have hs' : (∑ j ∈ S, y j) ≤ 3/2 := by linarith
    have hx' : 239/1000 ≤ X S y := by
      have hn := X_nn (y:=y) (S:=S) (fun j hj => by linarith [h2 j hj])
      linarith only [hx,mul_nonneg hz hn]
    rw [pairs_insert hi,Y_insert hi]
    linarith only [ih h1 h2 hs' hx',mul_le_mul_of_nonneg_left (X_P_gap h1 h2 hs' hx') hz]

/-- Increment of the slack upon adding one coordinate. -/
lemma recurrence (hi : i ∉ S) (y : α → ℝ) :
    (3*((insert i S).card:ℝ)/4-1/2)*Y (insert i S) y -
      (∑ j ∈ insert i S, y j) + (1-P (insert i S) y)/2 =
    ((3*(S.card:ℝ)/4-1/2)*Y S y - (∑ j ∈ S, y j) + (1-P S y)/2) +
      (3/4-y i)*Y S y + 3/2*((S.card:ℝ)-1)*y i*(X S y-P S y) := by
  rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,sum_insert hi,Y_insert hi,P_insert hi]
  unfold Y
  ring

theorem gap_core (hy : ∀ i ∈ S, 0 ≤ y i) (hu : ∀ i ∈ S, y i ≤ 1/2) :
    0 ≤ (3*(S.card:ℝ)/4-1/2)*Y S y - (∑ j ∈ S, y j) + (1-P S y)/2 := by
  induction S using Finset.induction_on with
  | empty => norm_num [Y,X,P]
  | @insert i S hi ih =>
    have h1 : ∀ j ∈ S, 0 ≤ y j := fun j hj => hy j (mem_insert_of_mem hj)
    have h2 : ∀ j ∈ S, y j ≤ 1/2 := fun j hj => hu j (mem_insert_of_mem hj)
    have hz := hy i (mem_insert_self i S)
    have hz' := hu i (mem_insert_self i S)
    rw [recurrence hi]
    refine add_nonneg (add_nonneg (ih h1 h2) (mul_nonneg (by linarith) (Y_nn h1 h2))) ?_
    by_cases hs : S.Nonempty
    · have hc : (1:ℝ) ≤ S.card := by exact_mod_cast Nat.succ_le_of_lt (card_pos.mpr hs)
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
        (sub_nonneg.mpr hc)) hz) (sub_nonneg.mpr (P_le_X h1 h2))
    rw [not_nonempty_iff_eq_empty.mp hs]
    simp [X,P]

#print axioms sum_small
#print axioms Y_lower
#print axioms gap_core
end FixedSpacing
