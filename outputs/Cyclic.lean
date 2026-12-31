/-
A strict-interior counterexample to Javaheri's dimension prediction.
Lean 4.36.0 with mathlib. This file is independent of the analytic
large-dimension result. The witnesses and both maxima are proved here.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

open Finset Real

namespace CyclicArrangement

/-- For n > 0 only the first n values of x are used.  All n-tuples
    admit an extension to such a sequence. -/
def Valid (a b : ℝ) (n : ℕ) : Prop :=
  1 ≤ n ∧ ∀ x : ℕ → ℝ, (∀ i, 0 ≤ x i) →
    (∑ i ∈ range n, x i) *
      (∑ i ∈ range n, (x i) ^ a * (x ((i+1)%n)) ^ b) ≤
    (∑ i ∈ range n, (x i) ^ ((a+b+1)/2)) ^ 2

/-- The dimension condition in Theorem 1.2. -/
def Predicted (a b : ℝ) (n : ℕ) : Prop :=
  n = 1 ∨ (2 ≤ n ∧ (a+b-1)^2 ≤ 8*a*b*(sin (π/(n:ℝ)))^2)

def ok (x : ℕ → ℝ) (n : ℕ) : Prop :=
  (∑ i ∈ range n, x i) *
      (∑ i ∈ range n, (x i)^2 * (x ((i+1)%n))^9) ≤
    (∑ i ∈ range n, (x i)^6)^2

lemma valid_iff (n : ℕ) : Valid 2 9 n ↔
    1 ≤ n ∧ ∀ x : ℕ → ℝ, (∀ i, 0 ≤ x i) → ok x n := by
  have h2 (x : ℝ) : x ^ (2 : ℝ) = x ^ (2 : ℕ) := by
    simp
  have h9 (x : ℝ) : x ^ (9 : ℝ) = x ^ (9 : ℕ) := by
    simp
  have h6 (x : ℝ) : x ^ ((2 + 9 + 1) / 2 : ℝ) = x ^ (6 : ℕ) := by
    rw [show ((2+9+1)/2:ℝ) = ((6:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  simp only [Valid, ok, h2, h9, h6]

lemma two_ordered (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    (x+y)*(x^2*y^9+y^2*x^9) ≤ (x^6+y^6)^2 := by
  let d := y - x
  have hd : 0 ≤ d := sub_nonneg.mpr hxy
  have e : y = x+d := by dsimp [d]; ring
  rw [e, ← sub_nonneg]
  have eqn :
      (x^6+(x+d)^6)^2 - (x+(x+d))*(x^2*(x+d)^9+(x+d)^2*x^9) =
        11*x^10*d^2 + 55*x^9*d^3 + 189*x^8*d^4 + 426*x^7*d^5 +
        632*x^6*d^6 + 636*x^5*d^7 + 441*x^4*d^8 + 209*x^3*d^9 +
        65*x^2*d^10 + 12*x*d^11 + d^12 := by ring
  rw [eqn]
  positivity

lemma two (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x+y)*(x^2*y^9+y^2*x^9) ≤ (x^6+y^6)^2 := by
  rcases le_total x y with h|h
  · exact two_ordered x y hx h
  · simpa only [add_comm y x, add_comm (y^2*x^9) (x^2*y^9), add_comm (y^6) (x^6)]
      using two_ordered y x hy h

theorem valid_two : Valid 2 9 2 := by
  rw [valid_iff]
  refine ⟨by decide, fun x hx => ?_⟩
  norm_num [ok, Finset.sum_range_succ]
  exact two (x 0) (x 1) (hx 0) (hx 1)

def witness (i : ℕ) : ℝ := (i:ℝ)+5

theorem exact_gap :
    (∑ i ∈ range 3, witness i) *
      (∑ i ∈ range 3, (witness i)^2 * (witness ((i+1)%3))^9) -
    (∑ i ∈ range 3, (witness i)^6)^2 = 31951886 := by
  norm_num [witness, sum_range_succ]

theorem invalid_three : ¬ Valid 2 9 3 := by
  rw [valid_iff]
  intro h
  have ex := h.2 witness (by intro i; unfold witness; positivity)
  unfold ok at ex
  linarith only [ex, exact_gap]

/-- Positive prefix followed by zeroes. The three nonwrap terms alone
    suffice in every dimension at least four. -/
def block (i : ℕ) : ℝ := if i = 0 then 2 else
  if i = 1 then 3 else if i = 2 then 3 else if i = 3 then 2 else 0

lemma block_nonneg (i : ℕ) : 0 ≤ block i := by
  unfold block
  split_ifs <;> norm_num

lemma block_zero {i : ℕ} (h : 4 ≤ i) : block i = 0 := by
  simp [block, show i ≠ 0 by omega, show i ≠ 1 by omega,
    show i ≠ 2 by omega, show i ≠ 3 by omega]

lemma sum_block {n : ℕ} (hn : 4 ≤ n) :
    ∑ i ∈ range n, block i = 10 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [sum_range_add]
  have hz : ∑ i ∈ range k, block (4+i) = 0 :=
    sum_eq_zero (fun i _ => block_zero (by omega))
  rw [hz]
  norm_num [sum_range_succ, block]

lemma sixth_block {n : ℕ} (hn : 4 ≤ n) :
    ∑ i ∈ range n, (block i)^6 = 1586 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [sum_range_add]
  have hz : ∑ i ∈ range k, (block (4+i))^6 = 0 := by
    apply sum_eq_zero
    intro i _
    rw [block_zero (by omega : 4 ≤ 4+i)]
    norm_num
  rw [hz]
  norm_num [sum_range_succ, block]

theorem invalid_ge_four {n : ℕ} (hn : 4 ≤ n) : ¬ Valid 2 9 n := by
  rw [valid_iff]
  intro h
  have hx := h.2 block block_nonneg
  unfold ok at hx
  rw [sum_block hn, sixth_block hn] at hx
  let u : ℕ → ℝ := fun i => (block i)^2 * (block ((i+1)%n))^9
  have hp : ∑ i ∈ range 3, u i ≤ ∑ i ∈ range n, u i := by
    apply sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
    exact fun i _ _ => mul_nonneg (sq_nonneg _) (pow_nonneg (block_nonneg _) _)
  have hl : 1586^2 < (10:ℝ) * ∑ i ∈ range 3, u i := by
    norm_num [u, sum_range_succ, Nat.mod_eq_of_lt (by omega : 1 < n),
      Nat.mod_eq_of_lt (by omega : 2 < n), Nat.mod_eq_of_lt (by omega : 3 < n), block]
  exact (not_lt_of_ge hx) (hl.trans_le (mul_le_mul_of_nonneg_left hp (by norm_num)))

theorem true_max : IsGreatest {n : ℕ | Valid 2 9 n} 2 := by
  refine ⟨valid_two, ?_⟩
  intro n hn
  change Valid 2 9 n at hn
  by_contra h
  rcases show n = 3 ∨ 4 ≤ n by omega with h3|h4
  · subst n; exact invalid_three hn
  · exact invalid_ge_four h4 hn

theorem strict_test :
    ((2:ℝ)+9-1)^2 < 8*2*9*(sin (π/3))^2 := by
  rw [Real.sq_sin_pi_div_three]
  norm_num

theorem predicted_max : IsGreatest {n : ℕ | Predicted 2 9 n} 3 := by
  refine ⟨Or.inr ⟨by decide, ?_⟩, ?_⟩
  · simpa only [Nat.cast_ofNat] using strict_test.le
  intro n hn
  by_contra h
  have h4 : 4 ≤ n := by omega
  have hr : (4:ℝ) ≤ (n:ℝ) := by exact_mod_cast h4
  have hp : π / (n:ℝ) ≤ π / 4 :=
    div_le_div_of_nonneg_left pi_pos.le (by norm_num) hr
  have h0 : 0 ≤ π / (n:ℝ) := by positivity
  have hs : sin (π / (n:ℝ)) ≤ sin (π/4) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith [pi_pos]) hp
  have hs0 := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [pi_pos])
  have hsq : (sin (π / (n:ℝ)))^2 ≤ 1/2 := by
    calc
      _ ≤ (sin (π / 4))^2 := pow_le_pow_left₀ hs0 hs _
      _ = 1/2 := by rw [Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  change Predicted 2 9 n at hn
  rcases hn with hn|⟨_,hn⟩
  · omega
  · linarith only [hsq, hn]

/-- This includes the original universal quantifiers over all dimensions
    and all real exponents, using explicit greatest-element predicates. -/
def Conjecture13 : Prop := ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b ≠ 1 →
  ∃ n : ℕ, IsGreatest {m : ℕ | Valid a b m} n ∧
             IsGreatest {m : ℕ | Predicted a b m} n

theorem refutation : ¬ Conjecture13 := by
  intro h
  obtain ⟨n, hv, hp⟩ := h 2 9 (by norm_num) (by norm_num) (by norm_num)
  have h2 := hv.unique true_max
  have h3 := hp.unique predicted_max
  omega

#print axioms true_max
#print axioms predicted_max
#print axioms refutation

end CyclicArrangement

