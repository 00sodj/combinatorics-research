import BalanceGain
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Project the hard-core law from both parities to a single parity. -/

noncomputable section
open Finset
open scoped Classical
namespace Balance

namespace Law

variable {α β : Type} [Fintype α] [Fintype β]

/-- Data processing for projection onto the first block of coordinates. -/
lemma div_fst (w μ : Law (α × β)) (h : ∀ z, 0 < w.mass z → 0 < μ.mass z) :
    (w.map Prod.fst).div (μ.map Prod.fst) ≤ w.div μ := by
  have hc : w.avg (fun z => -Real.log (μ.mass z)) =
      (w.map Prod.fst).avg (fun x => -Real.log ((μ.map Prod.fst).mass x)) +
      w.avg (fun z => -Real.log ((μ.cond z.1).mass z.2)) := by
    rw [avg_map, ← avg_add]
    unfold avg
    apply sum_congr rfl
    rintro ⟨x,y⟩ _
    rcases (w.nonneg (x,y)).eq_or_lt with hw | hw
    · simp [← hw]
    have hm := h (x,y) hw
    have hf : 0 < (μ.map Prod.fst).mass x := lt_of_lt_of_le hm (μ.le_map Prod.fst (x,y))
    rw [mass_eq] at hm
    have hk := pos_of_mul_pos_right hm hf.le
    dsimp only
    rw [μ.mass_eq, Real.log_mul hf.ne' hk.ne', neg_add]
  have he (g : α × β → ℝ) :
      w.avg g = (w.map Prod.fst).avg (fun x => (w.cond x).avg (fun y => g (x,y))) := by
    have ha := avg_expand (w.map Prod.fst) w.cond g
    rw [expand_cond] at ha
    exact ha
  have hb : w.avg (fun z => -Real.log ((w.cond z.1).mass z.2)) ≤
      w.avg (fun z => -Real.log ((μ.cond z.1).mass z.2)) := by
    rw [he, he (fun z => -Real.log ((μ.cond z.1).mass z.2))]
    apply avg_le
    intro x hx
    apply entropy_le_cross (w.cond x) (μ.cond x)
    intro y hy
    have hm := h (x,y) (by rw [mass_eq]; exact mul_pos hx hy)
    rw [mass_eq] at hm
    exact pos_of_mul_pos_right hm ((μ.map Prod.fst).nonneg x)
  unfold Law.div
  rw [hc, w.entropy_chain]
  linarith only [hb]

end Law

variable {n m : ℕ}

/-- E i j means that opposite-side site i is adjacent to first-side site j. -/
def Fits (E : Fin m → Fin n → Prop) (z : Bits n × Bits m) : Prop :=
  ∀ i, z.2 i = true → Vacant (E i) z.1

def site (E : Fin m → Fin n → Prop) (x : Bits n) (t : ℝ) (i : Fin m) (b : Bool) : ℝ :=
  if b then (if Vacant (E i) x then Real.exp t else 0) else 1

lemma site_weight {E : Fin m → Fin n → Prop} (x : Bits n) (y : Bits m) (t : ℝ)
    (h : Fits E (x,y)) : ∏ i, site E x t i (y i) = Real.exp (t * count y) := by
  rw [count, mul_sum, Real.exp_sum]
  apply prod_congr rfl
  intro i _
  cases he : y i with
  | false => simp [site]
  | true => simp [site, h i he]

lemma site_zero {E : Fin m → Fin n → Prop} (x : Bits n) (y : Bits m) (t : ℝ)
    (h : ¬Fits E (x,y)) : ∏ i, site E x t i (y i) = 0 := by
  unfold Fits at h
  push Not at h
  obtain ⟨i,hi,hb⟩ := h
  apply prod_eq_zero (mem_univ i)
  change y i = true at hi
  change ¬Vacant (E i) x at hb
  simp [site, hi, hb]

lemma site_sum (E : Fin m → Fin n → Prop) (x : Bits n) (t : ℝ) :
    (∑ y : Bits m, ∏ i, site E x t i (y i)) =
      Real.exp (Real.log (1 + Real.exp t) * available E x) := by
  rw [← Fintype.prod_sum (site E x t), available, mul_sum, Real.exp_sum]
  apply prod_congr rfl
  intro i _
  by_cases h : Vacant (E i) x
  · have ht : 0 < 1 + Real.exp t := add_pos zero_lt_one (Real.exp_pos _)
    simp [site, h, value, Real.exp_log ht, add_comm]
  simp [site, h, value]

def bipScore (t : ℝ) (z : Bits n × Bits m) : ℝ := t * (count z.1 + count z.2)

lemma factor_mass {E : Fin m → Fin n → Prop} {t C : ℝ} {μ : Law (Bits n × Bits m)}
    (h : μ.Gibbs (Fits E) (bipScore t) C) (x : Bits n) (y : Bits m) :
    μ.mass (x,y) = Real.exp (t * count x - C) * ∏ i, site E x t i (y i) := by
  by_cases hf : Fits E (x,y)
  · rw [site_weight x y t hf, ← Real.exp_add]
    have he := Real.exp_log ((h _).1.mpr hf)
    rw [(h _).2 hf] at he
    rw [← he]
    congr 1
    unfold bipScore
    ring
  rw [site_zero x y t hf, mul_zero]
  exact le_antisymm (le_of_not_gt (fun hp => hf ((h _).1.mp hp))) (μ.nonneg _)

/-- Integrating the opposite side gives an additive log-weight of
log(1+exp t) for each available site. -/
theorem marginal_gibbs {E : Fin m → Fin n → Prop} {t C : ℝ} {μ : Law (Bits n × Bits m)}
    (h : μ.Gibbs (Fits E) (bipScore t) C) :
    (μ.map Prod.fst).Gibbs (fun _ => True) (score E t (Real.log (1 + Real.exp t))) C := by
  intro x
  have hm : (μ.map Prod.fst).mass x =
      Real.exp (score E t (Real.log (1 + Real.exp t)) x - C) := by
    rw [Law.fst_mass]
    simp only [factor_mass h x]
    rw [← mul_sum, site_sum, ← Real.exp_add, score]
    congr 1
    ring
  rw [hm, Real.log_exp]
  exact ⟨iff_of_true (Real.exp_pos _) trivial, fun _ => rfl⟩

/-- One-sided sorting, with the budget measured using the original full laws. -/
theorem one_side_sort {E : Fin m → Fin n → Prop} {t C : ℝ}
    {u v μ : Law (Bits n × Bits m)} (h : μ.Gibbs (Fits E) (bipScore t) C)
    (hu : ∀ z, 0 < u.mass z → Fits E z) (hv : ∀ z, 0 < v.mass z → Fits E z) :
    Real.log (1 + Real.exp t) *
      (ordered n (u.map Prod.fst) (v.map Prod.fst)).avg (gain E) ≤ u.div μ + v.div μ := by
  apply (gain_bound (marginal_gibbs h) _ _).trans
  exact add_le_add (Law.div_fst u μ fun z hz => (h z).1.mpr (hu z hz))
    (Law.div_fst v μ fun z hz => (h z).1.mpr (hv z hz))

#print axioms Balance.Law.div_fst
#print axioms Balance.marginal_gibbs
#print axioms Balance.one_side_sort

end Balance
