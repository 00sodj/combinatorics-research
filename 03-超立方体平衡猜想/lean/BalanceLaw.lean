import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.Tuple.Basic

/-!
Real-valued laws on finite sets.  We use natural logarithms.
The kernel after a zero-probability history can be arbitrary.
-/

noncomputable section
open Finset
open scoped Classical
namespace Balance

@[ext]
structure Law (α : Type) [Fintype α] where
  mass : α → ℝ
  nonneg : ∀ x, 0 ≤ mass x
  total : ∑ x, mass x = 1

namespace Law

variable {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]

def avg (w : Law α) (f : α → ℝ) : ℝ := ∑ x, w.mass x * f x

def entropy (w : Law α) : ℝ := w.avg fun x => - Real.log (w.mass x)

lemma avg_le (w : Law α) (f g : α → ℝ)
    (h : ∀ x, 0 < w.mass x → f x ≤ g x) : w.avg f ≤ w.avg g := by
  apply sum_le_sum
  intro x _
  rcases (w.nonneg x).eq_or_lt with hx | hx
  · simp [← hx]
  exact mul_le_mul_of_nonneg_left (h x hx) hx.le

lemma avg_add (w : Law α) (f g : α → ℝ) :
    w.avg (fun x => f x + g x) = w.avg f + w.avg g := by
  simp [avg, mul_add, sum_add_distrib]

lemma avg_smul (w : Law α) (c : ℝ) (f : α → ℝ) :
    w.avg (fun x => c * f x) = c * w.avg f := by
  simp only [avg, mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma avg_const (w : Law α) (c : ℝ) : w.avg (fun _ => c) = c := by
  rw [avg, ← sum_mul, w.total, one_mul]

lemma ext_avg {w t : Law α} (h : ∀ f, w.avg f = t.avg f) : w = t := by
  ext x
  simpa [avg] using h (fun i => if i = x then 1 else 0)

def map (w : Law α) (f : α → β) : Law β where
  mass y := ∑ x, if f x = y then w.mass x else 0
  nonneg _ := sum_nonneg fun x _ => by split <;> simp [w.nonneg]
  total := by rw [sum_comm]; simp [w.total]

lemma avg_map (w : Law α) (f : α → β) (g : β → ℝ) :
    (w.map f).avg g = w.avg (fun x => g (f x)) := by
  simp only [avg, map, sum_mul]
  rw [sum_comm]
  simp

lemma map_map (w : Law α) (f : α → β) (g : β → γ) :
    (w.map f).map g = w.map (fun x => g (f x)) := by
  apply ext_avg
  intro h
  simp only [avg_map]

lemma map_id (w : Law α) : w.map (fun x => x) = w := by
  exact ext_avg fun _ => avg_map _ _ _

lemma le_map (w : Law α) (f : α → β) (x : α) :
    w.mass x ≤ (w.map f).mass (f x) := by
  have h : ∀ y ∈ (univ : Finset α), 0 ≤ if f y = f x then w.mass y else 0 :=
    fun y _ => by split <;> simp [w.nonneg]
  simpa only [map, ite_true] using single_le_sum h (mem_univ x)

lemma exists_pos_of_map_pos (w : Law α) (f : α → β) (y : β)
    (h : 0 < (w.map f).mass y) : ∃ x, 0 < w.mass x ∧ f x = y := by
  by_contra! hn
  apply h.not_ge
  apply sum_nonpos
  intro x _
  split
  · exact le_of_not_gt (fun hx => hn x hx ‹_›)
  exact le_rfl

def expand (w : Law α) (k : α → Law β) : Law (α × β) where
  mass z := w.mass z.1 * (k z.1).mass z.2
  nonneg z := mul_nonneg (w.nonneg _) ((k _).nonneg _)
  total := by rw [Fintype.sum_prod_type]; simp [← mul_sum, total]

lemma avg_expand (w : Law α) (k : α → Law β) (f : α × β → ℝ) :
    (w.expand k).avg f = w.avg (fun x => (k x).avg (fun y => f (x,y))) := by
  simp only [avg, expand, Fintype.sum_prod_type, mul_sum, mul_assoc]

lemma map_fst_expand (w : Law α) (k : α → Law β) :
    (w.expand k).map Prod.fst = w := by
  apply ext_avg
  intro g
  simp only [avg_map, avg_expand, avg_const]

lemma map_expand (w : Law α) (k : α → Law β) (f : α → β → γ) :
    (w.expand k).map (fun z => (z.1, f z.1 z.2)) =
      w.expand (fun x => (k x).map (f x)) := by
  apply ext_avg
  intro g
  simp only [avg_map, avg_expand]

lemma fst_mass (w : Law (α × β)) (x : α) :
    (w.map Prod.fst).mass x = ∑ y, w.mass (x,y) := by
  simp only [map, Fintype.sum_prod_type]
  rw [sum_comm]
  simp

def cond (w : Law (α × β)) (x : α) : Law β where
  mass y := if (w.map Prod.fst).mass x = 0 then (w.map Prod.snd).mass y
    else w.mass (x,y) / (w.map Prod.fst).mass x
  nonneg y := by
    split
    · exact nonneg _ _
    exact div_nonneg (w.nonneg _) (nonneg _ _)
  total := by
    by_cases h : (w.map Prod.fst).mass x = 0
    · simp only [h, ite_true, total]
    simp only [h, ite_false, div_eq_mul_inv, ← sum_mul]
    rw [← fst_mass, mul_inv_cancel₀ h]

lemma mass_eq (w : Law (α × β)) (x : α) (y : β) :
    w.mass (x,y) = (w.map Prod.fst).mass x * (w.cond x).mass y := by
  simp only [cond]
  split
  · rename_i h
    have hxy : w.mass (x,y) ≤ (w.map Prod.fst).mass x := w.le_map _ _
    rw [h] at hxy
    rw [h, zero_mul]
    exact le_antisymm hxy (w.nonneg _)
  exact (mul_div_cancel₀ _ ‹_›).symm

lemma expand_cond (w : Law (α × β)) :
    (w.map Prod.fst).expand w.cond = w := by
  ext ⟨x,y⟩
  exact (mass_eq _ _ _).symm

lemma entropy_expand (w : Law α) (k : α → Law β) :
    (w.expand k).entropy = w.entropy + w.avg (fun x => (k x).entropy) := by
  unfold entropy
  rw [avg_expand, ← avg_add]
  unfold avg
  apply sum_congr rfl
  intro x _
  by_cases hx : w.mass x = 0
  · simp [hx]
  apply congrArg (w.mass x * ·)
  dsimp only
  rw [← avg_const (k x) (- Real.log (w.mass x)), avg, ← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  by_cases hy : (k x).mass y = 0
  · simp [hy]
  change _ * -Real.log (w.mass x * (k x).mass y) = _
  rw [Real.log_mul hx hy, neg_add, mul_add]

lemma entropy_map_equiv (w : Law α) (e : α ≃ β) :
    (w.map e).entropy = w.entropy := by
  unfold entropy
  rw [avg_map]
  apply congrArg w.avg
  funext x
  simp [map, e.injective.eq_iff]

/-- Cross entropy dominates entropy, provided the second law has the needed support. -/
lemma entropy_le_cross (w t : Law α) (h : ∀ x, 0 < w.mass x → 0 < t.mass x) :
    w.entropy ≤ w.avg (fun x => -Real.log (t.mass x)) := by
  suffices w.entropy - w.avg (fun x => -Real.log (t.mass x)) ≤
      (∑ x, t.mass x) - ∑ x, w.mass x by
    rw [t.total, w.total] at this
    linarith
  unfold entropy avg
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  apply sum_le_sum
  intro x _
  rcases (w.nonneg x).eq_or_lt with hw | hw
  · simp [← hw, t.nonneg]
  have ht := h x hw
  have hl := Real.log_le_sub_one_of_pos (div_pos ht hw)
  rw [Real.log_div ht.ne' hw.ne'] at hl
  have he := mul_le_mul_of_nonneg_left hl hw.le
  rw [mul_sub, mul_sub, mul_div_cancel₀ _ hw.ne', mul_one] at he
  linarith

lemma entropy_chain (t : Law (α × β)) : t.entropy = (t.map Prod.fst).entropy +
    t.avg (fun z => -Real.log ((t.cond z.1).mass z.2)) := by
  have hc := entropy_expand (t.map Prod.fst) t.cond
  have he := avg_expand (t.map Prod.fst) t.cond (fun z => -Real.log ((t.cond z.1).mass z.2))
  rw [expand_cond] at he hc
  rw [he]
  exact hc

/-- Entropy gained on appending a random letter cannot decrease when the observer
sees only a function of the previous history. -/
lemma entropy_coarsen (w : Law α) (k : α → Law β) (f : α → γ) :
    (w.map f).entropy + w.avg (fun x => (k x).entropy) ≤
        ((w.expand k).map (fun z => (f z.1, z.2))).entropy := by
  let t := (w.expand k).map (fun z => (f z.1, z.2))
  have hf : t.map Prod.fst = w.map f := by
    apply ext_avg
    intro g
    simp only [t, avg_map, avg_expand, avg_const]
  change _ ≤ t.entropy
  rw [entropy_chain t, hf]
  apply add_le_add le_rfl
  dsimp only [t]
  rw [avg_map, avg_expand]
  apply avg_le
  intro x hx
  apply entropy_le_cross (k x) (t.cond (f x))
  intro y hy
  have hpos : 0 < t.mass (f x,y) :=
    lt_of_lt_of_le (show 0 < (w.expand k).mass (x,y) from mul_pos hx hy) (le_map (w.expand k) (fun z => (f z.1,z.2)) (x,y))
  rw [mass_eq] at hpos
  exact pos_of_mul_pos_right hpos ((t.map Prod.fst).nonneg (f x))

#print axioms Balance.Law.entropy_expand
#print axioms Balance.Law.entropy_le_cross
#print axioms Balance.Law.entropy_coarsen

end Law
end Balance
