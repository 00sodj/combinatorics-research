import TraceConstruction

open Finset
open scoped Classical
noncomputable section
namespace TwoTraces
variable {α β : Type*} [Fintype α] [Fintype β]

variable {s r : ℕ}

/-- The full finite optimum written using ordinary binomial coefficients.
The left and right part sizes are 2s+1 and 2r+1.  The chosen exceptional
set has x left inclusions and y right omissions. -/
def formula (s r x y : ℕ) :=
  ∑ i ∈ range (min s r + 1), score ((2*s+1).choose (s-i))
    ((2*r+1).choose (r-i)) (forced (2*s+1) x (s-i)) (forced (2*r+1) y (r-i))

theorem best_card (h : Frame α β s r) (W : Member α β) :
    (best s r W).card = formula s r (X W).card (Y W).card := by
  rw [total h (best_middle s r W)]
  unfold formula
  refine sum_congr rfl fun i hi => ?_
  rw [best_amount h W (Nat.le_of_lt_succ (mem_range.mp hi))]
  simp only [valueAt,card_lev,card_cone,h.left,h.right]

/-- Compare all layers, and force the actual family in every equality case. -/
theorem optimal_unique (h : Frame α β s r) {F : Fam α β} {W : Member α β}
    (mF : Middle s r F) (hF : Meets F) (hw : W ∈ F) (hx : (X W).card ≤ s) :
    F.card ≤ (best s r W).card ∧
      (F.card = (best s r W).card ↔ F = best s r W) := by
  have eh := balance h (mF W hw)
  have l : 2*(X W).card < Fintype.card α := by rw [h.left]; omega
  have u : 2*(Y W).card < Fintype.card β := by rw [h.right]; omega
  have partial_order (i : ℕ) := layer_opt hF hw l u
    (show 2*(s-i) < Fintype.card α by rw [h.left]; omega)
    (show 2*(r-i) < Fintype.card β by rw [h.right]; omega)
  let G := best s r W
  have bound (i : ℕ) (hi : i ∈ range (min s r + 1)) :
      amount F (s-i) (r-i) ≤ amount G (s-i) (r-i) := by
    rw [show G = best s r W from rfl, best_amount h W (Nat.le_of_lt_succ (mem_range.mp hi))]
    exact (partial_order i).1
  have sumF := total h mF
  have sumG := total h (best_middle s r W)
  refine ⟨by rw [sumF,sumG]; exact sum_le_sum bound, ?_, fun e => congrArg card e⟩
  intro eq
  have sat (i : ℕ) (hi : i ∈ range (min s r + 1)) :
      amount F (s-i) (r-i) = amount G (s-i) (r-i) := by
    by_contra ne
    have hlt := sum_lt_sum bound ⟨i,hi,lt_of_le_of_ne (bound i hi) ne⟩
    rw [← sumF,← sumG] at hlt
    exact ne_of_lt hlt eq
  ext A
  by_cases ha : A.card = s+r+1
  · obtain ⟨i,hi,p,hp,hp'⟩ := as_cell h ha
    have ei := Nat.le_of_lt_succ (mem_range.mp hi)
    have e := sat i hi
    change amount F _ _ = amount (best s r W) _ _ at e
    rw [best_amount h W ei] at e
    obtain ⟨v1,v2⟩ := (partial_order i).2 e
    rw [← low_best h W ei] at v1
    rw [← high_best h W ei] at v2
    rcases hp' with a|a
    · rw [← a]
      have t : p ∈ low F (s-i) (r-i) ↔ p ∈ low (best s r W) (s-i) (r-i) := by rw [v1]
      simpa only [low,mem_filter,hp,true_and] using t
    · rw [← a]
      have t : p ∈ high F (s-i) (r-i) ↔ p ∈ high (best s r W) (s-i) (r-i) := by rw [v2]
      simpa only [high,mem_filter,hp,true_and] using t
  · exact iff_of_false (fun a => ha (mF A a)) (fun a => ha (best_middle s r W A a))

/-- An explicit optimum, its attainment and uniqueness, for an arbitrary
exception below the prescribed majority. -/
theorem exact_maximum (h : Frame α β s r) {W : Member α β} (hw : W.card = s+r+1)
    (hp : 0 < (X W).card) (hq : 0 < (Y W).card) (hx : (X W).card ≤ s) :
    let M := formula s r (X W).card (Y W).card
    Middle s r (best s r W) ∧ Meets (best s r W) ∧ W ∈ best s r W ∧
      (best s r W).card = M ∧
      ∀ F : Fam α β, Middle s r F → Meets F → W ∈ F →
        F.card ≤ M ∧ (F.card = M ↔ F = best s r W) := by
  refine ⟨best_middle _ _ _,best_meets h hp hq,best_self hw hx,best_card h W,?_⟩
  intro F mF hF hw'
  simpa only [best_card h W] using optimal_unique h mF hF hw' hx

#print axioms best_card
#print axioms optimal_unique
#print axioms exact_maximum
end TwoTraces
