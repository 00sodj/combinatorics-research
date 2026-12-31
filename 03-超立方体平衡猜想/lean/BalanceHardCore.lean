import BalanceSort

/-! Full sorting preserves the independent-set constraint and decreases the sum of
the two divergences from a common hard-core law. -/

noncomputable section
open Finset
open scoped Classical
namespace Balance

variable {n : ℕ}

def Across (E : Fin n → Fin n → Prop) (o : Bits n) : Prop :=
  ∀ i j, E i j → o i ≠ o j

def Independent (E : Fin n → Fin n → Prop) (x : Bits n) : Prop :=
  ∀ i j, E i j → x i = true → x j = true → False

def Supported (E : Fin n → Fin n → Prop) (u : Law (Bits n)) : Prop :=
  ∀ x, 0 < u.mass x → Independent E x

variable {E : Fin n → Fin n → Prop} {o : Bits n}

lemma dual_across (h : Across E o) : Across E (dual o) := by
  intro i j hij
  simpa [dual] using h i j hij

theorem mix_independent (h : Across E o) (z : Bits n × Bits n)
    (hx : Independent E z.1) (hy : Independent E z.2) :
    Independent E (mix o z) := by
  intro i j hij
  have he := h i j hij
  have hi := hx i j hij
  have hj := hy i j hij
  cases a : o i <;> cases b : o j <;>
    simp [mix, choose, a, b] at he ⊢ <;> grind

theorem mix_supported (h : Across E o) {u v : Law (Bits n)}
    (hu : Supported E u) (hv : Supported E v) :
    Supported E ((ordered n u v).map (mix o)) := by
  intro x hx
  obtain ⟨z,hz,rfl⟩ := Law.exists_pos_of_map_pos _ _ _ hx
  obtain ⟨h₁,h₂,_⟩ := ordered_properties u v
  have hx₁ := lt_of_lt_of_le hz ((ordered n u v).le_map Prod.fst z)
  have hx₂ := lt_of_lt_of_le hz ((ordered n u v).le_map Prod.snd z)
  rw [h₁] at hx₁
  rw [h₂] at hx₂
  exact mix_independent h z (hu _ hx₁) (hv _ hx₂)

def count (x : Bits n) : ℝ := ∑ i, if x i then (1 : ℝ) else 0

lemma count_mix (o : Bits n) (z : Bits n × Bits n) :
    count (mix o z) + count (mix (dual o) z) = count z.1 + count z.2 := by
  unfold count
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  cases h : o i <;> cases h₁ : z.1 i <;> cases h₂ : z.2 i <;>
    simp [mix, dual, choose, h, h₁, h₂]

lemma mean_count_mix (o : Bits n) (u v : Law (Bits n)) :
    ((ordered n u v).map (mix o)).avg count +
      ((ordered n u v).map (mix (dual o))).avg count = u.avg count + v.avg count := by
  have h (w : Law (Bits n × Bits n)) :
      (w.map (mix o)).avg count + (w.map (mix (dual o))).avg count =
        (w.map Prod.fst).avg count + (w.map Prod.snd).avg count := by
    simp only [Law.avg_map, ← Law.avg_add, count_mix]
  have he := h (ordered n u v)
  rw [(ordered_properties u v).1, (ordered_properties u v).2.1] at he
  exact he

def free (u : Law (Bits n)) (t : ℝ) : ℝ := u.entropy + t * u.avg count

theorem free_sort (u v : Law (Bits n)) (o : Bits n) (t : ℝ) :
    free u t + free v t ≤ free ((ordered n u v).map (mix o)) t +
        free ((ordered n u v).map (mix (dual o))) t := by
  unfold free
  linarith only [sorting_entropy u v o, congrArg (t * ·) (mean_count_mix o u v)]

namespace Law

variable {α : Type} [Fintype α]

/-- Finite formula for relative entropy, used only on absolutely continuous inputs. -/
def div (w μ : Law α) : ℝ := w.avg (fun x => -Real.log (μ.mass x)) - w.entropy

def Gibbs (μ : Law α) (ad : α → Prop) (score : α → ℝ) (C : ℝ) : Prop :=
  ∀ x, (0 < μ.mass x ↔ ad x) ∧ (ad x → Real.log (μ.mass x) = score x - C)

lemma div_nonneg {w μ : Law α} {ad : α → Prop} {score : α → ℝ} {C : ℝ}
    (h : μ.Gibbs ad score C) (hw : ∀ x, 0 < w.mass x → ad x) :
    0 ≤ w.div μ :=
  sub_nonneg.mpr (entropy_le_cross w μ fun x hx => (h x).1.mpr (hw x hx))

lemma gibbs_div {w μ : Law α} {ad : α → Prop} {score : α → ℝ} {C : ℝ}
    (h : μ.Gibbs ad score C) (hw : ∀ x, 0 < w.mass x → ad x) :
    w.div μ + (w.entropy + w.avg score) = C := by
  have he : w.avg (fun x => -Real.log (μ.mass x)) + w.avg score = C := by
    rw [← avg_add]
    conv_rhs => rw [← w.avg_const C]
    unfold avg
    apply sum_congr rfl
    intro x _
    rcases (w.nonneg x).eq_or_lt with hx | hx
    · simp [← hx]
    dsimp only
    rw [(h x).2 (hw x hx)]
    ring
  unfold Law.div
  linarith

end Law

/-- On the full graph, both outputs remain supported on independent sets, and the
sum of their relative entropies from the hard-core law does not increase.
The parameter t is log activity and C is log partition function. -/
theorem hard_core_sort (h : Across E o) {u v μ : Law (Bits n)} {t C : ℝ}
    (hm : μ.Gibbs (Independent E) (fun x => t * count x) C)
    (hu : Supported E u) (hv : Supported E v) :
    Supported E ((ordered n u v).map (mix o)) ∧
    Supported E ((ordered n u v).map (mix (dual o))) ∧
    ((ordered n u v).map (mix o)).div μ +
      ((ordered n u v).map (mix (dual o))).div μ ≤ u.div μ + v.div μ := by
  have h₁ := mix_supported h hu hv
  have h₂ := mix_supported (dual_across h) hu hv
  refine ⟨h₁,h₂,?_⟩
  have hd (w : Law (Bits n)) (hw : Supported E w) : w.div μ + free w t = C := by
    have he := Law.gibbs_div (w := w) hm hw
    rw [Law.avg_smul] at he
    exact he
  linarith only [hd _ hu, hd _ hv, hd _ h₁, hd _ h₂, free_sort u v o t]

#print axioms Balance.mix_independent
#print axioms Balance.mix_supported
#print axioms Balance.mean_count_mix
#print axioms Balance.free_sort
#print axioms Balance.hard_core_sort

end Balance
