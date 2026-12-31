import BalanceMarginal

/-! Clearing a fixed independent subset. We use data processing and compare the
pushed-forward hard-core law to the original law one removed site at a time. -/

noncomputable section
open Finset
open scoped Classical
namespace Balance

namespace Law

variable {α β : Type} [Fintype α] [Fintype β]

lemma map_ac (w μ : Law α) (f : α → β) (h : ∀ x, 0 < w.mass x → 0 < μ.mass x) :
    ∀ y, 0 < (w.map f).mass y → 0 < (μ.map f).mass y := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := w.exists_pos_of_map_pos f y hy
  exact lt_of_lt_of_le (h x hx) (μ.le_map f x)

lemma div_map_injective (w μ : Law α) (f : α → β) (hf : Function.Injective f) :
    (w.map f).div (μ.map f) = w.div μ := by
  unfold Law.div entropy
  simp only [avg_map]
  have he (v : Law α) (x : α) : (v.map f).mass (f x) = v.mass x := by
    simp [map, hf.eq_iff]
  simp only [he]

lemma div_map (w μ : Law α) (f : α → β) (h : ∀ x, 0 < w.mass x → 0 < μ.mass x) :
    (w.map f).div (μ.map f) ≤ w.div μ := by
  let g (x : α) := (f x,x)
  have hg : Function.Injective g := fun _ _ he => congrArg Prod.snd he
  have he := div_fst (w.map g) (μ.map g) (map_ac w μ g h)
  rw [map_map, map_map, div_map_injective w μ g hg] at he
  exact he

lemma div_map_cost (w μ : Law α) (f : α → α) (g : α → ℝ)
    (h : ∀ x, 0 < w.mass x → 0 < μ.mass x)
    (hf : ∀ x, 0 < w.mass x →
      Real.log ((μ.map f).mass (f x)) ≤ Real.log (μ.mass (f x)) + g x) :
    (w.map f).div μ ≤ w.div μ + w.avg g := by
  have he : w.avg (fun x => -Real.log (μ.mass (f x))) ≤
      w.avg (fun x => -Real.log ((μ.map f).mass (f x))) + w.avg g := by
    rw [← avg_add]
    apply avg_le
    intro x hx
    linarith only [hf x hx]
  have hs := div_map w μ f h
  unfold Law.div at hs ⊢
  rw [avg_map] at hs ⊢
  linarith only [he, hs]

end Law

variable {n : ℕ}

def clear (C : Finset (Fin n)) (x : Bits n) : Bits n :=
  fun j => if j ∈ C then false else x j

def zeroAt (i : Fin n) (x : Bits n) : Bits n := Function.update x i false

def oneAt (i : Fin n) (x : Bits n) : Bits n := Function.update x i true

lemma clear_insert (i : Fin n) (C : Finset (Fin n)) (x : Bits n) :
    clear (insert i C) x = zeroAt i (clear C x) := by
  funext j
  by_cases h : j = i
  · subst j
    simp [clear, zeroAt]
  simp [clear, zeroAt, h]

lemma zero_fiber (i : Fin n) (x y : Bits n) (h : zeroAt i y = zeroAt i x) :
    y = zeroAt i x ∨ y = oneAt i x := by
  have he (j : Fin n) (hj : j ≠ i) : y j = x j := by
    simpa [zeroAt, hj] using congrFun h j
  cases hy : y i with
  | false =>
    left
    funext j
    by_cases hj : j = i
    · subst j
      simp [zeroAt, hy]
    simp [zeroAt, hj, he j hj]
  | true =>
    right
    funext j
    by_cases hj : j = i
    · subst j
      simp [oneAt, hy]
    simp [oneAt, hj, he j hj]

lemma zero_mass (μ : Law (Bits n)) (i : Fin n) (x : Bits n) :
    (μ.map (zeroAt i)).mass (zeroAt i x) = μ.mass (zeroAt i x) + μ.mass (oneAt i x) := by
  have hne : zeroAt i x ≠ oneAt i x := by
    intro h
    have he := congrFun h i
    simp [zeroAt, oneAt] at he
  let s : Finset (Bits n) := {zeroAt i x, oneAt i x}
  simp only [Law.map]
  rw [← sum_subset (subset_univ s)]
  · rw [show s = insert (zeroAt i x) {oneAt i x} from rfl,
      sum_insert (by simpa using hne), sum_singleton]
    simp [zeroAt, oneAt]
  intro y _ hy
  have h : zeroAt i y ≠ zeroAt i x := by
    intro he
    exact hy (by simpa [s] using zero_fiber i x y he)
  simp [h]

lemma one_count (i : Fin n) (x : Bits n) :
    count (oneAt i x) = count (zeroAt i x) + 1 := by
  unfold count
  have he (j : Fin n) : (if oneAt i x j then (1 : ℝ) else 0) =
      (if zeroAt i x j then 1 else 0) + if j = i then 1 else 0 := by
    by_cases hj : j = i
    · subst j
      simp [oneAt, zeroAt]
    simp [oneAt, zeroAt, hj]
  simp only [he, sum_add_distrib]
  simp

variable {E : Fin n → Fin n → Prop} {t C : ℝ} {μ w : Law (Bits n)}

lemma independent_clear (S : Finset (Fin n)) (x : Bits n) (hx : Independent E x) :
    Independent E (clear S x) := by
  have h (j : Fin n) (hj : clear S x j = true) : x j = true := by
    by_cases hs : j ∈ S
    · simp [clear, hs] at hj
    simpa [clear, hs] using hj
  exact fun i j hij hi hj => hx i j hij (h _ hi) (h _ hj)

lemma independent_zero (i : Fin n) (x : Bits n) (hx : Independent E x) :
    Independent E (zeroAt i x) := by
  have he : zeroAt i x = clear {i} x := by
    rw [show ({i} : Finset (Fin n)) = insert i ∅ by rfl, clear_insert]
    have hc : clear ∅ x = x := by funext j; simp [clear]
    rw [hc]
  rw [he]
  exact independent_clear _ _ hx

lemma supported_clear (S : Finset (Fin n)) (hw : Supported E w) :
    Supported E (w.map (clear S)) := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := w.exists_pos_of_map_pos _ _ hy
  exact independent_clear S x (hw x hx)

lemma one_vacant (i : Fin n) (x : Bits n) (hx : Independent E (oneAt i x)) :
    Vacant (E i) x := by
  intro j hij
  have h : oneAt i x j ≠ true := hx i j hij (by simp [oneAt])
  by_cases hj : j = i
  · subst j
    simp [oneAt] at h
  simpa [oneAt, hj] using h

def availAt (E : Fin n → Fin n → Prop) (i : Fin n) (x : Bits n) : ℝ :=
  value (Vacant (E i) x)

lemma zero_cost (hm : μ.Gibbs (Independent E) (fun x => t * count x) C)
    (i : Fin n) (x : Bits n) (hx : Independent E x) :
    Real.log ((μ.map (zeroAt i)).mass (zeroAt i x)) ≤ Real.log (μ.mass (zeroAt i x)) +
      Real.log (1 + Real.exp t) * availAt E i x := by
  rw [zero_mass]
  have hw := independent_zero i x hx
  have h₀ := (hm _).1.mpr hw
  by_cases hp : Independent E (oneAt i x)
  · have h₁ := (hm _).1.mpr hp
    have he : μ.mass (oneAt i x) = μ.mass (zeroAt i x) * Real.exp t := by
      have hlog : Real.log (μ.mass (oneAt i x)) = Real.log (μ.mass (zeroAt i x)) + t := by
        simp only [(hm _).2 hp, (hm _).2 hw, one_count]
        ring
      have hexp := congrArg Real.exp hlog
      rw [Real.exp_log h₁, Real.exp_add, Real.exp_log h₀] at hexp
      exact hexp
    have ht := add_pos zero_lt_one (Real.exp_pos t)
    rw [he, ← mul_one_add, Real.log_mul h₀.ne' ht.ne']
    simp [availAt, value, one_vacant i x hp]
  have h₁ : μ.mass (oneAt i x) = 0 :=
    le_antisymm (le_of_not_gt fun h => hp ((hm _).1.mp h)) (μ.nonneg _)
  rw [h₁, add_zero]
  have ht : 0 ≤ Real.log (1 + Real.exp t) :=
    Real.log_nonneg (le_add_of_nonneg_right (Real.exp_pos t).le)
  exact le_add_of_nonneg_right (mul_nonneg ht (by unfold availAt value; split <;> simp))

theorem clear_one (hm : μ.Gibbs (Independent E) (fun x => t * count x) C)
    (hw : Supported E w) (i : Fin n) :
    (w.map (zeroAt i)).div μ ≤ w.div μ + Real.log (1 + Real.exp t) * w.avg (availAt E i) := by
  rw [← Law.avg_smul]
  apply Law.div_map_cost
  · exact fun x hx => (hm _).1.mpr (hw _ hx)
  exact fun x hx => zero_cost hm i x (hw _ hx)

lemma availAt_clear {i : Fin n} {S : Finset (Fin n)} (hs : ∀ j ∈ S, ¬ E i j) (x : Bits n) :
    availAt E i (clear S x) = availAt E i x := by
  apply congrArg value
  apply propext
  constructor
  · intro hv j hj
    have h : j ∉ S := fun h' => hs j h' hj
    simpa only [clear, ite_eq_right h] using hv j hj
  intro hv j hj
  simp [clear, hv j hj]

/-- Clearing any fixed independent subset costs at most log(1+exp t) per
available site, in expectation under the original law. -/
theorem clear_independent (hm : μ.Gibbs (Independent E) (fun x => t * count x) C)
    (hw : Supported E w) (S : Finset (Fin n)) (hs : ∀ i ∈ S, ∀ j ∈ S, ¬ E i j) :
    (w.map (clear S)).div μ ≤
      w.div μ + Real.log (1 + Real.exp t) * ∑ i ∈ S, w.avg (availAt E i) := by
  induction S using Finset.induction_on with
  | empty =>
    have he : clear (∅ : Finset (Fin n)) = (fun x => x) := by
      funext x j
      simp [clear]
    simp [he, Law.map_id]
  | @insert i S hi ih =>
    have he : ∀ j ∈ S, ¬ E i j :=
      fun j hj => hs i (mem_insert_self _ _) j (mem_insert_of_mem hj)
    have h₀ := ih (fun j hj k hk => hs j (mem_insert_of_mem hj) k (mem_insert_of_mem hk))
    have h₁ := clear_one hm (supported_clear S hw) i
    rw [Law.map_map, Law.avg_map] at h₁
    simp only [availAt_clear he, ← clear_insert] at h₁
    rw [sum_insert hi, mul_add]
    linarith only [h₀,h₁]

/-- In particular, this applies to every fixed subset of either side of a
bipartition. The bit b selects the side. -/
theorem clear_cost {o : Bits n} (h : Across E o)
    (hm : μ.Gibbs (Independent E) (fun x => t * count x) C)
    (hw : Supported E w) (S : Finset (Fin n)) (b : Bool) (hs : ∀ i ∈ S, o i = b) :
    (w.map (clear S)).div μ ≤
      w.div μ + Real.log (1 + Real.exp t) * ∑ i ∈ S, w.avg (availAt E i) := by
  apply clear_independent hm hw
  intro i hi j hj he
  exact h i j he ((hs i hi).trans (hs j hj).symm)

/-- Cost of the first output after clearing on the intersection side and sorting. -/
theorem clear_and_sort {o : Bits n} {u v : Law (Bits n)} (h : Across E o)
    (hm : μ.Gibbs (Independent E) (fun x => t * count x) C)
    (hu : Supported E u) (hv : Supported E v) (S T : Finset (Fin n))
    (hs : ∀ i ∈ S, o i = true) (ht : ∀ i ∈ T, o i = true) :
    ((ordered n (u.map (clear S)) (v.map (clear T))).map (mix o)).div μ ≤
      u.div μ + v.div μ + Real.log (1 + Real.exp t) *
        ((∑ i ∈ S, u.avg (availAt E i)) + ∑ i ∈ T, v.avg (availAt E i)) := by
  obtain ⟨_,hb,he⟩ := hard_core_sort h hm (supported_clear S hu) (supported_clear T hv)
  have hp := Law.div_nonneg
    (w := (ordered n (u.map (clear S)) (v.map (clear T))).map (mix (dual o))) hm hb
  linarith only [hp,he,clear_cost h hm hu S true hs,clear_cost h hm hv T true ht]

#print axioms Balance.Law.div_map
#print axioms Balance.clear_one
#print axioms Balance.clear_independent
#print axioms Balance.clear_cost
#print axioms Balance.clear_and_sort

end Balance
