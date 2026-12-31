import IntervalLists

/-! The interval allocation theorem, for any finite sign law satisfying the
relative mixing bound across each cut. No bridge assumption is needed. -/

noncomputable section
open Finset
open scoped Classical
namespace FixedSpacing

variable {r j : ℕ} {μ : Block → ℝ} {f : Event} {cost : Span → ℝ} {M : ℝ}

def valid (cost : Span → ℝ) (j : ℕ) (S : Pack) : Prop :=
  Fits j S ∧ ∀ I ∈ S, 0 < cost I

lemma best (cost : Span → ℝ) (j : ℕ) :
    ∃ S : Pack, valid cost j S ∧
      ∀ T, valid cost j T → (∑ I ∈ T, cost I) ≤ ∑ I ∈ S, cost I := by
  let B := range (j+1) ×ˢ range (j+1)
  let options := B.powerset.filter (valid cost j)
  have mem (S : Pack) : S ∈ options ↔ valid cost j S := by
    refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_powerset.mpr ?_,h⟩⟩
    intro I hi
    obtain ⟨ha,hb⟩ := h.1.1 I hi
    exact mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩
  have he : options.Nonempty := ⟨∅,(mem _).mpr ⟨fits_empty _,by simp⟩⟩
  obtain ⟨S,hs,hm⟩ := options.exists_max_image (fun T => ∑ I ∈ T, cost I) he
  exact ⟨S,(mem S).mp hs,fun T ht => hm _ ((mem T).mpr ht)⟩

lemma envelope (r : ℕ) (cost : Span → ℝ) (M : ℝ)
    (h : ∀ S, valid cost r S → (∑ I ∈ S, cost I) ≤ M) :
    ∃ F : ℕ → ℝ, F 0 = 0 ∧ (∀ i ≤ r, F i ≤ M) ∧
      ∀ a b, a < b → F a + max (cost (a,b)) 0 ≤ F b := by
  choose pack hp hmax using best cost
  let F := fun i => ∑ I ∈ pack i, cost I
  refine ⟨F,?_,?_,?_⟩
  · have he : pack 0 = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro I hi
      obtain ⟨hl,hr⟩ := (hp 0).1.1 I hi
      omega
    unfold F
    rw [he,sum_empty]
  · intro i hi
    exact h _ ⟨(hp i).1.weaken hi,(hp i).2⟩
  intro a b hab
  obtain ⟨hf,hpos⟩ := hp a
  by_cases hb : 0 < cost (a,b)
  · have hvalid : valid cost b (insert (a,b) (pack a)) := by
      refine ⟨Fits.insert (I:=(a,b)) hf hab,?_⟩
      intro I hi
      rcases mem_insert.mp hi with he|hi'
      · simpa only [he] using hb
      exact hpos I hi'
    have hu := hmax b _ hvalid
    rw [sum_insert (Fits.not_last (I:=(a,b)) hf hab),add_comm] at hu
    rw [max_eq_left hb.le]
    exact hu
  rw [max_eq_right (le_of_not_gt hb),add_zero]
  exact hmax b _ ⟨hf.weaken hab.le,hpos⟩

lemma telescope (F : ℕ → ℝ) (j : ℕ) :
    (∑ i ∈ range j, (F (i+1)-F i)) = F j-F 0 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ,ih]
    ring

lemma interval_sum (F : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    (∑ i ∈ Ico a b, (F (i+1)-F i)) = F b-F a := by
  have he : Ico a b = range b \ range a := by
    ext i
    rw [mem_Ico,mem_sdiff,mem_range,mem_range]
    omega
  rw [he,sum_sdiff_eq_sub (range_mono hab),telescope,telescope]
  ring

/-- Interval packing on a line, with nonpositive requirements allowed.
The entire mass is allocated to the r actual positions. -/
theorem allocate (hr : 0 < r) (h0 : ∀ a, cost (a,a) ≤ 0)
    (h : ∀ S, valid cost r S → (∑ I ∈ S, cost I) ≤ M) :
    ∃ w : ℕ → ℝ, (∀ i < r, 0 ≤ w i) ∧ (∑ i ∈ range r, w i) = M ∧
      ∀ a b, a ≤ b → b ≤ r → cost (a,b) ≤ ∑ i ∈ Ico a b, w i := by
  obtain ⟨F,hF,hbound,hstep⟩ := envelope r cost M h
  let G : ℕ → ℝ := fun i => if i = r then M else F i
  have hstep' (a b : ℕ) (hab : a < b) (hbr : b ≤ r) :
      max (cost (a,b)) 0 ≤ G b-G a := by
    have ha : a ≠ r := by omega
    have hb : F b ≤ G b := by
      unfold G
      split
      · exact hbound b hbr
      exact le_rfl
    have hg : G a = F a := ite_eq_right ha
    linarith only [hg,hb,hstep a b hab]
  refine ⟨fun i => G (i+1)-G i,?_,?_,?_⟩
  · intro i hi
    exact (le_max_right _ _).trans (hstep' i (i+1) (by omega) (by omega))
  · rw [telescope]
    simp [G,hr.ne,hF]
  intro a b hab hbr
  rw [interval_sum G hab]
  rcases hab.eq_or_lt with he|hl
  · subst b
    rw [sub_self]
    exact h0 a
  exact (le_max_left _ _).trans (hstep' a b hl hbr)

lemma Rule.positive (hf : Rule r f) : 0 < r := by
  by_contra! h
  obtain ⟨S,hS,hfS⟩ := hf.nonzero
  have he : S = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    have hh := mem_range.mp (hS hi)
    omega
  exact hf.inter S S hS hS (by simp [he]) hfS hfS

/-- The interval allocation lemma, with the paper's exact numerical bounds.
The events can be arbitrary functions of the indicated sign coordinates.
The cut parameter is bounded by 1/10000 in Law.mix. Complements of empty
intervals and the full interval are included explicitly. -/
theorem interval_allocation (l : Law r μ) (hf : Rule r f) :
    ∃ w : ℕ → ℝ, (∀ i < r, 0 ≤ w i) ∧ (∑ i ∈ range r, w i) = 2*prob r μ f ∧
      ∀ a b, a ≤ b → b ≤ r →
        let T := range r \ Ico a b
        let p := prob r μ f
        let F := prob r μ (force f T)
        (∑ i ∈ T, w i) ≤ 2*(F-p) - (1/1024)*min (2*(F-p)) (1-2*p+(1-F)) := by
  have hbound (S : Pack) (hS : valid (requirement r μ f) r S) :
      (∑ I ∈ S, requirement r μ f I) ≤ 2*prob r μ f :=
    list_bound l hf hS.1 hS.2
  obtain ⟨w,hw,hs,hb⟩ := allocate hf.positive (need_empty l hf) hbound
  refine ⟨w,hw,hs,?_⟩
  intro a b hab hbr
  have hsub : Ico a b ⊆ range r := fun _ hi =>
    mem_range.mpr (lt_of_lt_of_le (mem_Ico.mp hi).2 hbr)
  have he := hb a b hab hbr
  let T := range r \ Ico a b
  let p := prob r μ f
  let F := prob r μ (force f T)
  change need (2*p) (1-F) ≤ ∑ i ∈ Ico a b, w i at he
  change (∑ i ∈ range r \ Ico a b, w i) ≤ 2*(F-p)-(1/1024)*min (2*(F-p)) (1-2*p+(1-F))
  have hg : gain (2*p) (1-F) = 2*(F-p) := by unfold gain; ring
  unfold need reserve at he
  rw [hg] at he
  rw [sum_sdiff_eq_sub hsub,hs]
  change 2*p - (∑ i ∈ Ico a b, w i) ≤ _
  linarith only [he]

#print axioms allocate
#print axioms interval_allocation
end FixedSpacing
