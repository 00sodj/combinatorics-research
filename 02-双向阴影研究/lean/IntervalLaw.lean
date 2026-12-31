import IntervalProducts

/-! A finite sign law, its separated-events assumption and the Boolean
completion events used in the interval allocation problem. -/

noncomputable section
open Finset
open scoped Classical
namespace FixedSpacing

abbrev Block := Finset ℕ
abbrev Event := Block → Prop
abbrev Span := ℕ × ℕ

def prob (r : ℕ) (μ : Block → ℝ) (E : Event) : ℝ :=
  ∑ S ∈ (range r).powerset, if E S then μ S else 0

def reads (r : ℕ) (I : Block) (E : Event) : Prop :=
  ∀ S ⊆ range r, ∀ U ⊆ range r, S ∩ I = U ∩ I → (E S ↔ E U)

def both (E H : Event) : Event := fun S => E S ∧ H S
def either (E H : Event) : Event := fun S => E S ∨ H S
def negE (E : Event) : Event := fun S => ¬ E S
def reflect (r : ℕ) (E : Event) : Event := fun S => E (range r \ S)

structure Law (r : ℕ) (μ : Block → ℝ) : Prop where
  nn : ∀ S ⊆ range r, 0 ≤ μ S
  total : (∑ S ∈ (range r).powerset, μ S) = 1
  sym : ∀ S ⊆ range r, μ (range r \ S) = μ S
  mix : ∀ j ≤ r, ∀ E H, reads r (range j) E → reads r (Ico j r) H →
    |prob r μ (both E H) - prob r μ E * prob r μ H| ≤
      (1/10000)*prob r μ E*prob r μ H

structure Rule (r : ℕ) (f : Event) : Prop where
  mono : ∀ S U, S ⊆ U → U ⊆ range r → f S → f U
  inter : ∀ S U, S ⊆ range r → U ⊆ range r → Disjoint S U → f S → ¬f U
  nonzero : ∃ S ⊆ range r, f S

variable {r j : ℕ} {μ : Block → ℝ} {I J : Block} {E H f : Event}

lemma reads.weaken (h : reads r I E) (hIJ : I ⊆ J) : reads r J E := by
  intro S hS U hU eq
  apply h S hS U hU
  have e := congrArg (fun A => A ∩ I) eq
  simpa only [inter_assoc,inter_eq_right.mpr hIJ] using e

lemma reads.neg (h : reads r I E) : reads r I (negE E) :=
  fun S hS U hU eq => not_congr (h S hS U hU eq)

lemma reads.refl (h : reads r I E) : reads r I (reflect r E) := by
  intro S _ U _ eq
  apply h _ sdiff_subset _ sdiff_subset
  ext i
  have hi : i ∈ S ∩ I ↔ i ∈ U ∩ I := by rw [eq]
  simp only [mem_inter,mem_sdiff] at hi ⊢
  tauto

lemma reads.meet (h : reads r I E) (h' : reads r I H) : reads r I (both E H) :=
  fun S hS U hU eq => and_congr (h S hS U hU eq) (h' S hS U hU eq)

lemma prob_congr (h : ∀ S ⊆ range r, E S ↔ H S) (μ : Block → ℝ) :
    prob r μ E = prob r μ H := by
  apply sum_congr rfl
  intro S hS
  simp only [h S (mem_powerset.mp hS)]

lemma Law.prob_nn (l : Law r μ) (E : Event) : 0 ≤ prob r μ E := by
  apply sum_nonneg
  intro S hS
  split
  · exact l.nn S (mem_powerset.mp hS)
  exact le_rfl

lemma Law.prob_one (l : Law r μ) : prob r μ (fun _ => True) = 1 := by
  simp only [prob,ite_true,l.total]

lemma Law.prob_mono (l : Law r μ) (h : ∀ S ⊆ range r, E S → H S) :
    prob r μ E ≤ prob r μ H := by
  apply sum_le_sum
  intro S hS
  have hh := h S (mem_powerset.mp hS)
  have h0 := l.nn S (mem_powerset.mp hS)
  split <;> split <;> first | exact le_rfl | exact h0 | tauto

lemma Law.prob_le (l : Law r μ) (E : Event) : prob r μ E ≤ 1 :=
  le_trans (l.prob_mono (H:=fun _ => True) (fun _ _ _ => trivial)) l.prob_one.le

lemma Law.prob_neg (l : Law r μ) (E : Event) :
    prob r μ (negE E) = 1 - prob r μ E := by
  rw [eq_sub_iff_add_eq,←l.total]
  unfold prob negE
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro S _
  by_cases h : E S <;> simp [h]

lemma prob_both (r : ℕ) (μ : Block → ℝ) (E H : Event) :
    prob r μ (either E H) + prob r μ (both E H) = prob r μ E + prob r μ H := by
  unfold prob either both
  rw [←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro S _
  by_cases h : E S <;> by_cases h' : H S <;> simp [h,h']

lemma Law.prob_reflect (l : Law r μ) (E : Event) :
    prob r μ (reflect r E) = prob r μ E := by
  have hmem : ∀ S ∈ (range r).powerset, range r \ S ∈ (range r).powerset :=
    fun _ _ => mem_powerset.mpr sdiff_subset
  have he : ∀ S ∈ (range r).powerset, range r \ (range r \ S) = S := by
    intro S hS
    ext i
    simp only [mem_sdiff]
    exact ⟨fun h => by by_contra hn; exact h.2 ⟨h.1,hn⟩,
      fun hi => ⟨mem_powerset.mp hS hi,fun hh => hh.2 hi⟩⟩
  unfold prob reflect
  apply sum_bij' (fun S _ => range r \ S) (fun S _ => range r \ S) hmem hmem he he
  intro S hS
  rw [l.sym S (mem_powerset.mp hS)]

lemma joint_bound (l : Law r μ) (hf : Rule r f)
    (h : ∀ S ⊆ range r, f S → E S) :
    2*prob r μ f ≤ 2*prob r μ E - prob r μ (both E (reflect r E)) := by
  have h0 : prob r μ (both f (reflect r f)) = 0 := by
    apply sum_eq_zero
    intro S hS
    have hr : ¬both f (reflect r f) S := by
      rintro ⟨h1,h2⟩
      exact hf.inter _ _ (mem_powerset.mp hS) sdiff_subset
        (disjoint_left.mpr (fun i hi hi' => (mem_sdiff.mp hi').2 hi)) h1 h2
    exact ite_eq_right hr
  have h1 : prob r μ (either f (reflect r f)) ≤ prob r μ (either E (reflect r E)) := by
    apply l.prob_mono
    rintro S hS (h'|h')
    · exact Or.inl (h S hS h')
    exact Or.inr (h _ sdiff_subset h')
  have h2 := prob_both r μ f (reflect r f)
  have h3 := prob_both r μ E (reflect r E)
  rw [h0,l.prob_reflect] at h2
  rw [l.prob_reflect] at h3
  linarith

lemma half_bound (l : Law r μ) (hf : Rule r f) : 2*prob r μ f ≤ 1 := by
  have h := joint_bound (E:=fun _ => True) l hf (fun _ _ _ => trivial)
  have he : prob r μ (both (fun _ => True) (reflect r (fun _ => True))) = 1 := by
    exact (prob_congr (H:=fun _ => True) (fun _ _ => ⟨fun _ => trivial,fun _ => ⟨trivial,trivial⟩⟩) μ).trans l.prob_one
  rw [he,l.prob_one] at h
  linarith

def band (I : Span) : Block := Ico I.1 I.2
def outside (r : ℕ) (I : Span) : Block := range r \ band I
def force (f : Event) (T : Block) : Event := fun S => f (S ∪ T)
def completes (r : ℕ) (f : Event) (I : Span) : Event := force f (outside r I)
def fails (r : ℕ) (μ : Block → ℝ) (f : Event) (I : Span) : ℝ :=
  1 - prob r μ (completes r f I)

lemma local_event (r : ℕ) (f : Event) (I : Span) :
    reads r (band I) (completes r f I) := by
  intro S hS U hU h
  have he : S ∪ outside r I = U ∪ outside r I := by
    ext i
    have ht : i ∈ S ∩ band I ↔ i ∈ U ∩ band I := by rw [h]
    simp only [outside,mem_union,mem_sdiff,mem_inter] at ht ⊢
    by_cases hi : i ∈ band I
    · tauto
    constructor
    · rintro (hh|hh)
      · exact Or.inr ⟨hS hh,hi⟩
      exact Or.inr hh
    rintro (hh|hh)
    · exact Or.inr ⟨hU hh,hi⟩
    exact Or.inr hh
  unfold completes force
  rw [he]

lemma completes_of_rule (hf : Rule r f) (I : Span) (S : Block)
    (hS : S ⊆ range r) (hfS : f S) : completes r f I S :=
  hf.mono _ _ subset_union_left (union_subset hS sdiff_subset) hfS

lemma fails_nn (l : Law r μ) (f : Event) (I : Span) : 0 ≤ fails r μ f I :=
  sub_nonneg.mpr (l.prob_le _)

lemma fails_le (l : Law r μ) (f : Event) (I : Span) : fails r μ f I ≤ 1 :=
  sub_le_self _ (l.prob_nn _)

lemma gain_nn (l : Law r μ) (hf : Rule r f) (I : Span) :
    0 ≤ 2*(1 - fails r μ f I)-2*prob r μ f := by
  have h := l.prob_mono (completes_of_rule hf I)
  unfold fails
  linarith

lemma completes_empty (l : Law r μ) (hf : Rule r f) (j : ℕ) :
    fails r μ f (j,j) = 0 := by
  obtain ⟨A,hA,ha⟩ := hf.nonzero
  have h : prob r μ (completes r f (j,j)) = prob r μ (fun _ => True) := by
    apply prob_congr
    intro S hS
    refine iff_true_intro ?_
    have he : outside r (j,j) = range r := by simp [outside,band]
    unfold completes force
    rw [he,union_eq_right.mpr hS]
    exact hf.mono _ _ hA (Subset.refl _) ha
  rw [fails,h,l.prob_one,sub_self]

#print axioms joint_bound
#print axioms half_bound
#print axioms local_event
end FixedSpacing
