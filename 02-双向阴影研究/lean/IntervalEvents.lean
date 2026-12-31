import IntervalLaw

/-! First and second order estimates for separated events on disjoint intervals.
Intervals are written [a,b) in zero-based coordinates. -/

noncomputable section
open Finset
open scoped Classical
namespace FixedSpacing

abbrev Pack := Finset Span

def Fits (n : ℕ) (S : Pack) : Prop :=
  (∀ I ∈ S, I.1 < I.2 ∧ I.2 ≤ n) ∧
  ∀ I ∈ S, ∀ J ∈ S, I ≠ J → I.2 ≤ J.1 ∨ J.2 ≤ I.1

variable {r n j : ℕ} {μ : Block → ℝ} {S : Pack} {I : Span} {f E H : Event}

lemma fits_empty (n : ℕ) : Fits n ∅ := by simp [Fits]

lemma Fits.weaken (h : Fits n S) (hn : n ≤ r) : Fits r S :=
  ⟨fun I hi => ⟨(h.1 I hi).1,le_trans (h.1 I hi).2 hn⟩,h.2⟩

lemma Fits.insert (h : Fits I.1 S) (hi : I.1 < I.2) :
    Fits I.2 (insert I S) := by
  constructor
  · intro J hj
    rcases mem_insert.mp hj with rfl|hj
    · exact ⟨hi,le_rfl⟩
    exact ⟨(h.1 J hj).1,le_trans (h.1 J hj).2 hi.le⟩
  intro J hj K hk hne
  rcases mem_insert.mp hj with rfl|hj' <;> rcases mem_insert.mp hk with rfl|hk'
  · exact False.elim (hne rfl)
  · exact Or.inr (h.1 _ hk').2
  · exact Or.inl (h.1 _ hj').2
  exact h.2 _ hj' _ hk' hne

lemma Fits.not_last (h : Fits I.1 S) (hi : I.1 < I.2) : I ∉ S :=
  fun hm => hi.not_ge (h.1 I hm).2

lemma right_induction {C : Pack → Prop} (hS : Fits r S) (h0 : C ∅)
    (hstep : ∀ (I : Span) S, Fits I.1 S → I.1 < I.2 → I.2 ≤ r → C S → C (insert I S)) :
    C S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases he : S.Nonempty
    case neg =>
      rwa [not_nonempty_iff_eq_empty.mp he]
    obtain ⟨I,hi,hm⟩ := S.exists_max_image Prod.snd he
    obtain ⟨hsize,hr⟩ := hS.1 I hi
    have ht : Fits I.1 (S.erase I) := by
      constructor
      · intro J hj
        obtain ⟨hne,hj'⟩ := mem_erase.mp hj
        have hs := (hS.1 J hj').1
        have hmax := hm J hj'
        exact ⟨hs,(hS.2 J hj' I hi hne).resolve_right (by omega)⟩
      intro J hj K hk
      exact hS.2 J (mem_of_mem_erase hj) K (mem_of_mem_erase hk)
    have hc := ih (S.erase I) (erase_ssubset hi) (ht.weaken (le_trans hsize.le hr))
    simpa only [insert_erase hi] using hstep I _ ht hsize hr hc

def every (S : Pack) (E : Span → Event) : Event := fun A => ∀ I ∈ S, E I A

lemma every_insert (I : Span) (S : Pack) (E : Span → Event) :
    every (insert I S) E = both (every S E) (E I) := by
  funext A
  simp [every,both,and_comm]

lemma every_empty (E : Span → Event) : every ∅ E = fun _ => True := by
  funext A
  simp [every]

lemma every_left (hS : Fits j S) {g : Span → Event} (h : ∀ I, reads r (band I) (g I)) :
    reads r (range j) (every S g) := by
  intro A ha B hb eq
  apply forall_congr'
  intro I
  apply forall_congr'
  intro hi
  have hsub : band I ⊆ range j := by
    intro k hk
    exact mem_range.mpr (lt_of_lt_of_le (mem_Ico.mp hk).2 (hS.1 I hi).2)
  exact (h I).weaken hsub A ha B hb eq

lemma every_right (hr : I.2 ≤ r) (h : reads r (band I) E) :
    reads r (Ico I.1 r) E := by
  apply h.weaken
  intro i hi
  obtain ⟨hl,hu⟩ := mem_Ico.mp hi
  exact mem_Ico.mpr ⟨hl,lt_of_lt_of_le hu hr⟩

lemma split_first (r : ℕ) (μ : Block → ℝ) (E H : Event) :
    prob r μ (both E H) + prob r μ (both (negE E) H) = prob r μ H := by
  unfold prob both negE
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro A _
  by_cases he : E A <;> simp [he]

lemma split_second (r : ℕ) (μ : Block → ℝ) (E H : Event) :
    prob r μ (both E H) + prob r μ (both E (negE H)) = prob r μ E := by
  unfold prob both negE
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro A _
  by_cases hh : H A <;> simp [hh]

lemma first_bound (l : Law r μ) (hj : j ≤ r)
    (he : reads r (range j) E) (hh : reads r (Ico j r) H) :
    prob r μ (both E H) ≤
      (1-(1-1/10000)*(1-prob r μ H))*prob r μ E := by
  have h := (abs_le.mp (l.mix j hj E (negE H) he hh.neg)).1
  rw [l.prob_neg] at h
  linarith only [h,split_second r μ E H]

lemma second_bound (l : Law r μ) (hj : j ≤ r)
    (he : reads r (range j) E) (hh : reads r (Ico j r) H) :
    |prob r μ (both E H) - prob r μ E * prob r μ H| ≤
      1/10000*(1-prob r μ E)*(1-prob r μ H) := by
  have h := l.mix j hj _ _ he.neg hh.neg
  have heq : prob r μ (both E H) - prob r μ E * prob r μ H =
      prob r μ (both (negE E) (negE H)) - prob r μ (negE E)*prob r μ (negE H) := by
    have h1 := split_first r μ E (negE H)
    rw [l.prob_neg] at h1
    rw [l.prob_neg,l.prob_neg]
    linarith only [h1,split_second r μ E H]
  rw [heq]
  rw [l.prob_neg E,l.prob_neg H] at h
  rwa [l.prob_neg E,l.prob_neg H]

lemma failures_add (l : Law r μ) (E H : Event) :
    1 - prob r μ (both E H) ≤ (1-prob r μ E)+(1-prob r μ H) := by
  linarith only [prob_both r μ E H,l.prob_le (either E H)]

lemma error_step {u v w a b c d : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1)
    (ha : |u-a| ≤ b) (hc : |w-u*v| ≤ c) (hd : c+b ≤ d) : |w-v*a| ≤ d := by
  have h0 := abs_nonneg (u-a)
  have h1 := mul_le_of_le_one_right (h0.trans ha) hv'
  obtain ⟨hl,hr⟩ := abs_le.mp ha
  obtain ⟨hl',hr'⟩ := abs_le.mp hc
  exact abs_le.mpr ⟨by linarith only [hl',hd,h1,mul_le_mul_of_nonneg_left hl hv],
    by linarith only [hr',hd,h1,mul_le_mul_of_nonneg_left hr hv]⟩

variable {g : Span → Event} {d : Span → ℝ}

/-- Simultaneous completion probability, first-order upper bound. -/
theorem success_bound (l : Law r μ) (hS : Fits r S) (hg : ∀ I, reads r (band I) (g I)) :
    prob r μ (every S g) ≤ ∏ I ∈ S, (1-(1-1/10000)*(1-prob r μ (g I))) := by
  refine right_induction (C:=fun S => prob r μ (every S g) ≤ ∏ I ∈ S, (1-(1-1/10000)*(1-prob r μ (g I)))) hS ?_ ?_
  · rw [every_empty,l.prob_one,prod_empty]
  · intro I S hs hi hr ih
    rw [every_insert,prod_insert (hs.not_last hi)]
    exact le_trans (first_bound l (hi.le.trans hr) (every_left hs hg)
      (every_right hr (hg I)))
      (mul_le_mul_of_nonneg_left ih (by linarith [l.prob_nn (g I)]))

/-- Second-order comparison in terms of upper bounds on the individual failures. -/
theorem second_order (l : Law r μ) (hS : Fits r S) (hg : ∀ I, reads r (band I) (g I))
    (hd : ∀ I, 1-prob r μ (g I) ≤ d I) :
    1-prob r μ (every S g) ≤ (∑ I ∈ S, d I) ∧
    |prob r μ (every S g) - (∏ I ∈ S, prob r μ (g I))| ≤ 1/10000*pairs S d := by
  refine right_induction (C:=fun S => 1-prob r μ (every S g) ≤ (∑ I ∈ S, d I) ∧
    |prob r μ (every S g) - (∏ I ∈ S, prob r μ (g I))| ≤ 1/10000*pairs S d) hS ?_ ?_
  · simp [every_empty,l.prob_one,pairs_empty]
  · intro I S hs hi hr ih
    have hpi : pairs (insert I S) d = pairs S d + d I * ∑ J ∈ S, d J := by
      rw [pairs,pairs,sum_insert (hs.not_last hi),sum_insert (hs.not_last hi)]
      ring
    rw [every_insert,sum_insert (hs.not_last hi),prod_insert (hs.not_last hi),
      hpi]
    constructor
    · linarith only [ih.1,hd I,failures_add l (every S g) (g I)]
    apply error_step (l.prob_nn (g I)) (l.prob_le (g I)) ih.2
      (second_bound l (hi.le.trans hr) (every_left hs hg) (every_right hr (hg I)))
    have hn := sub_nonneg.mpr (l.prob_le (every S g))
    have h := mul_le_mul ih.1 (hd I) (sub_nonneg.mpr (l.prob_le (g I))) (hn.trans ih.1)
    linarith only [h]

#print axioms first_bound
#print axioms second_bound
#print axioms success_bound
#print axioms second_order
end FixedSpacing
