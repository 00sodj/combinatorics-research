import IntervalEvents
import IntervalSlack

/-! Applying the quantitative estimates to all disjoint lists. -/

noncomputable section
open Finset
open scoped Classical
namespace FixedSpacing

variable {r n : ℕ} {μ : Block → ℝ} {S : Pack} {I J : Span} {f : Event}

def requirement (r : ℕ) (μ : Block → ℝ) (f : Event) (I : Span) :=
  need (2*prob r μ f) (fails r μ f I)

def paired (r : ℕ) (f : Event) (I : Span) :=
  both (completes r f I) (reflect r (completes r f I))

lemma paired_failure (l : Law r μ) (f : Event) (I : Span) :
    1-prob r μ (paired r f I) ≤ 2*fails r μ f I := by
  have h := failures_add l (completes r f I) (reflect r (completes r f I))
  rw [l.prob_reflect] at h
  unfold paired fails
  linarith

lemma paired_prod (l : Law r μ) (f : Event) (S : Pack) :
    P S (clip (fails r μ f)) ≤ ∏ I ∈ S, prob r μ (paired r f I) := by
  unfold P
  apply prod_le_prod₀
  · intro I _
    linarith [clip_half (fails r μ f) I]
  intro I _
  unfold clip
  rcases le_total (fails r μ f I) (1/2) with h|h
  · rw [min_eq_left h]
    linarith [paired_failure l f I]
  rw [min_eq_right h]
  linarith [l.prob_nn (paired r f I)]

lemma every_bound (l : Law r μ) (hf : Rule r f) (S : Pack) :
    2*prob r μ f ≤ 2*prob r μ (every S (completes r f)) - prob r μ (every S (paired r f)) := by
  have he : every S (paired r f) =
      both (every S (completes r f)) (reflect r (every S (completes r f))) := by
    funext A
    simp only [every,paired,both,reflect,forall_and]
  rw [he]
  exact joint_bound l hf (fun A ha h I _ => completes_of_rule hf I A ha h)

lemma every_accepted (l : Law r μ) (hf : Rule r f) (S : Pack) :
    prob r μ f ≤ prob r μ (every S (completes r f)) :=
  l.prob_mono (fun A ha h I _ => completes_of_rule hf I A ha h)

lemma ordered_joint (l : Law r μ) (hf : Rule r f)
    (hsep : I.2 ≤ J.1) (hjr : J.1 ≤ r) (hr : J.2 ≤ r) :
    prob r μ f ≤ (1+1/10000)*(1-fails r μ f I)*(1-fails r μ f J) := by
  have hi : reads r (range J.1) (completes r f I) := by
    apply (local_event r f I).weaken
    intro i h
    exact mem_range.mpr (lt_of_lt_of_le (mem_Ico.mp h).2 hsep)
  have hj := every_right hr (local_event r f J)
  have h := (abs_le.mp (l.mix J.1 hjr _ _ hi hj)).2
  have hm : prob r μ f ≤ prob r μ (both (completes r f I) (completes r f J)) :=
    l.prob_mono (fun A ha h' => ⟨completes_of_rule hf I A ha h',completes_of_rule hf J A ha h'⟩)
  unfold fails
  linarith only [h,hm]

lemma pair_joint (l : Law r μ) (hf : Rule r f) (hS : Fits r S)
    (hi : I ∈ S) (hj : J ∈ S) (hne : I ≠ J) :
    2*prob r μ f / 2 ≤ (1+1/10000)*(1-fails r μ f I)*(1-fails r μ f J) := by
  obtain ⟨hi1,hi2⟩ := hS.1 I hi
  obtain ⟨hj1,hj2⟩ := hS.1 J hj
  rcases hS.2 I hi J hj hne with h|h
  · linarith only [ordered_joint l hf h (hj1.le.trans hj2) hj2]
  linarith only [ordered_joint l hf h (hi1.le.trans hi2) hi2]

lemma mass_estimates (l : Law r μ) (hf : Rule r f) (hS : Fits r S)
    (hp : 24/100 ≤ prob r μ f) :
    (∑ I ∈ S, fails r μ f I) ≤ 3/2 ∧
    239/1000 ≤ X S (fails r μ f) ∧
    2*prob r μ f ≤ 2*X S (fails r μ f) - P S (clip (fails r μ f)) +
      (6/10000)*pairs S (fails r μ f) := by
  have hy : ∀ I ∈ S, 0 ≤ fails r μ f I := fun I _ => fails_nn l f I
  have hu : ∀ I ∈ S, fails r μ f I ≤ 1 := fun I _ => fails_le l f I
  have h1 := every_accepted l hf S
  have h2 := success_bound l hS (local_event r f)
  have hs := sum_small hy hu (le_trans hp (le_trans h1 h2))
  have h3 := (second_order l hS (local_event r f)
    (d:=fails r μ f) (fun _ => le_rfl)).2
  have he : X S (fails r μ f) = ∏ I ∈ S, prob r μ (completes r f I) := by
    simp only [X,fails,sub_sub_cancel]
  rw [←he] at h3
  have h4 := (abs_le.mp h3).2
  have h5 : ∀ I, reads r (band I) (paired r f I) :=
    fun I => (local_event r f I).meet (local_event r f I).refl
  have h6 := (abs_le.mp (second_order l hS h5 (paired_failure l f)).2).1
  rw [pairs_scale] at h6
  have h7 := paired_prod l f S
  refine ⟨hs,?_,?_⟩
  · have hq := pairs_le (fails r μ f) S
    have hs' := pow_le_pow_left₀ (sum_nonneg hy) hs 2
    linarith only [hp,h1,h4,hq,hs']
  linarith only [every_bound l hf S,h4,h6,h7]

lemma need_at_most (l : Law r μ) (hf : Rule r f) (I : Span) :
    requirement r μ f I ≤ 2*prob r μ f := by
  unfold requirement need
  have h : 0 ≤ gain (2*prob r μ f) (fails r μ f I) := gain_nn l hf I
  linarith only [h,reserve_gain (2*prob r μ f) (fails r μ f I)]

lemma need_empty (l : Law r μ) (hf : Rule r f) (j : ℕ) :
    requirement r μ f (j,j) ≤ 0 := by
  rw [requirement,completes_empty l hf,need]
  have h := reserve_other (2*prob r μ f) 0
  unfold gain
  linarith only [h,half_bound l hf]

theorem list_bound (l : Law r μ) (hf : Rule r f) (hS : Fits r S)
    (hb : ∀ I ∈ S, 0 < requirement r μ f I) :
    (∑ I ∈ S, requirement r μ f I) ≤ 2*prob r μ f := by
  by_cases he : S.Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp he,sum_empty]
    linarith [l.prob_nn f]
  obtain ⟨I,hi⟩ := he
  by_cases hq : 2 ≤ S.card
  case neg =>
    have hs : S = {I} := eq_of_subset_of_card_le (singleton_subset_iff.mpr hi)
      (by rw [card_singleton]; omega) |>.symm
    rw [hs,sum_singleton]
    exact need_at_most l hf I
  have h1 (J : Span) (hj : J ∈ S) :=
    need_bounds (fails_nn l f J) (gain_nn l hf J) (hb J hj)
  have hu : ∀ J ∈ S, fails r μ f J ≤ 51/100 := by
    intro J hj
    have hne : (S.erase J).Nonempty := card_pos.mp (by
      have h := card_erase_add_one hj
      omega)
    obtain ⟨K,hk⟩ := hne
    obtain ⟨hne',hk'⟩ := mem_erase.mp hk
    exact pair_bounds (fails_le l f J) (h1 J hj).1 (h1 K hk').2.1
      (pair_joint l hf hS hj hk' (Ne.symm hne'))
  have hp : 24/100 ≤ prob r μ f := by
    linarith only [hu I hi,(h1 I hi).2.1]
  obtain ⟨hs,hx,hM⟩ := mass_estimates l hf hS hp
  exact disjoint_cost (fun J _ => fails_nn l f J) hu (by exact_mod_cast hq)
    hs hx hM (half_bound l hf) (fun J hj => (h1 J hj).2.2)

#print axioms pair_joint
#print axioms mass_estimates
#print axioms list_bound
end FixedSpacing
