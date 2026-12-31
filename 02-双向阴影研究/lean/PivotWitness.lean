import PivotFamily

/-! A three-sign witness realizes the affine coefficient. -/

noncomputable section
open Finset Deep
open scoped Classical
namespace Mixed.Pivot

variable {n d m e k l j : ℕ} {P : Trace} {a b : ℤ} {f : Block → Prop}

/-- The pivot and at least one of its two neighbours. -/
def witness (j : ℕ) (S : Block) : Prop := j ∈ S ∧ (j-1 ∈ S ∨ j+1 ∈ S)

lemma witness_strong (hj : 0 < j) (hm : j+1 < m) : Strong m j (witness j) := by
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · rintro S T h _ ⟨hi,h'⟩
    exact ⟨h hi,h'.imp (fun h0 => h h0) (fun h0 => h h0)⟩
  · rintro S T _ _ hd ⟨hi,_⟩ ⟨hi',_⟩
    exact disjoint_left.mp hd hi hi'
  · exact ⟨mem_range.mpr (by omega),.inl (mem_range.mpr (by omega))⟩
  exact ⟨mem_Ico.mpr ⟨le_rfl,by omega⟩,.inr (mem_Ico.mpr ⟨by omega,hm⟩)⟩

lemma core_subset_lift (n d : ℕ) (hf : Strong m j f) :
    core n d m j ⊆ liftFamily n d m f := by
  intro A ha
  obtain ⟨hA,h⟩ := mem_lift.mp ha
  refine mem_lift.mpr ⟨hA,?_⟩
  rcases h with hl|hr
  · exact hf.1.1 _ _ hl (obsSet_sub ..) hf.2.1
  exact hf.1.1 _ _ hr (obsSet_sub ..) hf.2.2

lemma around_iff (hn : n = d + 2*m + e) (hj : 0 < j) (hm : j+1 < m)
    (hp : Walk n a b P) (ha : (a+d)%2 = 0) :
    around d (j-1) (j+1) P ↔ center d j P ∧ ¬test d m (witness j) P := by
  have h1 := two_steps hn hp (show j-1+1 < m by omega)
  rw [show j-1+1 = j by omega] at h1
  have h2 := two_steps hn hp hm
  have h3 := odd_obs hn hp ha (show j-1 < m by omega)
  have h4 := odd_obs hn hp ha hm
  have he : test d m (witness j) P ↔
      center d j P ∧ (center d (j-1) P ∨ center d (j+1) P) := by
    simp only [test,witness,obs,mem_filter,mem_range,show j < m by omega,
      show j-1 < m by omega,hm,true_and,center,atTime]
  rw [he]
  unfold center
  constructor
  · rintro ⟨hL,hR,h⟩
    have hc := h j (by omega) (by omega)
    omega
  rintro ⟨hc,h⟩
  refine ⟨by omega,by omega,?_⟩
  intro z hl hr
  rwa [show z = j by omega]

lemma witness_gap (hn : n = d + 2*m + e) (hj : 0 < j) (hm : j+1 < m) (k l : ℕ) :
    num n d e k l (center d j) - num n d e k l (test d m (witness j)) =
      num n d e k l (around d (j-1) (j+1)) := by
  simp only [num,size,← Heat.sum_count,←sum_sub_distrib]
  apply sum_congr rfl
  intro X hx
  have he := around_iff hn hj hm (mem_paths.mp hx) (by unfold endpt; omega)
  have h : test d m (witness j) X → center d j X := fun hh => (mem_filter.mp hh.1).2
  by_cases hg : test d m (witness j) X
  · simp [he,hg,h hg]
  by_cases hc : center d j X <;> simp [he,hg,hc]

lemma around_local (hn : n = d + 2*m + e) (hj : 0 < j) (hm : j+1 < m) (up : Bool) :
    Local n (atTime d (j-1)) (atTime e (m-1-j-1)) (-1) up (around d (j-1) (j+1)) := by
  have he : n - atTime e (m-1-j-1) = atTime d (j+1) := by unfold atTime; omega
  refine ⟨by unfold atTime; omega,?_,?_⟩
  · intro X hx
    rw [he]
    exact ⟨hx.1,hx.2.1⟩
  intro X Y _ heq hx
  rw [he] at heq
  exact around_stable heq (by omega) hx

lemma around_exact (hn : n = d + 2*m + e) (hj : 0 < j) (hm : j+1 < m) (k l : ℕ) :
    num n d e k l (around d (j-1) (j+1)) =
      slope d m e j k l * num n d e 0 0 (around d (j-1) (j+1)) := by
  apply le_antisymm
  · exact loss_two (around_local hn hj hm false) k l
  exact gain_two (around_local hn hj hm true)
    (show j-1+1 ≤ atTime d (j-1) by unfold atTime; omega)
    (show m-1-j-1+1 ≤ atTime e (m-1-j-1) by unfold atTime; omega)
    (by omega) (by omega) k l

lemma around_positive (hn : n = d + 2*m + e) (hj : 0 < j) (hm : j+1 < m) :
    0 < num n d e 0 0 (around d (j-1) (j+1)) := by
  have hs : ({j} : Block) ⊆ range m := singleton_subset_iff.mpr (mem_range.mpr (by omega))
  obtain ⟨hw,he⟩ := Splice.mem_stratum.mp (Low.initial_mem hn hs)
  let X := Low.initialArray n d m {j}
  have hx : around d (j-1) (j+1) X := by
    apply (around_iff hn hj hm hw (by omega)).mpr
    constructor
    · have h : j ∈ obs d m X := by change j ∈ obs d m (Low.initialArray n d m {j}); rw [he]; simp
      exact (mem_filter.mp h).2
    unfold test
    rw [he]
    simp [witness,show j-1 ≠ j by omega]
  have h' : Walk n (endpt d 0) (endpt e 0) X := by simpa [endpt,X] using hw
  unfold num size count
  exact_mod_cast (card_pos.mpr (show ((paths n (endpt d 0) (endpt e 0)).filter
    (around d (j-1) (j+1))).Nonempty from ⟨X,mem_filter.mpr ⟨mem_paths.mpr h',hx⟩⟩))

/-- A single family attains the claimed slope simultaneously at every
endpoint pair. The identity itself has no restriction on the direction. -/
theorem sharp_witness (hn : n = d + 2*m + e) (hj : 0 < j) (hm : j+1 < m) :
    ∃ F ⊆ layer n (d+m), meets (d+1) F ∧ core n d m j ⊆ F ∧
      F.card < (template n d m (j+1)).card ∧
      ∀ k ≤ d+m, ∀ l ≤ m+e,
      ((gamma n (d+m) k l (template n d m (j+1))).card:ℝ) -
        (gamma n (d+m) k l F).card =
        slope d m e j k l * (((template n d m (j+1)).card:ℝ) - F.card) := by
  have hf := witness_strong hj hm
  have hjm : j < m := by omega
  have gap (k l : ℕ) (hk : k ≤ d+m) (hl : l ≤ m+e) :
      ((gamma n (d+m) k l (template n d m (j+1))).card:ℝ) -
        (gamma n (d+m) k l (liftFamily n d m (witness j))).card =
        num n d e k l (around d (j-1) (j+1)) := by
    rw [← center_high hn hjm hk hl, gamma_lift_count hn hk hl hf.1]
    exact witness_gap hn hj hm k l
  have h0 := gap 0 0 (Nat.zero_le _) (Nat.zero_le _)
  have hs : template n d m (j+1) ⊆ layer n (d+m) := by
    rw [template_eq_lift n d hjm]
    exact lift_sub ..
  rw [gamma_zero hs,gamma_zero (lift_sub ..)] at h0
  refine ⟨liftFamily n d m (witness j),lift_sub ..,lift_meets n d hf.1,
    core_subset_lift n d hf,?_,?_⟩
  · have hpos := around_positive hn hj hm
    rw [←h0] at hpos
    exact_mod_cast sub_pos.mp hpos
  intro k hk l hl
  rw [gap k l hk hl,h0,around_exact hn hj hm]

#print axioms sharp_witness

end Mixed.Pivot
