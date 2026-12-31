import PivotGroup

/-! Sum over positive heights of the central sign, including heights not
attainable at the lower endpoints. -/

noncomputable section
open Finset Deep
open scoped Classical
namespace Mixed.Pivot

variable {n d m e k l j : ℕ} {P : Trace} {f : Block → Prop}

def height (d j : ℕ) (h : ℤ) (P : Trace) := P (atTime d j) = h

lemma height_local (hn : n = d + 2*m + e) (hj : j < m) (h : ℤ) :
    Local n (atTime d j) (atTime e (m-1-j)) h true (height d j h) := by
  refine ⟨by unfold atTime; omega,?_,?_⟩
  · intro X hx
    rw [time_rev hn hj]
    exact ⟨hx,hx⟩
  intro X Y _ he hx
  rw [time_rev hn hj] at he
  exact (he _ le_rfl le_rfl).trans hx

theorem height_gain (hn : n = d + 2*m + e) (hj : j < m) {h : ℤ} (hh : 0 < h)
    (k l : ℕ) :
    U d j k * U e (m-1-j) l * num n d e 0 0 (height d j h) ≤
      num n d e k l (height d j h) := by
  by_cases hx : ∃ X, Walk n (endpt d 0) (endpt e 0) X ∧ height d j h X
  · obtain ⟨X,hX,hx⟩ := hx
    have ht := time_le hn hj
    have ho := odd_obs hn hX (by unfold endpt; omega) hj
    have h1 := Low.start_bound hX ht
    have h2 := hX.finish _ ht
    unfold height at hx
    rw [hx] at ho h1 h2
    unfold atTime endpt at h1 h2
    let p := j-h.toNat/2
    let q := m-1-j-h.toNat/2
    have hp : p ≤ j := Nat.sub_le _ _
    have hq : q ≤ m-1-j := Nat.sub_le _ _
    have hp' : j ≤ atTime d j := by unfold atTime; omega
    have hq' : m-1-j ≤ atTime e (m-1-j) := by unfold atTime; omega
    have he : h+2*(p:ℤ) = 2*(j:ℤ)+1 := by unfold p; omega
    have he' : h+2*(q:ℤ) = 2*((m-1-j:ℕ):ℤ)+1 := by unfold q; omega
    have hgain := gain_two (height_local hn hj h) (hp.trans hp') (hq.trans hq') he he' k l
    exact le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (ratio_antitone hp hp' k) (ratio_antitone hq hq' l)
        (ratio_nn ..) (ratio_nn ..)) (num_nn ..)) hgain
  have hz : num n d e 0 0 (height d j h) = 0 := by
    have hempty : (paths n (endpt d 0) (endpt e 0)).filter (height d j h) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro X hh'
      obtain ⟨hX,hH⟩ := mem_filter.mp hh'
      exact hx ⟨X,mem_paths.mp hX,hH⟩
    simp [num,size,count,hempty]
  rw [hz,mul_zero]
  exact num_nn ..

theorem center_gain (hn : n = d + 2*m + e) (hj : j < m) (k l : ℕ) :
    U d j k * U e (m-1-j) l * num n d e 0 0 (center d j) ≤
      num n d e k l (center d j) := by
  let ht := fun P : Trace => P (atTime d j)
  let T := ((paths n (endpt d 0) (endpt e 0) ∪ paths n (endpt d k) (endpt e l)).image
    ht).filter (fun z => 0 < z)
  have splitH (a b : ℕ) (h : (a=0 ∧ b=0) ∨ (a=k ∧ b=l)) :
      num n d e a b (center d j) = ∑ z ∈ T, num n d e a b (height d j z) := by
    apply split_num
    · intro X hw
      constructor
      · intro hx
        refine ⟨ht X,mem_filter.mpr ⟨mem_image.mpr ⟨X,?_,rfl⟩,hx⟩,rfl⟩
        rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact mem_union.mpr (.inl (mem_paths.mpr hw))
        exact mem_union.mpr (.inr (mem_paths.mpr hw))
      rintro ⟨z,hz,hX⟩
      exact lt_of_lt_of_eq (mem_filter.mp hz).2 (Eq.symm hX)
    exact fun _ _ _ _ _ hX hY => Eq.trans (Eq.symm hX) hY
  rw [splitH 0 0 (.inl ⟨rfl,rfl⟩),splitH k l (.inr ⟨rfl,rfl⟩),mul_sum]
  exact sum_le_sum fun z hz => height_gain hn hj (mem_filter.mp hz).2 k l

lemma slope_gain (hn : n = d + 2*m + e) (hj : j < m)
    (hk : Allowed d k) (hl : Allowed e l) :
    slope d m e j k l * num n d e 0 0 (center d j) ≤ num n d e k l (center d j) := by
  have h1 : V d (j-1) k ≤ U d j k := le_trans (V_mono hk (Nat.sub_le _ _)) (V_le_U ..)
  have h2 : V e (m-1-j-1) l ≤ U e (m-1-j) l :=
    le_trans (V_mono hl (Nat.sub_le _ _)) (V_le_U ..)
  exact le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul h1 h2 (V_nn ..) (U_nn ..)) (num_nn ..)) (center_gain hn hj k l)

lemma ratio_from_sharp {u v x y r : ℝ} (hx : 0 ≤ x) (hu : u ≤ x)
    (h1 : y-v ≤ r*(x-u)) (h2 : r*x ≤ y) : u*y ≤ v*x := by
  have h3 := mul_le_mul_of_nonneg_right h1 hx
  have h4 := mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr hu)
  linarith only [h3,h4]

theorem sign_ratio (hn : n = d + 2*m + e) (hj : j < m) (hf : Strong m j f)
    (hk : Allowed d k) (hl : Allowed e l) :
    num n d e 0 0 (test d m f) * num n d e k l (center d j) ≤
      num n d e k l (test d m f) * num n d e 0 0 (center d j) :=
  ratio_from_sharp (num_nn ..) (low_bound hn hj hf) (sharp_bound hn hj hf hk hl)
    (slope_gain hn hj hk hl)

#print axioms center_gain
#print axioms sign_ratio
end Mixed.Pivot
