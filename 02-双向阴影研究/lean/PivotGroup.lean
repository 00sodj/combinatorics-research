import PivotPatterns

/-! The sharp affine inequality on each pair of opposite-sign neighbours,
followed by summation over all pairs. -/

noncomputable section
open Finset Deep
open scoped Classical
namespace Mixed.Pivot

variable {n d m e k l i j s : ℕ} {P Q : Trace} {a b : ℤ} {f : Block → Prop}

/-- Reflected surplus paths give missing paths at the reflected endpoints. -/
lemma reflected (n d m e i s : ℕ) (hf : MonInt m f) :
    num n d e 0 0 (B d m i s f) ≤ num n d e d e (D d m i s f) := by
  unfold num size count
  apply Nat.cast_le.mpr
  have hinj : Function.Injective (fun P : Trace => -P) := fun _ _ h => neg_injective h
  refine card_le_card_of_injOn (fun P => -P) ?_ hinj.injOn
  intro P hP
  obtain ⟨hp,hg⟩ := mem_filter.mp hP
  have hw := Sync.neg_walk (mem_paths.mp hp)
  have he (r : ℕ) : -(endpt r 0) = endpt r r := by unfold endpt; omega
  rw [he,he] at hw
  refine mem_filter.mpr ⟨mem_paths.mpr hw,hg.1,?_⟩
  have hd : Disjoint (obs d m P) (obs d m (-P)) := by
    apply disjoint_left.mpr
    intro z hz hz'
    have h1 := (mem_filter.mp hz).2
    have h2 := (mem_filter.mp hz').2
    simp only [Pi.neg_apply] at h2
    omega
  exact hf.2 _ _ (obs_sub ..) (obs_sub ..) hd hg.2

theorem low_group (hn : n = d + 2*m + e) (his : i < s) (hs : s < m)
    (hf : MonInt m f) :
    num n d e 0 0 (B d m i s f) ≤ num n d e 0 0 (D d m i s f) := by
  have h := loss_two (D_local hn his hs hf) d e
  have h1 : V d i d * V e (m-1-s) e ≤ 1 := by
    exact le_trans (mul_le_mul (V_self d i) (V_self e (m-1-s)) (V_nn ..) zero_le_one)
      (by simp)
  exact le_trans (reflected n d m e i s hf) (le_trans h
    (mul_le_of_le_one_left (num_nn ..) h1))

def slope (d m e j k l : ℕ) := V d (j-1) k * V e (m-1-j-1) l

lemma slope_nn (d m e j k l : ℕ) : 0 ≤ slope d m e j k l :=
  mul_nonneg (V_nn ..) (V_nn ..)

lemma combine {A B C D u v w : ℝ} (h0 : 0 ≤ B) (h1 : B ≤ A)
    (h2 : C ≤ u*A) (h3 : v*B ≤ D) (h4 : u ≤ v) (h5 : u ≤ w) :
    C-D ≤ w*(A-B) := by
  have h6 := mul_le_mul_of_nonneg_right h4 h0
  have h7 := mul_le_mul_of_nonneg_right h5 (sub_nonneg.mpr h1)
  linarith only [h2,h3,h6,h7]

theorem group_bound (hn : n = d + 2*m + e) (hi : i < j) (hj : j < s) (hs : s < m)
    (hf : MonInt m f) (hk : Allowed d k) (hl : Allowed e l) :
    num n d e k l (D d m i s f) - num n d e k l (B d m i s f) ≤
      slope d m e j k l * (num n d e 0 0 (D d m i s f) - num n d e 0 0 (B d m i s f)) := by
  have hD := loss_two (D_local hn (hi.trans hj) hs hf) k l
  have hB := gain_two (B_local hn (hi.trans hj) hs hf)
    (show i ≤ atTime d i by unfold atTime; omega)
    (show m-1-s ≤ atTime e (m-1-s) by unfold atTime; omega)
    (by omega) (by omega) k l
  exact combine (num_nn ..) (low_group hn (hi.trans hj) hs hf) hD hB
    (mul_le_mul (V_le_U ..) (V_le_U ..) (V_nn ..) (U_nn ..))
    (mul_le_mul (V_mono hk (by omega)) (V_mono hl (by omega)) (V_nn ..) (V_nn ..))

theorem low_bound (hn : n = d + 2*m + e) (hj : j < m) (hf : Strong m j f) :
    num n d e 0 0 (test d m f) ≤ num n d e 0 0 (center d j) := by
  apply sub_nonneg.mp
  rw [gap_split hn hj hf 0 0]
  apply sum_nonneg
  intro p hp
  obtain ⟨hi,hs,hm⟩ := mem_sides.mp hp
  exact sub_nonneg.mpr (low_group hn (hi.trans hs) hm hf.1)

theorem sharp_bound (hn : n = d + 2*m + e) (hj : j < m) (hf : Strong m j f)
    (hk : Allowed d k) (hl : Allowed e l) :
    num n d e k l (center d j) - num n d e k l (test d m f) ≤
      slope d m e j k l *
        (num n d e 0 0 (center d j) - num n d e 0 0 (test d m f)) := by
  rw [gap_split hn hj hf k l, gap_split hn hj hf 0 0, mul_sum]
  apply sum_le_sum
  intro p hp
  obtain ⟨hi,hs,hm⟩ := mem_sides.mp hp
  exact group_bound hn hi hs hm hf.1 hk hl

#print axioms low_bound
#print axioms sharp_bound
end Mixed.Pivot
