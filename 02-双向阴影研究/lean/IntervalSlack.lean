import IntervalProducts

/-! Deterministic core of the disjoint-interval inequality. -/

noncomputable section
open Finset
open scoped Classical
namespace FixedSpacing

variable {α : Type} {S : Finset α} {i : α} {y : α → ℝ} {M : ℝ}

lemma sum_quotient (S : Finset α) (y : α → ℝ) (c : ℝ) :
    (∑ i ∈ S, y i) / c = ∑ i ∈ S, y i / c := by simp only [div_eq_mul_inv,sum_mul]

def clip (y : α → ℝ) (i : α) : ℝ := min (y i) (1/2)
def deficit (S : Finset α) (y : α → ℝ) (M : ℝ) : ℝ :=
  S.card - (∑ i ∈ S, y i) - ((S.card:ℝ)-1/2)*M

def gain (M y : ℝ) := 2*(1-y)-M
def reserve (M y : ℝ) := min (gain M y) (1-M+y)
def need (M y : ℝ) := M - gain M y + reserve M y / 1024

lemma clip_nn (hy : ∀ i ∈ S, 0 ≤ y i) :
    ∀ i ∈ S, 0 ≤ clip y i := fun i hi => le_min (hy i hi) (by norm_num)

lemma clip_half (y : α → ℝ) (i : α) : clip y i ≤ 1/2 := min_le_right .. 
lemma clip_le (y : α → ℝ) (i : α) : clip y i ≤ y i := min_le_left ..

lemma clip_id {i : α} (h : y i ≤ 1/2) : clip y i = y i := min_eq_left h

lemma clip_pairs (hy : ∀ i ∈ S, 0 ≤ y i) (hu : ∀ i ∈ S, y i ≤ 51/100) :
    (96/100) * pairs S y ≤ pairs S (clip y) := by
  have hm : ∀ i ∈ S, (98/100) * y i ≤ clip y i := by
    intro i hi
    exact le_min (by linarith [hy i hi]) (by linarith [hu i hi])
  have h := pairs_mono (fun i hi => mul_nonneg (by norm_num) (hy i hi)) hm
  rw [pairs_scale] at h
  linarith only [h,pairs_nn hy]

lemma clip_X (hu : ∀ i ∈ S, y i ≤ 51/100) :
    X S y * (1 + 2*((∑ i ∈ S, y i) - ∑ i ∈ S, clip y i)) ≤ X S (clip y) := by
  rw [←sum_sub_distrib,mul_sum]
  unfold X
  refine prod_factor (fun i hi => by linarith [hu i hi])
    (fun i _ => by linarith [clip_le y i]) ?_
  intro i _
  by_cases hh : y i ≤ 1/2
  · rw [clip_id hh]
    simp
  rw [clip,min_eq_right (le_of_not_ge hh)]
  nlinarith [sq_nonneg (y i - 1/2)]

lemma P_small (hy : ∀ i ∈ S, 0 ≤ y i) (hu : ∀ i ∈ S, y i ≤ 1/10)
    (hs : (∑ i ∈ S, y i) ≤ 3/2) (hx : 239/1000 ≤ X S y) :
    2/100 ≤ P S (clip y) := by
  have h : (X S y)^2 * (∏ i ∈ S, (1-y i/4)) ≤ P S (clip y) := by
    unfold X P
    rw [←prod_pow,←prod_mul_distrib]
    refine prod_le_prod₀ (fun i hi => mul_nonneg (sq_nonneg _) (by linarith [hu i hi])) ?_
    intro i hi
    rw [clip_id (by linarith [hu i hi] : y i ≤ 1/2)]
    have hc : 4*y i ≤ (1-y i)^2 := by nlinarith [hu i hi,sq_nonneg (y i)]
    linarith only [mul_le_mul_of_nonneg_left hc (hy i hi)]
  have he : 5/8 ≤ ∏ i ∈ S, (1-y i/4) := by
    have h0 := prod_union_bound (S:=S) (y:=fun i => y i/4)
      (fun i hi => by linarith [hy i hi]) (fun i hi => by linarith [hu i hi])
    rw [←sum_quotient] at h0
    linarith only [h0,hs]
  have hx' := pow_le_pow_left₀ (by norm_num) hx 2
  linarith only [h,mul_le_mul hx' he (by norm_num) (sq_nonneg _)]

lemma capped_gap {q s s' x x' p b b' : ℝ}
    (hq : 2 ≤ q) (hs : s' ≤ s) (hx : 239/1000 ≤ x)
    (hx' : x * (1+2*(s-s')) ≤ x') (hb : 0 ≤ b) (hb' : 96/100*b ≤ b')
    (hM : M ≤ 2*x - p + (6/10000)*b)
    (hY : b'/6 ≤ 1-2*x'+p)
    (hD : 0 ≤ (3*q/4-1/2)*(1-2*x'+p) - s' + (1-p)/2) :
    p/2 + q*b/30 ≤ q-s-(q-1/2)*M := by
  have h1 : (239/500)*(s-s') ≤ x'-x := by
    linarith only [hx',mul_le_mul_of_nonneg_right hx (sub_nonneg.mpr hs)]
  have h2 : s-s' ≤ (2*q-1)*(x'-x) := by
    have he : 0 ≤ x'-x := by linarith only [h1,hs]
    linarith only [h1,hs,mul_le_mul_of_nonneg_right hq he]
  have h3 := mul_le_mul_of_nonneg_left hM (show 0 ≤ q-1/2 by linarith)
  have h4 : 0 ≤ q := by linarith
  linarith only [h2,h3,hD,hb,mul_nonneg h4 hb,
    mul_le_mul_of_nonneg_left hb' h4,mul_le_mul_of_nonneg_left hY h4]

/-- The gain in the capped product pays for the truncation and the mixing error. -/
theorem deficit_lower (hy : ∀ i ∈ S, 0 ≤ y i) (hu : ∀ i ∈ S, y i ≤ 51/100)
    (hq : 2 ≤ (S.card:ℝ)) (hs : (∑ i ∈ S, y i) ≤ 3/2) (hx : 239/1000 ≤ X S y)
    (hM : M ≤ 2*X S y - P S (clip y) + (6/10000)*pairs S y) :
    P S (clip y)/2 + (S.card:ℝ)*pairs S y / 30 ≤ deficit S y M := by
  have h1 := clip_nn hy
  have h2 : ∀ i ∈ S, clip y i ≤ 1/2 := fun i _ => clip_half _ _
  have h3 : (∑ i ∈ S, clip y i) ≤ ∑ i ∈ S, y i := sum_le_sum (fun i _ => clip_le _ _)
  have h4 : X S y ≤ X S (clip y) := prod_le_prod₀
    (fun i hi => by linarith [hu i hi]) (fun i _ => by linarith [clip_le y i])
  exact capped_gap hq h3 hx (clip_X hu) (pairs_nn hy) (clip_pairs hy hu) hM
    (Y_lower h1 h2 (h3.trans hs) (hx.trans h4)) (gap_core h1 h2)

lemma deficit_rest (hy : ∀ j ∈ S, 0 ≤ y j) (hu : ∀ j ∈ S, y j ≤ 51/100)
    (hq : 2 ≤ (S.card:ℝ)) (hs : (∑ j ∈ S, y j) ≤ 3/2) (hx : 239/1000 ≤ X S y)
    (hM : M ≤ 2*X S y - P S (clip y) + (6/10000)*pairs S y)
    (hi : i ∈ S) (hi' : ∀ j ∈ S, y j ≤ y i) :
    (∑ j ∈ S.erase i, y j) ≤ 150 * deficit S y M := by
  have hd := deficit_lower hy hu hq hs hx hM
  have h0 := pairs_nn hy
  have h1 : 0 ≤ P S (clip y) := P_nn (fun j _ => clip_half _ _)
  have h2 := mul_le_mul_of_nonneg_right hq h0
  by_cases h : 1/10 ≤ y i
  · have he : pairs S y =
        pairs (S.erase i) y + y i * ∑ j ∈ S.erase i, y j := by
      simpa only [insert_erase hi] using pairs_insert (notMem_erase i S) y
    have ht : ∀ j ∈ S.erase i, 0 ≤ y j := fun j hj => hy j (mem_of_mem_erase hj)
    linarith only [hd,h1,h2,he,pairs_nn ht,mul_le_mul_of_nonneg_right h (sum_nonneg ht)]
  have hp := P_small hy (fun j hj => le_trans (hi' j hj) (le_of_not_ge h)) hs hx
  linarith only [hd,hp,h2,h0,hs,sum_erase_add _ y hi,hy i hi]

lemma reserve_gain (M y : ℝ) : reserve M y ≤ gain M y := min_le_left ..
lemma reserve_other (M y : ℝ) : reserve M y ≤ 1-M+y := min_le_right ..

lemma need_bounds {u : ℝ} (hu : 0 ≤ u) (hg : 0 ≤ gain M u) (hb : 0 < need M u) :
    0 < M ∧ 1-u < 1001/1000*M ∧ 1-M ≤ 2*u := by
  have h := reserve_gain M u
  have h' := reserve_other M u
  unfold need at hb
  unfold gain at h hb hg
  constructor
  · linarith
  constructor <;> linarith

lemma pair_bounds {u v : ℝ} (hu : u ≤ 1) (hm : 0 < M) (hv : 1-v < 1001/1000*M)
    (hp : M/2 ≤ (1+1/10000)*(1-u)*(1-v)) : u ≤ 51/100 := by
  have ht : M/2 ≤ (1+1/10000)*(1-u)*(1001/1000*M) :=
    hp.trans (mul_le_mul_of_nonneg_left hv.le (by linarith))
  by_contra! h
  linarith only [ht,hm,mul_lt_mul_of_pos_right h hm]

lemma sum_need (S : Finset α) (y : α → ℝ) (M : ℝ) :
    (∑ i ∈ S, need M (y i)) =
      M - 2*deficit S y M + (∑ i ∈ S, reserve M (y i))/1024 := by
  simp only [need,gain,deficit,sum_add_distrib,sum_sub_distrib,←sum_quotient,←mul_sum,
    sum_const,nsmul_eq_mul]
  ring

theorem disjoint_cost (hy : ∀ i ∈ S, 0 ≤ y i) (hu : ∀ i ∈ S, y i ≤ 51/100)
    (hq : 2 ≤ (S.card:ℝ)) (hs : (∑ i ∈ S, y i) ≤ 3/2) (hx : 239/1000 ≤ X S y)
    (hM : M ≤ 2*X S y - P S (clip y) + (6/10000)*pairs S y)
    (hm : M ≤ 1) (he : ∀ i ∈ S, 1-M ≤ 2*y i) :
    (∑ i ∈ S, need M (y i)) ≤ M := by
  have hn : S.Nonempty := card_pos.mp (by
    have h : (0:ℝ) < S.card := by linarith
    exact_mod_cast h)
  obtain ⟨i,hi,hi'⟩ := S.exists_max_image y hn
  have hr := deficit_rest hy hu hq hs hx hM hi hi'
  have hr0 : 0 ≤ ∑ j ∈ S.erase i, y j :=
    sum_nonneg (fun j hj => hy j (mem_of_mem_erase hj))
  have hd : 0 ≤ deficit S y M := by linarith
  have h1 : gain M (y i) ≤ 2*deficit S y M + 2*∑ j ∈ S.erase i, y j := by
    unfold gain deficit
    linarith only [sum_erase_add _ y hi,mul_nonneg
      (show 0 ≤ (S.card:ℝ)-1 by linarith) (sub_nonneg.mpr hm)]
  have h2 : (∑ j ∈ S.erase i, reserve M (y j)) ≤ 3*∑ j ∈ S.erase i, y j := by
    rw [mul_sum]
    apply sum_le_sum
    intro j hj
    linarith only [he j (mem_of_mem_erase hj),reserve_other M (y j)]
  rw [sum_need,←sum_erase_add _ (fun j => reserve M (y j)) hi]
  linarith only [hr,hd,h1,h2,reserve_gain M (y i)]

#print axioms deficit_lower
#print axioms disjoint_cost
end FixedSpacing
