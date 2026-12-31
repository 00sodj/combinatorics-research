import PivotEndpoint

/-! Partition a disagreement with the pivot according to the nearest
opposite signs on the two sides. Sign positions are zero based. -/

noncomputable section
open Finset Deep
open scoped Classical
namespace Mixed.Pivot

variable {n d m e k l i j s : ℕ} {P Q : Trace} {a b : ℤ} {f : Block → Prop}

def around (d i s : ℕ) (P : Trace) : Prop :=
  P (atTime d i) = -1 ∧ P (atTime d s) = -1 ∧
    ∀ z, i < z → z < s → 0 < P (atTime d z)

def D (d m i s : ℕ) (f : Block → Prop) (P : Trace) : Prop :=
  around d i s P ∧ ¬f (obs d m P)

def B (d m i s : ℕ) (f : Block → Prop) (P : Trace) : Prop :=
  around d i s (-P) ∧ f (obs d m P)

def sides (m j : ℕ) : Finset (ℕ × ℕ) := range j ×ˢ Ico (j+1) m

def center (d j : ℕ) (P : Trace) := 0 < P (atTime d j)

def Strong (m j : ℕ) (f : Block → Prop) : Prop :=
  MonInt m f ∧ f (range (j+1)) ∧ f (Ico j m)

lemma mem_sides {p : ℕ × ℕ} :
    p ∈ sides m j ↔ p.1 < j ∧ j < p.2 ∧ p.2 < m := by
  simp only [sides, mem_product, mem_range, mem_Ico]
  omega

lemma time_le (hn : n = d + 2*m + e) (hi : i < m) : atTime d i ≤ n := by
  unfold atTime; omega

lemma time_rev (hn : n = d + 2*m + e) (hi : i < m) :
    n - atTime e (m-1-i) = atTime d i := by
  unfold atTime; omega

lemma odd_obs (hn : n = d + 2*m + e) (hp : Walk n a b P)
    (ha : (a+d)%2 = 0) (hi : i < m) :
    P (atTime d i) % 2 ≠ 0 := by
  have h := hp.parity _ (time_le hn hi)
  unfold atTime at *
  omega

lemma obs_le (h : P ≤ Q) : obs d m P ⊆ obs d m Q := by
  intro i hi
  obtain ⟨hi,hp⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hi,lt_of_lt_of_le hp (h _)⟩

lemma obs_sub (d m : ℕ) (P : Trace) : obs d m P ⊆ range m := filter_subset _ _

lemma around_stable (h : ∀ t, atTime d i ≤ t → t ≤ atTime d s → Q t = P t)
    (his : i < s) (hp : around d i s P) : around d i s Q := by
  have ht : atTime d i ≤ atTime d s := by unfold atTime; omega
  refine ⟨(h _ le_rfl ht).trans hp.1,(h _ ht le_rfl).trans hp.2.1,?_⟩
  intro z hi hz
  rw [h _ (by unfold atTime; omega) (by unfold atTime; omega)]
  exact hp.2.2 z hi hz

theorem D_local (hn : n = d + 2*m + e) (his : i < s) (hs : s < m)
    (hf : MonInt m f) :
    Local n (atTime d i) (atTime e (m-1-s)) (-1) false (D d m i s f) := by
  refine ⟨by unfold atTime; omega,?_,?_⟩
  · intro X hx
    rw [time_rev hn hs]
    exact ⟨hx.1.1,hx.1.2.1⟩
  intro X Y ho he hx
  rw [time_rev hn hs] at he
  have h : Y ≤ X := fun t => ho t
  exact ⟨around_stable he his hx.1,
    fun hy => hx.2 (hf.1 _ _ (obs_le h) (obs_sub ..) hy)⟩

theorem B_local (hn : n = d + 2*m + e) (his : i < s) (hs : s < m)
    (hf : MonInt m f) :
    Local n (atTime d i) (atTime e (m-1-s)) 1 true (B d m i s f) := by
  refine ⟨by unfold atTime; omega,?_,?_⟩
  · intro X hx
    rw [time_rev hn hs]
    have h1 := hx.1.1
    have h2 := hx.1.2.1
    simp only [Pi.neg_apply] at h1 h2
    omega
  intro X Y ho he hx
  rw [time_rev hn hs] at he
  have h : X ≤ Y := fun t => ho t
  refine ⟨around_stable ?_ his hx.1,hf.1 _ _ (obs_le h) (obs_sub ..) hx.2⟩
  intro t hi ht
  simp only [Pi.neg_apply,he t hi ht]

lemma around_unique {p q : ℕ × ℕ} (hp : p ∈ sides m j) (hq : q ∈ sides m j)
    (hp' : around d p.1 p.2 P) (hq' : around d q.1 q.2 P) : p = q := by
  obtain ⟨h1,h2,_⟩ := mem_sides.mp hp
  obtain ⟨h3,h4,_⟩ := mem_sides.mp hq
  have i1 := hp'.1
  have i2 := hq'.1
  have s1 := hp'.2.1
  have s2 := hq'.2.1
  apply Prod.ext
  · by_cases h : p.1 < q.1
    · have hz := hp'.2.2 q.1 h (by omega)
      omega
    by_cases h' : q.1 < p.1
    · have hz := hq'.2.2 p.1 h' (by omega)
      omega
    omega
  by_cases h : p.2 < q.2
  · have hz := hq'.2.2 p.2 (by omega) h
    omega
  by_cases h' : q.2 < p.2
  · have hz := hp'.2.2 q.2 (by omega) h'
    omega
  omega

lemma two_steps (hn : n = d + 2*m + e) (hp : Walk n a b P) (hi : i+1 < m) :
    P (atTime d i) - 2 ≤ P (atTime d (i+1)) ∧
    P (atTime d (i+1)) ≤ P (atTime d i) + 2 := by
  have h := time_le hn hi
  have he : atTime d (i+1) = atTime d i + 1 + 1 := by unfold atTime; omega
  rw [he] at h ⊢
  have h1 := hp.2.2.2 (atTime d i) (by omega)
  have h2 := hp.2.2.2 (atTime d i+1) (by omega)
  omega

lemma around_exists (hn : n = d + 2*m + e) (hp : Walk n a b P)
    (ha : (a+d)%2 = 0) (_hj : j < m) (hc : center d j P)
    (hl : ∃ i < j, ¬center d i P) (hr : ∃ s, j < s ∧ s < m ∧ ¬center d s P) :
    ∃ p ∈ sides m j, around d p.1 p.2 P := by
  let L := (range j).filter (fun z => ¬center d z P)
  let R := (Ico (j+1) m).filter (fun z => ¬center d z P)
  have hL : L.Nonempty := by
    obtain ⟨z,hz,h⟩ := hl
    exact ⟨z,mem_filter.mpr ⟨mem_range.mpr hz,h⟩⟩
  have hR : R.Nonempty := by
    obtain ⟨z,hz,hz',h⟩ := hr
    exact ⟨z,mem_filter.mpr ⟨mem_Ico.mpr ⟨hz,hz'⟩,h⟩⟩
  let u := L.max' hL
  let v := R.min' hR
  have hu : u ∈ L := max'_mem _ _
  have hv : v ∈ R := min'_mem _ _
  have huj : u < j := mem_range.mp (mem_filter.mp hu).1
  obtain ⟨hvj,hvm⟩ := mem_Ico.mp (mem_filter.mp hv).1
  have hm : ∀ z, u < z → z < v → 0 < P (atTime d z) := by
    intro z hz hz'
    by_cases he : z = j
    · exact he.symm ▸ hc
    by_contra h
    by_cases h' : z < j
    · have hmem : z ∈ L := mem_filter.mpr ⟨mem_range.mpr h',h⟩
      have hmax : z ≤ u := le_max' _ _ hmem
      omega
    have hmem : z ∈ R := mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,h⟩
    have hmin : v ≤ z := min'_le _ _ hmem
    omega
  refine ⟨(u,v),mem_sides.mpr ⟨huj,hvj,hvm⟩,?_,?_,hm⟩
  · have h1 := two_steps hn hp (show u+1 < m by omega)
    have h2 := hm (u+1) (by omega) (by omega)
    have h3 := odd_obs hn hp ha (show u < m by omega)
    have h4 : ¬0 < P (atTime d u) := (mem_filter.mp hu).2
    change P (atTime d u) = -1
    omega
  have h1 := two_steps hn hp (show v-1+1 < m by omega)
  rw [show v-1+1 = v by omega] at h1
  have h2 := hm (v-1) (by omega) (by omega)
  have h3 := odd_obs hn hp ha hvm
  have h4 : ¬0 < P (atTime d v) := (mem_filter.mp hv).2
  change P (atTime d v) = -1
  omega

lemma lost_exists (hn : n = d + 2*m + e) (hp : Walk n a b P)
    (ha : (a+d)%2 = 0) (hj : j < m) (hf : Strong m j f)
    (hc : center d j P) (hnot : ¬f (obs d m P)) :
    ∃ p ∈ sides m j, D d m p.1 p.2 f P := by
  have hl : ∃ z < j, ¬center d z P := by
    by_contra! h
    refine hnot (hf.1.1 _ _ ?_ (obs_sub ..) hf.2.1)
    intro z hz
    have h' := mem_range.mp hz
    refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩
    by_cases he : z = j
    · subst z; exact hc
    exact h z (by omega)
  have hr : ∃ z, j < z ∧ z < m ∧ ¬center d z P := by
    by_contra! h
    refine hnot (hf.1.1 _ _ ?_ (obs_sub ..) hf.2.2)
    intro z hz
    obtain ⟨h1,h2⟩ := mem_Ico.mp hz
    refine mem_filter.mpr ⟨mem_range.mpr h2,?_⟩
    by_cases he : z = j
    · subst z; exact hc
    exact h z (by omega) h2
  obtain ⟨p,hp',he⟩ := around_exists hn hp ha hj hc hl hr
  exact ⟨p,hp',he,hnot⟩

lemma won_exists (hn : n = d + 2*m + e) (hp : Walk n a b P)
    (ha : (a+d)%2 = 0) (hj : j < m) (hf : Strong m j f)
    (hc : ¬center d j P) (hyes : f (obs d m P)) :
    ∃ p ∈ sides m j, B d m p.1 p.2 f P := by
  have hctr : center d j (-P) := by
    have h := odd_obs hn hp ha hj
    unfold center at *
    simp only [Pi.neg_apply]
    omega
  have hl : ∃ z < j, ¬center d z (-P) := by
    have hh : ¬Disjoint (obs d m P) (range (j+1)) :=
      fun h => hf.1.2 _ _ (obs_sub ..) (range_mono hj) h hyes hf.2.1
    obtain ⟨z,hz,hz'⟩ := not_disjoint_iff.mp hh
    have h1 := mem_range.mp hz'
    have h2 : center d z P := (mem_filter.mp hz).2
    have hne : z ≠ j := fun h => hc (h ▸ h2)
    refine ⟨z,by omega,?_⟩
    unfold center at *
    simp only [Pi.neg_apply]
    omega
  have hr : ∃ z, j < z ∧ z < m ∧ ¬center d z (-P) := by
    have hh : ¬Disjoint (obs d m P) (Ico j m) :=
      fun h => hf.1.2 _ _ (obs_sub ..) (fun _ hz => mem_range.mpr (mem_Ico.mp hz).2)
        h hyes hf.2.2
    obtain ⟨z,hz,hz'⟩ := not_disjoint_iff.mp hh
    obtain ⟨h1,h2⟩ := mem_Ico.mp hz'
    have h3 : center d z P := (mem_filter.mp hz).2
    have hne : z ≠ j := fun h => hc (h ▸ h3)
    refine ⟨z,by omega,h2,?_⟩
    unfold center at *
    simp only [Pi.neg_apply]
    omega
  obtain ⟨p,hp',he⟩ := around_exists hn (Sync.neg_walk hp) (by omega) hj hctr hl hr
  exact ⟨p,hp',he,hyes⟩

/-- Count by the uniquely determined index of a disjoint finite cover. -/
lemma split_num {α : Type} (T : Finset α) (g : Trace → Prop) (G : α → Trace → Prop)
    (he : ∀ P, Walk n (endpt d k) (endpt e l) P → (g P ↔ ∃ p ∈ T, G p P))
    (hu : ∀ P p q, p ∈ T → q ∈ T → G p P → G q P → p = q) :
    num n d e k l g = ∑ p ∈ T, num n d e k l (G p) := by
  simp only [num,size,← Heat.sum_count]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro P hp
  have h := he P (mem_paths.mp hp)
  by_cases hg : g P
  · obtain ⟨p,hp',hgp⟩ := h.mp hg
    rw [sum_eq_single_of_mem p hp']
    · simp [hg,hgp]
    intro q hq hn
    have h' : ¬ G q P := fun hq' => hn (hu P q p hq hp' hq' hgp)
    simp [h']
  rw [ite_eq_right hg]
  symm
  apply sum_eq_zero
  intro p hp'
  have h' : ¬G p P := fun hp'' => hg (h.mpr ⟨p,hp',hp''⟩)
  simp [h']

def test (d m : ℕ) (f : Block → Prop) (P : Trace) := f (obs d m P)

lemma gap_split (hn : n = d + 2*m + e) (hj : j < m) (hf : Strong m j f) (k l : ℕ) :
    num n d e k l (center d j) - num n d e k l (test d m f) =
      ∑ p ∈ sides m j, (num n d e k l (D d m p.1 p.2 f) -
        num n d e k l (B d m p.1 p.2 f)) := by
  let bad := fun P => center d j P ∧ ¬test d m f P
  let good := fun P => ¬center d j P ∧ test d m f P
  have hbad : num n d e k l bad =
      ∑ p ∈ sides m j, num n d e k l (D d m p.1 p.2 f) := by
    apply split_num
    · intro X hx
      constructor
      · exact fun h => lost_exists hn hx (by unfold endpt; omega) hj hf h.1 h.2
      rintro ⟨p,hp,h⟩
      obtain ⟨hi,hs,_⟩ := mem_sides.mp hp
      exact ⟨h.1.2.2 j hi hs,h.2⟩
    exact fun _ _ _ hp hq hx hy => around_unique hp hq hx.1 hy.1
  have hgood : num n d e k l good =
      ∑ p ∈ sides m j, num n d e k l (B d m p.1 p.2 f) := by
    apply split_num
    · intro X hx
      constructor
      · exact fun h => won_exists hn hx (by unfold endpt; omega) hj hf h.1 h.2
      rintro ⟨p,hp,h⟩
      obtain ⟨hi,hs,_⟩ := mem_sides.mp hp
      have hh := h.1.2.2 j hi hs
      simp only [Pi.neg_apply] at hh
      exact ⟨by unfold center; omega,h.2⟩
    exact fun _ _ _ hp hq hx hy => around_unique hp hq hx.1 hy.1
  rw [sum_sub_distrib,←hbad,←hgood]
  simp only [num,size,← Heat.sum_count,←sum_sub_distrib]
  refine sum_congr rfl ?_
  intro X _
  by_cases hc : center d j X <;> by_cases ht : test d m f X <;> simp [bad,good,hc,ht]

#print axioms D_local
#print axioms B_local
#print axioms gap_split

end Mixed.Pivot
