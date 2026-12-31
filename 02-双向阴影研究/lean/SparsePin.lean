import SparseMean

/-! Ordered conditional distributions with arbitrary previously sampled heights. -/

noncomputable section
open Finset Deep Mixed.Splice
open scoped Classical
namespace Mixed.Sparse

variable {n d m e j : ℕ} {a b c z : ℤ} {P Q X Y : Trace}
  {I S U J : Block} {E : Finset Trace}

def tick (d i : ℕ) : ℕ := d+2*i+1

def mark (d : ℕ) (I : Block) (P : Trace) : Block :=
  I.filter (fun i => 0 < P (tick d i))

def cell (n d : ℕ) (I : Block) (a b : ℤ) (S : Block) : Finset Trace :=
  (paths n a b).filter (fun P => mark d I P = S)

abbrev base (n d e : ℕ) (I S : Block) := cell n d I (-(d:ℤ)) (-(e:ℤ)) S

def cohort (E : Finset Trace) (J : Block) (X : Trace) : Finset Trace :=
  E.filter (fun P => ∀ i ∈ J, P i = X i)

lemma mark_eq (hI : I ⊆ range m) (d : ℕ) (P : Trace) :
    mark d I P = obs d m P ∩ I := by
  ext i
  rw [mark,obs,mem_inter,mem_filter,mem_filter]
  exact ⟨fun h => ⟨⟨hI h.1,h.2⟩,h.1⟩,fun h => ⟨h.2,h.1.2⟩⟩

lemma mem_cell :
    P ∈ cell n d I a b S ↔ Walk n a b P ∧ mark d I P = S := by
  simp [cell]

lemma positive_iff (hp : P ∈ cell n d I a b S) (hj : j ∈ I) :
    0 < P (tick d j) ↔ j ∈ S := by
  rw [←(mem_cell.mp hp).2,mark,mem_filter,and_iff_right hj]

lemma mem_cohort :
    P ∈ cohort E J X ↔ P ∈ E ∧ ∀ i ∈ J, P i = X i := mem_filter

lemma self_cohort (hp : P ∈ E) (J : Block) : P ∈ cohort E J P :=
  mem_cohort.mpr ⟨hp,fun _ _ => rfl⟩

lemma empty_cohort (E : Finset Trace) (X : Trace) : cohort E ∅ X = E := by
  ext P
  simp [mem_cohort]

lemma tick_le (hn : n = d + 2*m + e) (hI : I ⊆ range m) (hj : j ∈ I) :
    tick d j ≤ n := by
  have h := mem_range.mp (hI hj)
  unfold tick
  omega

lemma start (hn : n = d + 2*m + e) (hI : I ⊆ range m) (hs : S ⊆ I) :
    Low.initialArray n d m S ∈ base n d e I S := by
  obtain ⟨hp,hm⟩ := mem_stratum.mp (Low.initial_mem hn (Subset.trans hs hI))
  exact mem_cell.mpr ⟨hp,by rw [mark_eq hI,hm,inter_eq_left.mpr hs]⟩

/-- Interval exchange with barriers both for different prescribed signs
and for different prescribed heights. Unpinned heights need no constraints. -/
theorem pin_test (n d : ℕ) (I : Block)
    (hstart : a ≤ c) (hend : b ≤ z) (hpar : (a-c)%2 = 0)
    (hsu : S ⊆ U) (hpin : ∀ i ∈ J, X i ≤ Y i)
    (χ : Trace → Prop) (hχ : ∀ P Q, P ≤ Q → χ P → χ Q) :
    ((cohort (cell n d I a b S) J X).filter χ).card *
      (cohort (cell n d I c z U) J Y).card ≤
    (cohort (cell n d I a b S) J X).card *
      ((cohort (cell n d I c z U) J Y).filter χ).card := by
  let D := fun i => (i ∈ J ∧ X i < Y i) ∨
    ∃ j ∈ I, i = tick d j ∧ j ∉ S ∧ j ∈ U
  rw [←card_product,←card_product]
  refine card_le_card_of_injOn (exchange n D) ?_ (exchange_twice n D).injective.injOn
  rintro ⟨P,Q⟩ hpq
  obtain ⟨hpχ,hq'⟩ := mem_product.mp hpq
  dsimp only at hpχ hq'
  obtain ⟨hp',hχP⟩ := mem_filter.mp hpχ
  obtain ⟨hp,hX⟩ := mem_cohort.mp hp'
  obtain ⟨hq,hY⟩ := mem_cohort.mp hq'
  obtain ⟨hpw,hs⟩ := mem_cell.mp hp
  obtain ⟨hqw,hu⟩ := mem_cell.mp hq
  have hbar : ∀ i ≤ n, D i → P i < Q i := by
    rintro i _ (⟨hi,h⟩|⟨j,hj,rfl,hj',hj''⟩)
    · rwa [hX i hi,hY i hi]
    exact lt_of_le_of_lt (le_of_not_gt (mt (positive_iff hp hj).mp hj'))
      ((positive_iff hq hj).mpr hj'')
  have hfix (i : ℕ) (hi : i ∈ J) :
      swap n D P Q i = X i ∧ swap n D Q P i = Y i := by
    by_cases hd : D i
    · rw [fixed_barrier hd,fixed_barrier hd]
      exact ⟨hX i hi,hY i hi⟩
    have he : X i = Y i := le_antisymm (hpin i hi)
      (le_of_not_gt (fun h => hd (Or.inl ⟨hi,h⟩)))
    simp only [swap,hX i hi,hY i hi,he,ite_self,and_self]
  have hsame (j : ℕ) (hj : j ∈ I) :
      (0 < swap n D P Q (tick d j) ↔ 0 < P (tick d j)) ∧
      (0 < swap n D Q P (tick d j) ↔ 0 < Q (tick d j)) := by
    by_cases hd : D (tick d j)
    · simp only [fixed_barrier hd,iff_self,and_self]
    have he : j ∈ S ↔ j ∈ U := ⟨fun h => hsu h,fun h => by
      by_contra h'
      exact hd (Or.inr ⟨j,hj,rfl,h',h⟩)⟩
    unfold swap
    rw [cut_comm n D Q P]
    split
    · rw [positive_iff hp hj,positive_iff hq hj,he]
      exact ⟨Iff.rfl,Iff.rfl⟩
    exact ⟨Iff.rfl,Iff.rfl⟩
  have h1 : mark d I (swap n D P Q) = S := by
    rw [←hs]
    ext j
    rw [mark,mark,mem_filter,mem_filter]
    exact and_congr_right (fun hj => (hsame j hj).1)
  have h2 : mark d I (swap n D Q P) = U := by
    rw [←hu]
    ext j
    rw [mark,mark,mem_filter,mem_filter]
    exact and_congr_right (fun hj => (hsame j hj).2)
  apply mem_product.mpr
  exact ⟨mem_cohort.mpr ⟨mem_cell.mpr ⟨walk D hpw hqw,h1⟩,fun i hi => (hfix i hi).1⟩,
    mem_filter.mpr ⟨mem_cohort.mpr ⟨mem_cell.mpr ⟨walk D hqw hpw,h2⟩,
      fun i hi => (hfix i hi).2⟩,hχ _ _ (dominates hpw hqw hstart hend hpar hbar) hχP⟩⟩

theorem pin_order (n d : ℕ) (I : Block)
    (hstart : a ≤ c) (hend : b ≤ z) (hpar : (a-c)%2 = 0)
    (hsu : S ⊆ U) (hpin : ∀ i ∈ J, X i ≤ Y i) (t : ℕ) :
    Dominates (cohort (cell n d I a b S) J X) (cohort (cell n d I c z U) J Y) t :=
  by
    intro h
    convert pin_test n d I hstart hend hpar hsu hpin (fun P => h ≤ P t)
      (fun _ _ hpq h' => le_trans h' (hpq t)) using 1 <;> congr 4

lemma unpinned (n d e k l : ℕ) (I S : Block)
    (χ : Trace → Prop) (hχ : ∀ P Q, P ≤ Q → χ P → χ Q) :
    ((base n d e I S).filter χ).card * (cell n d I (2*(k:ℤ)-d) (2*(l:ℤ)-e) S).card ≤
    (base n d e I S).card * ((cell n d I (2*(k:ℤ)-d) (2*(l:ℤ)-e) S).filter χ).card := by
  simpa only [empty_cohort] using pin_test (J:=∅) (X:=0) (Y:=0)
    (a:=-(d:ℤ)) (b:=-(e:ℤ)) (c:=2*(k:ℤ)-d) (z:=2*(l:ℤ)-e)
    n d I (by omega) (by omega) (by omega) (Subset.refl S) (fun _ _ => le_rfl) χ hχ

lemma neg_cell (hn : n = d+2*m+e) (hI : I ⊆ range m) (hpar : (a-d)%2=0)
    (hp : P ∈ cell n d I a b S) : -P ∈ cell n d I (-a) (-b) (I \ S) := by
  have hw := (mem_cell.mp hp).1
  refine mem_cell.mpr ⟨Sync.neg_walk hw,?_⟩
  ext j
  rw [mark,mem_filter,mem_sdiff]
  apply and_congr_right
  intro hj
  have hz := hw.parity _ (tick_le hn hI hj)
  rw [←positive_iff hp hj,Pi.neg_apply]
  unfold tick at *
  omega

lemma reflected (hn : n = d+2*m+e) (hI : I ⊆ range m) (hs : S ⊆ I) (J : Block) (Y : Trace) :
    (cohort (base n d e I (I \ S)) J Y).image (fun P => -P) =
       cohort (cell n d I d e S) J (-Y) := by
  ext Q
  constructor
  · intro h
    obtain ⟨P,hp,rfl⟩ := mem_image.mp h
    obtain ⟨hp',hY⟩ := mem_cohort.mp hp
    have hw := neg_cell hn hI (by omega) hp'
    have he : I \ (I \ S) = S := by
      ext j
      simp only [mem_sdiff]
      exact ⟨fun h => by by_contra h'; exact h.2 ⟨h.1,h'⟩,fun h => ⟨hs h,fun hh => hh.2 h⟩⟩
    rw [neg_neg,neg_neg,he] at hw
    exact mem_cohort.mpr ⟨hw,fun i hi => by simp [hY i hi]⟩
  intro h
  obtain ⟨hq,hY⟩ := mem_cohort.mp h
  refine mem_image.mpr ⟨-Q,mem_cohort.mpr ⟨neg_cell hn hI (by omega) hq,?_⟩,neg_neg Q⟩
  intro i hi
  simp [hY i hi]

theorem reflected_order (hn : n = d+2*m+e) (hI : I ⊆ range m) (hs : S ⊆ I)
    (hpin : ∀ i ∈ J, X i ≤ -Y i) (t : ℕ) :
    Dominates (cohort (base n d e I S) J X)
      ((cohort (base n d e I (I \ S)) J Y).image (fun P => -P)) t := by
  rw [reflected hn hI hs]
  exact pin_order n d I (by omega) (by omega) (by omega) (Subset.refl S) hpin t

#print axioms pin_test
#print axioms pin_order
#print axioms unpinned
#print axioms reflected_order
end Mixed.Sparse
