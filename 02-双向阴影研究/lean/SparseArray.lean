import SparsePin

/-! Simultaneous monotone sampling by a finite sequence of common ranks.
The sign constraints are exposed first, so that the antipodal comparison
is only needed on the observed coordinates. -/

noncomputable section
open Finset Deep
open scoped Classical
namespace Mixed.Sparse

variable {n d m e t N : ℕ} {I J K S U : Block} {x : Config}
  {E : Finset Trace} {P Q : Trace}

lemma tower (E : Finset Trace) (J : Block) (g : Trace → ℝ) :
    mean E (fun X => mean (cohort E J X) g) = mean E g := by
  let key : Trace → Trace := fun X i => if i ∈ J then X i else 0
  let H : Trace → ℝ := fun X => mean (cohort E J X) g
  have hmem : ∀ X ∈ E, key X ∈ E.image key := fun _ h => mem_image_of_mem _ h
  have hclass (X : Trace) :
      E.filter (fun P => key P = key X) = cohort E J X := by
    ext P
    rw [mem_filter,mem_cohort]
    apply and_congr_right'
    constructor
    · intro h i hi
      simpa only [key,ite_eq_left hi] using congrFun h i
    intro h
    funext i
    by_cases hi : i ∈ J
    · simp only [key,ite_eq_left hi,h i hi]
    simp only [key,ite_eq_right hi]
  change mean E H = mean E g
  unfold mean
  rw [←sum_fiberwise_of_maps_to hmem H,←sum_fiberwise_of_maps_to hmem g]
  apply congrArg (fun z : ℝ => z / (E.card:ℝ))
  apply sum_congr rfl
  intro u hu
  obtain ⟨X,hX,rfl⟩ := mem_image.mp hu
  rw [hclass]
  have hne : (cohort E J X).Nonempty := ⟨X,self_cohort hX J⟩
  calc
    _ = ∑ _ ∈ cohort E J X, mean (cohort E J X) g := by
      apply sum_congr rfl
      intro P hp
      rw [←hclass,mem_filter] at hp
      unfold H
      rw [←hclass,←hclass,hp.2]
    _ = _ := by rw [sum_const,nsmul_eq_mul,mean_mul hne]

structure Good (n d e : ℕ) (I J K : Block) (x : Config) : Prop where
  mem : ∀ S ⊆ I, x S ∈ base n d e I S
  mono : ∀ S U, S ⊆ U → U ⊆ I → ∀ i ∈ J, x S i ≤ x U i
  comp : ∀ S ⊆ I, ∀ i ∈ K, x S i ≤ -x (I \ S) i

/-- Given the exposed times J, a fresh path chosen uniformly subject to
the corresponding pins is marginally uniform on its entire sign class. -/
def Joint (n d e : ℕ) (I J K : Block) : Prop :=
  ∃ (α : Type) (A : Finset α), A.Nonempty ∧ ∃ x : α → Config,
    (∀ a ∈ A, Good n d e I J K (x a)) ∧
    ∀ S ⊆ I, ∀ g : Trace → ℝ,
      mean A (fun a => mean (cohort (base n d e I S) J (x a S)) g) = mean (base n d e I S) g

lemma first (hn : n = d + 2*m + e) (hI : I ⊆ range m) :
    Joint n d e I ∅ ∅ := by
  refine ⟨ℕ,{0},singleton_nonempty _,fun _ => Low.initialArray n d m,?_,?_⟩
  · intro a ha
    exact ⟨fun _ hs => start hn hI hs,by simp,by simp⟩
  intro S hs g
  simp only [empty_cohort,mean_const (singleton_nonempty _)]

variable {j : ℕ} {K' : Block}

/-- A fresh common rank b is read backwards only at a prescribed minus sign.
For j outside I all paths read b forwards. -/
def ticket (I S : Block) (N j b : ℕ) :=
  if j ∈ I ∧ j ∉ S then N-1-b else b

lemma ticket_lt (I S : Block) (j : ℕ) {b : ℕ} (hb : b < N) :
    ticket I S N j b < N := by unfold ticket; split <;> omega

lemma complementary (hj : j ∈ I) (S : Block) {b : ℕ} (hb : b < N) :
    N-1-ticket I S N j b = ticket I (I \ S) N j b := by
  by_cases h : j ∈ S
  · simp [ticket,hj,h]
  simp [ticket,hj,h]
  omega

lemma ticket_law {p : ℕ → Trace} (hp : Deck E t N p) (I S : Block) (j : ℕ)
    (g : Trace → ℝ) :
    mean (range N) (fun b => g (p (ticket I S N j b))) = mean E g := by
  unfold ticket
  by_cases h : j ∈ I ∧ j ∉ S
  · simp only [ite_eq_left h]
    rw [mean_reflect N (fun i => g (p i)),hp.law]
  simp only [h,ite_false,hp.law]

/-- Either expose a mark in phase one or an arbitrary remaining time in phase two. -/
def Stage (d t j : ℕ) (I J K K' : Block) : Prop :=
  (j ∈ I ∧ t = tick d j ∧ J = K ∧ K' = insert t K) ∨ (j ∉ I ∧ K' = K)

theorem advance (hn : n = d+2*m+e) (hI : I ⊆ range m)
    (hx : Good n d e I J K x) (hK : K ⊆ J) (hstage : Stage d t j I J K K')
    {p : Block → ℕ → Trace}
    (hp : ∀ S ⊆ I, Deck (cohort (base n d e I S) J (x S)) t N (p S))
    {b : ℕ} (hb : b < N) :
    Good n d e I (insert t J) K' (fun S => p S (ticket I S N j b)) := by
  let y := fun S => p S (ticket I S N j b)
  have hy (S : Block) (hs : S ⊆ I) :
      y S ∈ base n d e I S ∧ ∀ i ∈ J, y S i = x S i :=
    mem_cohort.mp ((hp S hs).mem _ (ticket_lt I S j hb))
  change Good n d e I (insert t J) K' y
  refine ⟨fun S hs => (hy S hs).1,?_,?_⟩
  · intro S U hsu hu i hi
    have hs : S ⊆ I := Subset.trans hsu hu
    rcases mem_insert.mp hi with hit|hi'
    · rw [hit]
      by_cases hd : j ∈ I ∧ j ∉ S ∧ j ∈ U
      · have he : t = tick d j := hstage.elim (fun h => h.2.1)
          (fun h => False.elim (h.1 hd.1))
        rw [he]
        have h1 := mt (positive_iff (hy S hs).1 hd.1).mp hd.2.1
        have h2 := (positive_iff (hy U hu).1 hd.1).mpr hd.2.2
        omega
      have he : ticket I S N j b = ticket I U N j b := by
        unfold ticket
        have je : j ∈ S → j ∈ U := fun h => hsu h
        split <;> split <;> first | rfl | grind
      unfold y
      rw [he]
      exact compare_decks (hp S hs) (hp U hu)
        (pin_order n d I le_rfl le_rfl (by omega) hsu (hx.mono S U hsu hu) t)
        (ticket_lt I U j hb)
    rw [(hy S hs).2 i hi',(hy U hu).2 i hi']
    exact hx.mono S U hsu hu i hi'
  intro S hs i hi
  by_cases hi' : i ∈ K
  · rw [(hy S hs).2 i (hK hi'),(hy (I \ S) sdiff_subset).2 i (hK hi')]
    exact hx.comp S hs i hi'
  rcases hstage with ⟨hj,_,he,rfl⟩|⟨_,rfl⟩
  · have hit : i = t := (mem_insert.mp hi).resolve_right hi'
    subst i
    have hneg : ∀ i ∈ J, x S i ≤ -x (I \ S) i := by rw [he]; exact hx.comp S hs
    have hc := compare_decks (hp S hs) (reflect_deck (hp _ sdiff_subset))
      (reflected_order hn hI hs hneg t) (ticket_lt I S j hb)
    rw [complementary hj S hb,Pi.neg_apply] at hc
    exact hc
  exact False.elim (hi' hi)

/-- Every conditional population divides one common grid size. -/
lemma grid (t : ℕ) (hx : Good n d e I J K x) (hs : S ⊆ I) :
    ∃ p, Deck (cohort (base n d e I S) J (x S)) t
      (paths n (-(d:ℤ)) (-(e:ℤ))).card.factorial p := by
  apply deck_exists t (Nat.factorial_pos _)
  apply Nat.dvd_factorial
  · exact card_pos.mpr ⟨x S,self_cohort (hx.mem S hs) J⟩
  exact card_le_card (fun P h => (mem_filter.mp (mem_cohort.mp h).1).1)

theorem step (hn : n = d+2*m+e) (hI : I ⊆ range m)
    (hjoint : Joint n d e I J K) (hK : K ⊆ J) (hstage : Stage d t j I J K K') :
    Joint n d e I (insert t J) K' := by
  obtain ⟨α,A,hA,x,hx,hlaw⟩ := hjoint
  let N := (paths n (-(d:ℤ)) (-(e:ℤ))).card.factorial
  have hN : 0 < N := Nat.factorial_pos _
  have hp' : ∀ (a : α) (S : Block), ∃ p, a ∈ A → S ⊆ I →
      Deck (cohort (base n d e I S) J (x a S)) t N p := by
    intro a S
    by_cases h : a ∈ A ∧ S ⊆ I
    · obtain ⟨p,hp⟩ := grid t (hx a h.1) h.2
      exact ⟨p,fun _ _ => hp⟩
    exact ⟨0,fun ha hs => False.elim (h ⟨ha,hs⟩)⟩
  choose p hp using hp'
  let y : α × ℕ → Config := fun z S => p z.1 S (ticket I S N j z.2)
  refine ⟨α × ℕ,A ×ˢ range N,hA.product ⟨0,mem_range.mpr hN⟩,y,?_,?_⟩
  · rintro ⟨a,b⟩ hz
    obtain ⟨ha,hb⟩ := mem_product.mp hz
    exact advance hn hI (hx a ha) hK hstage (fun S hs => hp a S ha hs) (mem_range.mp hb)
  intro S hs g
  let G := fun X => mean (cohort (base n d e I S) (insert t J) X) g
  change mean (A ×ˢ range N) (fun z => G (y z S)) = _
  rw [mean_pair]
  calc
    _ = mean A (fun a => mean (cohort (base n d e I S) J (x a S)) G) := by
      apply mean_congr
      intro a ha
      exact ticket_law (hp a S ha hs) I S j G
    _ = mean (base n d e I S) G := hlaw S hs G
    _ = _ := tower _ _ _

theorem observe (hn : n = d+2*m+e) (hI : I ⊆ range m) {H : Block} (hH : H ⊆ I) :
    Joint n d e I (H.image (tick d)) (H.image (tick d)) := by
  induction H using Finset.induction_on with
  | empty =>
    rw [image_empty]
    exact first hn hI
  | @insert j H _ ih =>
    have hj : j ∈ I := hH (mem_insert_self j H)
    have hh : H ⊆ I := Subset.trans (subset_insert _ _) hH
    rw [image_insert]
    exact step (j:=j) hn hI (ih hh) (Subset.refl _) (Or.inl ⟨hj,rfl,rfl,rfl⟩)

theorem complete (hn : n = d+2*m+e) (hI : I ⊆ range m) (T : Block) :
    Joint n d e I (T ∪ I.image (tick d)) (I.image (tick d)) := by
  induction T using Finset.induction_on with
  | empty =>
    rw [empty_union]
    exact observe hn hI (Subset.refl _)
  | @insert t T _ ih =>
    rw [insert_union]
    have hm : m ∉ I := fun h => (lt_irrefl m) (mem_range.mp (hI h))
    exact step (j:=m) hn hI ih subset_union_right (Or.inr ⟨hm,rfl⟩)

/-- Finite simultaneous sampling. The second order constraint is deliberately
restricted to the selected marks, whereas the first holds at every time. -/
theorem uniform_arrays (hn : n = d+2*m+e) (hI : I ⊆ range m) :
    ∃ (α : Type) (A : Finset α) (x : α → Config), A.Nonempty ∧
      (∀ a ∈ A, ∀ S ⊆ I, x a S ∈ base n d e I S) ∧
      (∀ a ∈ A, ∀ S U, S ⊆ U → U ⊆ I → x a S ≤ x a U) ∧
      (∀ a ∈ A, ∀ S ⊆ I, ∀ i ∈ I, x a S (tick d i) ≤ -x a (I \ S) (tick d i)) ∧
      ∀ S ⊆ I, ∀ g : Trace → ℝ, mean A (fun a => g (x a S)) = mean (base n d e I S) g := by
  let J := range (n+1) ∪ I.image (tick d)
  have hJ (i : ℕ) (hi : i ≤ n) : i ∈ J := mem_union_left _ (mem_range.mpr (by omega))
  obtain ⟨α,A,hA,x,hx,hlaw⟩ := complete hn hI (range (n+1))
  refine ⟨α,A,x,hA,fun a ha => (hx a ha).mem,?_,?_,?_⟩
  · intro a ha S U hsu hu i
    by_cases hi : i ≤ n
    · exact (hx a ha).mono S U hsu hu i (hJ i hi)
    have hw (S : Block) (hs : S ⊆ I) := (mem_cell.mp ((hx a ha).mem S hs)).1
    rw [(hw S (Subset.trans hsu hu)).2.2.1 i (by omega),(hw U hu).2.2.1 i (by omega)]
  · intro a ha S hs i hi
    exact (hx a ha).comp S hs _ (mem_image_of_mem _ hi)
  intro S hs g
  rw [←hlaw S hs g]
  apply mean_congr
  intro a ha
  have hm := (hx a ha).mem S hs
  have hne : (cohort (base n d e I S) J (x a S)).Nonempty :=
    ⟨x a S,self_cohort hm J⟩
  rw [←mean_const hne (g (x a S))]
  apply mean_congr
  intro P hp
  apply congrArg g
  funext i
  obtain ⟨hw,hp'⟩ := mem_cohort.mp hp
  by_cases hi : i ≤ n
  · exact (hp' i (hJ i hi)).symm
  rw [(mem_cell.mp hm).1.2.2.1 i (by omega),(mem_cell.mp hw).1.2.2.1 i (by omega)]

#print axioms tower
#print axioms advance
#print axioms step
#print axioms uniform_arrays
end Mixed.Sparse
