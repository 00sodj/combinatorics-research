import TraceLayer

open Finset
open scoped Classical
noncomputable section
namespace TwoTraces
variable {α β : Type*} [Fintype α] [Fintype β]

/- In this formalization the two odd sizes are 2s+1 and 2r+1. -/
structure Frame (α β : Type*) [Fintype α] [Fintype β] (s r : ℕ) : Prop where
  left : Fintype.card α = 2*s+1
  right : Fintype.card β = 2*r+1

variable {s r : ℕ}
def Middle (s r : ℕ) (F : Fam α β) : Prop := ∀ A ∈ F, A.card = s+r+1

lemma opposite (h : Frame α β s r) {A : Member α β} (e : A.card = s+r+1) :
    Aᶜ.card = s+r+1 := by
  rw [card_compl,Fintype.card_sum,h.left,h.right,e]
  omega

lemma balance (h : Frame α β s r) {A : Member α β} (e : A.card = s+r+1) :
    (X A).card + r = (Y A).card + s := by
  have t := card_toLeft_add_card_toRight (u := A)
  have b := card_le_univ A.toRight
  unfold X Y
  rw [card_compl,h.right]
  rw [h.right] at b
  omega

lemma pack_size (h : Frame α β s r) {i : ℕ} (hi : i ≤ min s r)
    {p : Cell α β} (hp : p ∈ lev α (s-i) ×ˢ lev β (r-i)) :
    (pack p).card = s+r+1 := by
  obtain ⟨x,y⟩ := mem_product.mp hp
  simp only [mem_lev] at x y
  unfold pack
  rw [card_disjSum,x,card_compl,h.right,y]
  omega

lemma low_card (h : Frame α β s r) {F : Fam α β} (hF : Middle s r F)
    {i : ℕ} (hi : i ≤ min s r) :
    (low F (s-i) (r-i)).card =
      (F.filter fun A => (X A).card = s-i).card := by
  refine card_bij' (fun p _ => pack p) (fun A _ => (X A,Y A)) ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨e,a⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨a,by rw [X_pack]; exact mem_lev.mp (mem_product.mp e).1⟩
  · intro A ha
    obtain ⟨a,b⟩ := mem_filter.mp ha
    have e := balance h (hF A a)
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_lev.mpr b,mem_lev.mpr (by dsimp; omega)⟩,
      by rw [pack_XY]; exact a⟩
  · intro p hp; simp
  · intro A ha; exact pack_XY A

lemma high_card (h : Frame α β s r) {F : Fam α β} (hF : Middle s r F)
    {i : ℕ} (hi : i ≤ min s r) :
    (high F (s-i) (r-i)).card =
      (F.filter fun A => (X Aᶜ).card = s-i).card := by
  refine card_bij' (fun p _ => (pack p)ᶜ) (fun A _ => (X Aᶜ,Y Aᶜ)) ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨e,a⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨a,by rw [compl_compl,X_pack]; exact mem_lev.mp (mem_product.mp e).1⟩
  · intro A ha
    obtain ⟨a,b⟩ := mem_filter.mp ha
    have e := balance h (opposite h (hF A a))
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_lev.mpr b,mem_lev.mpr (by dsimp; omega)⟩,
      by rw [pack_XY,compl_compl]; exact a⟩
  · intro p hp; simp
  · intro A ha; rw [pack_XY,compl_compl]

def depth (s : ℕ) (A : Member α β) : ℕ :=
  if (X A).card ≤ s then s-(X A).card else s-(X Aᶜ).card

lemma depth_le (h : Frame α β s r) {A : Member α β} (ha : A.card = s+r+1) :
    depth s A ≤ min s r := by
  have x := balance h ha
  have y := balance h (opposite h ha)
  unfold depth
  split <;> omega

lemma fiber (h : Frame α β s r) {F : Fam α β} (hF : Middle s r F)
    {i : ℕ} (hi : i ≤ min s r) :
    (F.filter fun A => depth s A = i).card = amount F (s-i) (r-i) := by
  unfold amount
  rw [low_card h hF hi, high_card h hF hi]
  have a : F.filter (fun A => depth s A = i) =
      F.filter (fun A => (X A).card = s-i) ∪ F.filter (fun A => (X Aᶜ).card = s-i) := by
    ext A
    have u := card_le_univ (X A)
    rw [h.left] at u
    simp only [mem_filter,mem_union,depth,X_compl,card_compl,h.left]
    by_cases hA : A ∈ F
    · simp only [hA,true_and]
      split <;> omega
    · simp [hA]
  rw [a]
  apply card_union_of_disjoint
  apply disjoint_left.mpr
  intro A x y
  have hx := (mem_filter.mp x).2
  have hy := (mem_filter.mp y).2
  rw [X_compl,card_compl,h.left] at hy
  omega

theorem total (h : Frame α β s r) {F : Fam α β} (hF : Middle s r F) :
    F.card = ∑ i ∈ range (min s r + 1), amount F (s-i) (r-i) := by
  have ma : Set.MapsTo (depth s) (F : Set (Member α β))
      (range (min s r+1) : Set ℕ) :=
    fun A ha => mem_range.mpr (Nat.lt_succ_of_le (depth_le h (hF A ha)))
  rw [card_eq_sum_card_fiberwise ma]
  apply sum_congr rfl
  exact fun _ hi => fiber h hF (Nat.le_of_lt_succ (mem_range.mp hi))

theorem as_cell (h : Frame α β s r) {A : Member α β} (ha : A.card = s+r+1) :
    ∃ i ∈ range (min s r + 1), ∃ p ∈ lev α (s-i) ×ˢ lev β (r-i),
      pack p = A ∨ (pack p)ᶜ = A := by
  have d := depth_le h ha
  refine ⟨depth s A, mem_range.mpr (Nat.lt_succ_of_le d), ?_⟩
  unfold depth
  split
  · have z := balance h ha
    exact ⟨(X A,Y A),mem_product.mpr ⟨mem_lev.mpr (by dsimp; omega),
      mem_lev.mpr (by dsimp; omega)⟩, Or.inl (pack_XY A)⟩
  · have z := balance h (opposite h ha)
    have e : (X Aᶜ).card ≤ s := by rw [X_compl,card_compl,h.left]; omega
    exact ⟨(X Aᶜ,Y Aᶜ),mem_product.mpr ⟨mem_lev.mpr (by dsimp; omega),
      mem_lev.mpr (by dsimp; omega)⟩, Or.inr (by rw [pack_XY,compl_compl])⟩

#print axioms total
end TwoTraces
