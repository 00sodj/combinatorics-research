import TraceCount

open Finset
open scoped Classical
noncomputable section
namespace TwoTraces
variable {α β : Type*} [Fintype α] [Fintype β]

variable {s r : ℕ}

def best (s r : ℕ) (W : Member α β) : Fam α β :=
  (lev (α ⊕ β) (s+r+1)).filter fun A =>
    if (X A).card ≤ s then X W ⊆ X A ∧ Y W ⊆ Y A
    else ¬Disjoint (X A) (X W) ∧ ¬Disjoint (Y A) (Y W)

theorem best_middle (s r : ℕ) (W : Member α β) : Middle s r (best s r W) :=
  fun _ ha => mem_lev.mp (mem_filter.mp ha).1

lemma best_self {W : Member α β} (e : W.card = s+r+1)
    (hx : (X W).card ≤ s) : W ∈ best s r W :=
  mem_filter.mpr ⟨mem_lev.mpr e, by rw [ite_eq_left hx]; simp⟩

lemma majority {a b : Finset α} (h : Fintype.card α < a.card+b.card) :
    ¬ Disjoint a b := by
  intro d
  have hm := card_le_univ (a ∪ b)
  rw [card_union_of_disjoint d] at hm
  omega

omit [Fintype α] in
lemma meet_same {a b u : Finset α} (hu : 0 < u.card)
    (ha : u ⊆ a) (hb : u ⊆ b) : ¬ Disjoint a b := by
  obtain ⟨x,hx⟩ := card_pos.mp hu
  exact not_disjoint_iff.mpr ⟨x,ha hx,hb hx⟩

theorem best_meets (h : Frame α β s r) {W : Member α β}
    (hx : 0 < (X W).card) (hy : 0 < (Y W).card) : Meets (best s r W) := by
  intro A ha B hb
  have ea := balance h (best_middle _ _ W A ha)
  have eb := balance h (best_middle _ _ W B hb)
  have a := (mem_filter.mp ha).2
  have b := (mem_filter.mp hb).2
  by_cases x : (X A).card ≤ s
  · rw [ite_eq_left x] at a
    by_cases y : (X B).card ≤ s
    · rw [ite_eq_left y] at b
      exact ⟨meet_same hx a.1 b.1,meet_same hy a.2 b.2⟩
    · rw [ite_eq_right y] at b
      exact ⟨fun d => b.1 (Disjoint.mono_right a.1 d.symm),
        fun d => b.2 (Disjoint.mono_right a.2 d.symm)⟩
  · rw [ite_eq_right x] at a
    by_cases y : (X B).card ≤ s
    · rw [ite_eq_left y] at b
      exact ⟨fun d => a.1 (Disjoint.mono_right b.1 d),
        fun d => a.2 (Disjoint.mono_right b.2 d)⟩
    · exact ⟨majority (by rw [h.left]; omega),majority (by rw [h.right]; omega)⟩

theorem low_best (h : Frame α β s r) (W : Member α β)
    {i : ℕ} (hi : i ≤ min s r) :
    low (best s r W) (s-i) (r-i) = cone (X W) (s-i) ×ˢ cone (Y W) (r-i) := by
  ext p
  by_cases hp : p ∈ lev α (s-i) ×ˢ lev β (r-i)
  · obtain ⟨x,y⟩ := mem_product.mp hp
    replace x := mem_lev.mp x
    replace y := mem_lev.mp y
    have q : (X (pack p)).card ≤ s := by rw [X_pack,x]; omega
    simp only [low,best,mem_filter]
    rw [ite_eq_left q]
    simp only [mem_product,mem_cone,mem_lev,
      X_pack, Y_pack, pack_size h hi hp, x,y]
    simp
  · simp only [low,mem_filter,hp,false_and,false_iff]
    intro hh
    obtain ⟨a,b⟩ := mem_product.mp hh
    exact hp (mem_product.mpr ⟨(mem_filter.mp a).1,(mem_filter.mp b).1⟩)

omit [Fintype β] in
lemma compl_not_disjoint {u v : Finset α} : ¬Disjoint uᶜ v ↔ ¬ v ⊆ u := by
  constructor
  · exact fun nd hv => nd (disjoint_left.mpr fun _ hx h => mem_compl.mp hx (hv h))
  · intro hn d
    apply hn
    intro x hx
    by_contra he
    exact disjoint_left.mp d (mem_compl.mpr he) hx

theorem high_best (h : Frame α β s r) (W : Member α β)
    {i : ℕ} (hi : i ≤ min s r) :
    high (best s r W) (s-i) (r-i) =
       (lev α (s-i) \ cone (X W) (s-i)) ×ˢ (lev β (r-i) \ cone (Y W) (r-i)) := by
  ext p
  by_cases hp : p ∈ lev α (s-i) ×ˢ lev β (r-i)
  · obtain ⟨x,y⟩ := mem_product.mp hp
    replace x := mem_lev.mp x
    replace y := mem_lev.mp y
    have q : ¬(X (pack p)ᶜ).card ≤ s := by rw [X_compl,X_pack,card_compl,h.left,x]; omega
    simp only [high,best,mem_filter]
    rw [ite_eq_right q]
    simp only [mem_product,mem_sdiff,mem_cone,mem_lev,
      X_compl,Y_compl,X_pack,Y_pack,compl_not_disjoint,opposite h (pack_size h hi hp),x,y]
    simp
  · simp only [high,mem_filter,hp,false_and,false_iff]
    intro hh
    obtain ⟨a,b⟩ := mem_product.mp hh
    exact hp (mem_product.mpr ⟨(mem_sdiff.mp a).1,(mem_sdiff.mp b).1⟩)

theorem best_amount (h : Frame α β s r) (W : Member α β)
    {i : ℕ} (hi : i ≤ min s r) :
    amount (best s r W) (s-i) (r-i) = valueAt W (s-i) (r-i) := by
  unfold amount valueAt score
  rw [low_best h W hi, high_best h W hi,card_product,card_product,
    card_sdiff_of_subset (show cone (X W) (s-i) ⊆ lev α (s-i) from filter_subset _ _),
    card_sdiff_of_subset (show cone (Y W) (r-i) ⊆ lev β (r-i) from filter_subset _ _)]

#print axioms best_meets
#print axioms best_amount
end TwoTraces
