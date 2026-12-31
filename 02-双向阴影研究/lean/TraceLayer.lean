import TraceBounds

open Finset
open scoped Classical
noncomputable section
namespace TwoTraces
variable {α β : Type*} [Fintype α] [Fintype β]

abbrev Member (α β : Type*) := Finset (α ⊕ β)
abbrev Fam (α β : Type*) := Finset (Member α β)
abbrev Cell (α β : Type*) := Finset α × Finset β

def X (A : Member α β) := A.toLeft
def Y (A : Member α β) := A.toRightᶜ
def pack (p : Cell α β) : Member α β := p.1.disjSum p.2ᶜ

omit [Fintype α] in
@[simp] lemma X_pack (p : Cell α β) : X (pack p) = p.1 := by simp [X, pack]
omit [Fintype α] in
@[simp] lemma Y_pack (p : Cell α β) : Y (pack p) = p.2 := by simp [Y, pack]
omit [Fintype α] in
@[simp] lemma pack_XY (A : Member α β) : pack (X A, Y A) = A := by
  simp only [pack, X, Y, compl_compl, toLeft_disjSum_toRight]

@[simp] lemma X_compl (A : Member α β) : X Aᶜ = (X A)ᶜ := by ext; simp [X]
@[simp] lemma Y_compl (A : Member α β) : Y Aᶜ = (Y A)ᶜ := by ext; simp [Y]

omit [Fintype α] in
lemma pack_inj : Function.Injective (pack : Cell α β → Member α β) := by
  intro p q e
  exact Prod.ext (by simpa using congrArg X e) (by simpa using congrArg Y e)

/-- Members meet inside the left part. Their omissions meet inside the right part. -/
def Meets (F : Fam α β) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, ¬ Disjoint (X A) (X B) ∧ ¬ Disjoint (Y A) (Y B)

def L (F : Fam α β) (k : ℕ) :=
  (lev α k).filter fun V => ∃ A ∈ F, X A ⊆ V
def R (F : Fam α β) (l : ℕ) :=
  (lev β l).filter fun V => ∃ A ∈ F, Y A ⊆ V

def low (F : Fam α β) (k l : ℕ) :=
  (lev α k ×ˢ lev β l).filter fun p => pack p ∈ F
def high (F : Fam α β) (k l : ℕ) :=
  (lev α k ×ˢ lev β l).filter fun p => (pack p)ᶜ ∈ F

lemma low_sub (F : Fam α β) (k l : ℕ) :
    low F k l ⊆ (L F k ×ˢ R F l) := by
  intro p hp
  obtain ⟨h,e⟩ := mem_filter.mp hp
  obtain ⟨x,y⟩ := mem_product.mp h
  exact mem_product.mpr ⟨mem_filter.mpr ⟨x,pack p,e,by simp⟩,
    mem_filter.mpr ⟨y,pack p,e,by simp⟩⟩

lemma high_sub {F : Fam α β} (hF : Meets F) (k l : ℕ) :
    high F k l ⊆ ((lev α k \ L F k) ×ˢ (lev β l \ R F l)) := by
  intro p hp
  obtain ⟨h,e⟩ := mem_filter.mp hp
  obtain ⟨x,y⟩ := mem_product.mp h
  refine mem_product.mpr ⟨mem_sdiff.mpr ⟨x,?_⟩,mem_sdiff.mpr ⟨y,?_⟩⟩
  · intro hn
    obtain ⟨A,ha,hx⟩ := (mem_filter.mp hn).2
    apply (hF A ha _ e).1
    rw [X_compl,X_pack]
    exact disjoint_left.mpr fun _ h1 h2 => mem_compl.mp h2 (hx h1)
  · intro hn
    obtain ⟨A,ha,hy⟩ := (mem_filter.mp hn).2
    apply (hF A ha _ e).2
    rw [Y_compl,Y_pack]
    exact disjoint_left.mpr fun _ h1 h2 => mem_compl.mp h2 (hy h1)

lemma L_bounds {F : Fam α β} {A : Member α β} (hF : Meets F) (ha : A ∈ F)
    (hx : 2*(X A).card < Fintype.card α) {k : ℕ} (hk : 2*k < Fintype.card α) :
    cone (X A) k ⊆ L F k ∧ (L F k).card + (cone (X A) k).card < (lev α k).card := by
  have hp := not_disjoint_iff.mp (hF _ ha _ ha).1
  refine ⟨fun V hv => mem_filter.mpr ⟨(mem_filter.mp hv).1,A,ha,(mem_cone.mp hv).2⟩,
    projection_cap (card_pos.mpr ⟨hp.choose,hp.choose_spec.1⟩) hx hk ?_⟩
  intro V hv
  obtain ⟨hV,B,hb,h⟩ := mem_filter.mp hv
  exact ⟨mem_lev.mp hV, fun d => (hF B hb A ha).1 (Disjoint.mono_left h d)⟩

omit [Fintype α] in
lemma R_bounds {F : Fam α β} {A : Member α β} (hF : Meets F) (ha : A ∈ F)
    (hy : 2*(Y A).card < Fintype.card β) {l : ℕ} (hl : 2*l < Fintype.card β) :
    cone (Y A) l ⊆ R F l ∧ (R F l).card + (cone (Y A) l).card < (lev β l).card := by
  have hp := not_disjoint_iff.mp (hF _ ha _ ha).2
  refine ⟨fun V hv => mem_filter.mpr ⟨(mem_filter.mp hv).1,A,ha,(mem_cone.mp hv).2⟩,
    projection_cap (card_pos.mpr ⟨hp.choose,hp.choose_spec.1⟩) hy hl ?_⟩
  intro V hv
  obtain ⟨hV,B,hb,h⟩ := mem_filter.mp hv
  exact ⟨mem_lev.mp hV, fun d => (hF B hb A ha).2 (Disjoint.mono_left h d)⟩

def valueAt (W : Member α β) (k l : ℕ) :=
  score (lev α k).card (lev β l).card (cone (X W) k).card (cone (Y W) l).card

def amount (F : Fam α β) (k l : ℕ) :=
  (low F k l).card + (high F k l).card

theorem layer_opt {F : Fam α β} {W : Member α β} (hF : Meets F) (hw : W ∈ F)
    (hx : 2*(X W).card < Fintype.card α) (hy : 2*(Y W).card < Fintype.card β)
    {k l : ℕ} (hk : 2*k < Fintype.card α) (hl : 2*l < Fintype.card β) :
    amount F k l ≤ valueAt W k l ∧
    (amount F k l = valueAt W k l →
      low F k l = cone (X W) k ×ˢ cone (Y W) l ∧
      high F k l = (lev α k \ cone (X W) k) ×ˢ (lev β l \ cone (Y W) l)) := by
  obtain ⟨hL, eL⟩ := L_bounds hF hw hx hk
  obtain ⟨hR, eR⟩ := R_bounds hF hw hy hl
  have e := score_diff (card_le_card hL) (card_le_card hR) eL eR
  have a := card_le_card (low_sub F k l)
  have b := card_le_card (high_sub hF k l)
  have ce : ((L F k) ×ˢ (R F l)).card +
      ((lev α k \ L F k) ×ˢ (lev β l \ R F l)).card =
      score (lev α k).card (lev β l).card (L F k).card (R F l).card := by
    rw [card_product,card_product,
        card_sdiff_of_subset (show L F k ⊆ lev α k from filter_subset _ _),
        card_sdiff_of_subset (show R F l ⊆ lev β l from filter_subset _ _)]
    rfl
  unfold valueAt amount
  constructor
  · omega
  intro he
  have eqL : cone (X W) k = L F k := by
    apply eq_of_subset_of_card_le hL
    by_contra! c
    have z := Nat.mul_pos (Nat.sub_pos_of_lt c) (show
      0 < (lev β l).card - (R F l).card - (cone (Y W) l).card by omega)
    omega
  have eqR : cone (Y W) l = R F l := by
    apply eq_of_subset_of_card_le hR
    by_contra! c
    have z := Nat.mul_pos (Nat.sub_pos_of_lt c) (show
      0 < (lev α k).card - (L F k).card - (cone (X W) k).card by omega)
    omega
  rw [eqL,eqR]
  exact ⟨eq_of_subset_of_card_le (low_sub F k l) (by omega),
    eq_of_subset_of_card_le (high_sub hF k l) (by omega)⟩

#print axioms layer_opt
end TwoTraces
