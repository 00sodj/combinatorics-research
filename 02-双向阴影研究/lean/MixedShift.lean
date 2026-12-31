import MixedLift

/-! Ordinary left shifts preserve t-intersection and reduce every mixed
neighbourhood. This proof compares intersection sizes directly. -/

noncomputable section
open Finset Deep Deep.Shift
open scoped Classical
namespace Mixed.Compression

variable {n R t k l a b : ℕ} {F : Fam} {X Y : Block}

/-- Two sets both moving to the left keep the same intersection size. -/
lemma both (ax : a ∉ X) (bx : b ∈ X) (by' : b ∈ Y) :
    (replacePt a b X ∩ replacePt a b Y).card = (X ∩ Y).card := by
  have he : replacePt a b X ∩ replacePt a b Y = replacePt a b (X ∩ Y) := by
    ext i
    simp only [mem_inter, mem_replace]
    tauto
  rw [he]
  exact replace_card (fun h => ax (mem_inter.mp h).1) (mem_inter.mpr ⟨bx,by'⟩)

/-- For two right-side sets, moving just one produces the same intersection
whichever of them is moved. -/
lemma cross (b : ℕ) (ax : a ∉ X) (ay : a ∉ Y) :
    replacePt a b X ∩ Y = X ∩ replacePt a b Y := by
  ext i
  by_cases h : i = a
  · subst i
    simp [ax,ay]
  simp only [mem_inter,mem_replace,h,false_or]
  tauto

/-- An intersection can decrease only against a right-side set. -/
lemma gain (ax : a ∉ X) (hy : ¬(b ∈ Y ∧ a ∉ Y)) :
    (X ∩ Y).card ≤ (replacePt a b X ∩ Y).card := by
  by_cases hby : b ∈ Y
  · have hay : a ∈ Y := by
      by_contra h
      exact hy ⟨hby,h⟩
    by_cases bx : b ∈ X
    · rw [← both ax bx hby]
      apply card_le_card
      intro i hi
      obtain ⟨hx,hy'⟩ := mem_inter.mp hi
      refine mem_inter.mpr ⟨hx,?_⟩
      rcases mem_replace.mp hy' with rfl | ⟨_,h⟩
      · exact hay
      exact h
    apply card_le_card
    intro i hi
    obtain ⟨hx,hy'⟩ := mem_inter.mp hi
    exact mem_inter.mpr ⟨mem_replace.mpr (.inr ⟨fun he => bx (he ▸ hx),hx⟩),hy'⟩
  apply card_le_card
  intro i hi
  obtain ⟨hx,hy'⟩ := mem_inter.mp hi
  exact mem_inter.mpr ⟨mem_replace.mpr (.inr ⟨fun he => hby (he ▸ hy'),hx⟩),hy'⟩

lemma one_moving (hI : meets t F) (hx : X ∈ F) (hy : Y ∈ F)
    (mx : Moves a b F X) (my : ¬ Moves a b F Y) :
    t ≤ (replacePt a b X ∩ Y).card := by
  by_cases h : b ∈ Y ∧ a ∉ Y
  · have h' : replacePt a b Y ∈ F := by
      by_contra he
      exact my ⟨h.1,h.2,he⟩
    rw [cross b mx.2.1 h.2]
    exact hI X hx _ h'
  exact le_trans (hI X hx Y hy) (gain mx.2.1 h)

theorem meets_shift (a b : ℕ) (hI : meets t F) : meets t (shift a b F) := by
  intro A ha B hb
  obtain ⟨X,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨Y,hy,rfl⟩ := mem_image.mp hb
  by_cases mx : Moves a b F X
  · rw [moving mx]
    by_cases my : Moves a b F Y
    · rw [moving my,both mx.2.1 mx.1 my.1]
      exact hI X hx Y hy
    rw [fixed my]
    exact one_moving hI hx hy mx my
  rw [fixed mx]
  by_cases my : Moves a b F Y
  · rw [moving my,inter_comm]
    exact one_moving hI hy hx my mx
  rw [fixed my]
  exact hI X hx Y hy

lemma gamma_inter (hF : F ⊆ layer n R) :
    Y ∈ gamma n R k l F ↔ Y ∈ layer n (R-k+l) ∧
      ∃ X ∈ F, R-k ≤ (X ∩ Y).card := by
  rw [gamma,mem_filter]
  apply and_congr_right'
  refine exists_congr (fun X => and_congr_right ?_)
  intro hx
  have h1 := (mem_layer.mp (hF hx)).2
  have h2 := card_sdiff_add_card_inter X Y
  omega

lemma fixed_member (hF : F ⊆ layer n R) (hab : a < b) (hbn : b < n)
    (hx : X ∈ F) (mx : ¬ Moves a b F X)
    (hy : Y ∈ layer n (R-k+l)) (h : R-k ≤ (X ∩ Y).card) :
    Y ∈ shift a b (gamma n R k l F) := by
  apply stays ((gamma_inter hF).mpr ⟨hy,X,hx,h⟩)
  rintro ⟨by',ay,hbad⟩
  apply hbad
  refine (gamma_inter hF).mpr ⟨replace_layer hy ay by' (hab.trans hbn),?_⟩
  by_cases hX : b ∈ X ∧ a ∉ X
  · have hr : replacePt a b X ∈ F := by
      by_contra he
      exact mx ⟨hX.1,hX.2,he⟩
    exact ⟨_,hr,by rwa [both hX.2 hX.1 by']⟩
  refine ⟨X,hx,le_trans h ?_⟩
  rw [inter_comm X Y,inter_comm X (replacePt a b Y)]
  exact gain ay hX

lemma moving_member (hF : F ⊆ layer n R) (hab : a < b) (hbn : b < n)
    (hx : X ∈ F) (mx : Moves a b F X)
    (hy : Y ∈ layer n (R-k+l)) (h : R-k ≤ (replacePt a b X ∩ Y).card) :
    Y ∈ shift a b (gamma n R k l F) := by
  by_cases hY : a ∈ Y ∧ b ∉ Y
  · have hy' := replace_layer hy hY.2 hY.1 hbn
    have hr : replacePt b a Y ∈ gamma n R k l F := by
      refine (gamma_inter hF).mpr ⟨hy',X,hx,?_⟩
      rw [← both mx.2.1 mx.1 (mem_new b a Y),replace_back hY.2 hY.1]
      exact h
    have he := enters hr (removed hab.ne' Y) (mem_new b a Y)
    rwa [replace_back hY.2 hY.1] at he
  have h' := gain (removed hab.ne X) hY
  rw [replace_back mx.2.1 mx.1] at h'
  apply stays ((gamma_inter hF).mpr ⟨hy,X,hx,le_trans h h'⟩)
  rintro ⟨by',ay,hbad⟩
  apply hbad
  refine (gamma_inter hF).mpr ⟨replace_layer hy ay by' (hab.trans hbn),X,hx,?_⟩
  rwa [← cross b mx.2.1 ay]

theorem gamma_shift (hF : F ⊆ layer n R) (hab : a < b) (hbn : b < n) (k l : ℕ) :
    (gamma n R k l (shift a b F)).card ≤ (gamma n R k l F).card := by
  rw [← size_shift a b (gamma n R k l F)]
  apply card_le_card
  intro Y hy
  obtain ⟨hY,U,hu,h⟩ := (gamma_inter (layer_shift hF hab)).mp hy
  obtain ⟨X,hx,rfl⟩ := mem_image.mp hu
  by_cases hm : Moves a b F X
  · rw [moving hm] at h
    exact moving_member hF hab hbn hx hm hY h
  rw [fixed hm] at h
  exact fixed_member hF hab hbn hx hm hY h

/-- One shifted representative reduces all mixed neighbourhoods at once. -/
theorem shift_all (hF : F ⊆ layer n R) (hi : meets t F) :
    ∃ G : Fam, G ⊆ layer n R ∧ G.card = F.card ∧ meets t G ∧ Shifted n R G ∧
      ∀ k l, (gamma n R k l G).card ≤ (gamma n R k l F).card := by
  let T := (layer n R).powerset.filter (fun G =>
    G.card = F.card ∧ meets t G ∧ ∀ k l, (gamma n R k l G).card ≤ (gamma n R k l F).card)
  have hT : T.Nonempty :=
    ⟨F, mem_filter.mpr ⟨mem_powerset.mpr hF, rfl, hi, fun _ _ => le_rfl⟩⟩
  obtain ⟨G, hG, hm⟩ := exists_min_image T totalWeight hT
  obtain ⟨hsub, hcard, hinter, hshadow⟩ := mem_filter.mp hG
  have hGL : G ⊆ layer n R := mem_powerset.mp hsub
  refine ⟨G, hGL, hcard, hinter, prefix_closed hGL ?_, hshadow⟩
  intro X hX a c hac hc ha
  by_contra hbad
  have hcn : c < n := mem_range.mp ((mem_layer.mp (hGL hX)).1 hc)
  have hnew : shift a c G ∈ T := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (layer_shift hGL hac),
      (size_shift a c G).trans hcard, meets_shift a c hinter, ?_⟩
    exact fun k l => (gamma_shift hGL hac hcn k l).trans (hshadow k l)
  exact (less_weight hac hX ⟨hc, ha, hbad⟩).not_ge (hm _ hnew)

#print axioms meets_shift
#print axioms gamma_shift
#print axioms shift_all
end Mixed.Compression
