import DeepShadows

/-!
Exact finite translations for mixed neighbourhoods.
Use labels 0,...,n-1. A positive sign at index i < m refers to time d+2*i+1.
The nontrivial range is n = d + 2*m + e, R = d + m, t = d + 1.
A sign family lifts to a shifted t-intersecting family with *equal* counts
at every pair of endpoints, including the pair (0,0).
-/

noncomputable section
open Finset Deep Deep.Translate
open scoped Classical
namespace Mixed

variable {n R d e m k l : ℕ} {A B : Block} {F : Fam} {f : Block → Prop}

/-- The mixed neighbourhood in the original two-parameter definition. -/
def gamma (n R k l : ℕ) (F : Fam) : Fam :=
  (layer n (R-k+l)).filter (fun B => ∃ A ∈ F, (A \ B).card ≤ k)

def meets (t : ℕ) (F : Fam) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, t ≤ (A ∩ B).card

def acceptsAt (n d : ℕ) (F : Fam) (P : Trace) : Prop :=
  ∃ A ∈ F, path n (-(d:ℤ)) A ≤ P

def obs (d m : ℕ) (P : Trace) : Block :=
  (range m).filter (fun i => 0 < P (d+2*i+1))

def obsSet (d m k : ℕ) (B : Block) : Block :=
  (range m).filter (fun i => d+i+1 ≤ pref B (d+2*i+1)+k)

def liftFamily (n d m : ℕ) (f : Block → Prop) : Fam :=
  (layer n (d+m)).filter (fun A => f (obsSet d m 0 A))

def signCount (n d m e k l : ℕ) (f : Block → Prop) : ℕ :=
  ((paths n (2*(k:ℤ)-d) (2*(l:ℤ)-e)).filter (fun P => f (obs d m P))).card

lemma obs_eq (hn : n = d + 2*m + e) (k : ℕ) (B : Block) :
    obs d m (path n (2*(k:ℤ)-d) B) = obsSet d m k B := by
  ext i
  by_cases hi : i < m
  · have h : d+2*i+1 ≤ n := by omega
    simp only [obs, obsSet, mem_filter, mem_range, hi, true_and]
    rw [path, ite_eq_left h]
    omega
  simp [obs, obsSet, hi]

lemma pref_near (h : (A \ B).card ≤ k) (s : ℕ) :
    pref A s ≤ pref B s + k := by
  have h1 := pref_gap (show A ∩ B ⊆ A from inter_subset_left) s
  have h2 : pref (A ∩ B) s ≤ pref B s := by
    apply card_le_card
    intro x hx
    exact mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hx).1).2, (mem_inter.mp hx).2⟩
  have h3 := card_sdiff_add_card_inter A B
  omega

/-- Add the first k missing labels to B, then keep the smallest R labels. -/
lemma capped (hk : k ≤ R) (hl : R + l ≤ n) (hb : B ∈ layer n (R-k+l)) :
    ∃ A ∈ layer n R, (A \ B).card ≤ k ∧
      ∀ s ≤ n, pref A s = min (min s (pref B s+k)) R := by
  obtain ⟨hB,hsize⟩ := mem_layer.mp hb
  obtain ⟨U,hu,hBU,hp⟩ :=
    complete (R := R+l) (k := k) hB (by omega) (by omega) hl
  obtain ⟨hU,hcard⟩ := mem_layer.mp hu
  obtain ⟨A,hAU,ha,hq⟩ := initial (k := R) hU (by omega)
  refine ⟨A, mem_layer.mpr ⟨Subset.trans hAU hU,ha⟩, ?_, ?_⟩
  · have h : A \ B ⊆ U \ B := by
      intro x hx
      exact mem_sdiff.mpr ⟨hAU (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩
    have hc := card_le_card h
    rw [card_sdiff_of_subset hBU] at hc
    omega
  intro s hs
  rw [hq,hp s hs]

lemma path_le_iff (n d k : ℕ) (A B : Block) :
    path n (-(d:ℤ)) A ≤ path n (2*(k:ℤ)-d) B ↔
      ∀ s ≤ n, pref A s ≤ pref B s + k := by
  constructor
  · intro h i hi
    have hh := h i
    simp only [path,ite_eq_left hi] at hh
    omega
  intro h i
  by_cases hi : i ≤ n
  · have hh := h i hi
    simp only [path,ite_eq_left hi]
    omega
  simp [path,hi]

theorem gamma_iff (d : ℕ) (hk : k ≤ R) (hl : R+l ≤ n)
    (hF : F ⊆ layer n R) (hs : Shifted n R F) (hb : B ∈ layer n (R-k+l)) :
    B ∈ gamma n R k l F ↔ acceptsAt n d F (path n (2*(k:ℤ)-d) B) := by
  constructor
  · intro h
    obtain ⟨A,ha,hnear⟩ := (mem_filter.mp h).2
    exact ⟨A,ha,(path_le_iff ..).mpr (fun s _ => pref_near hnear s)⟩
  rintro ⟨A,ha,hpath⟩
  obtain ⟨U,hu,hnear,hp⟩ := capped hk hl hb
  refine mem_filter.mpr ⟨hb,U,hs A ha U hu ?_,hnear⟩
  intro s hsn
  rw [hp s hsn]
  have hc := (mem_layer.mp (hF ha)).2
  have h1 := (path_le_iff ..).mp hpath s hsn
  have h2 := pref_size A s
  have h3 := pref_time A s
  omega

theorem count_paths (hn : n = d + 2*m + e) (hk : k ≤ d+m)
    (g : Trace → Prop) (hF : F ⊆ layer n (d+m-k+l))
    (hg : ∀ B ∈ layer n (d+m-k+l), B ∈ F ↔ g (path n (2*(k:ℤ)-d) B)) :
    F.card = ((paths n (2*(k:ℤ)-d) (2*(l:ℤ)-e)).filter g).card := by
  apply card_bij (fun A _ => path n (2*(k:ℤ)-d) A)
  · intro A hA
    have hl := hF hA
    obtain ⟨ha,he⟩ := mem_layer.mp hl
    refine mem_filter.mpr ⟨mem_paths.mpr ?_,(hg A hl).mp hA⟩
    have hw := path_walk n (2*(k:ℤ)-d) A
    have hend : path n (2*(k:ℤ)-d) A n = 2*(l:ℤ)-e := by
      rw [path_end _ ha]
      omega
    rwa [hend] at hw
  · intro A hA B hB h
    exact path_inj (mem_layer.mp (hF hA)).1 (mem_layer.mp (hF hB)).1 h
  intro P hp
  obtain ⟨hw,hgP⟩ := mem_filter.mp hp
  have hw' := mem_paths.mp hw
  obtain ⟨B,hB,e'⟩ := hw'.repr
  have hcard : B.card = d+m-k+l := by
    have he := path_end (2*(k:ℤ)-d) hB
    rw [e',hw'.2.1] at he
    omega
  refine ⟨B,(hg B (mem_layer.mpr ⟨hB,hcard⟩)).mpr ?_,e'⟩
  rwa [e']

theorem gamma_paths (hn : n = d + 2*m + e) (hk : k ≤ d+m) (hl : l ≤ m+e)
    (hF : F ⊆ layer n (d+m)) (hs : Shifted n (d+m) F) :
    (gamma n (d+m) k l F).card =
      ((paths n (2*(k:ℤ)-d) (2*(l:ℤ)-e)).filter (acceptsAt n d F)).card := by
  apply count_paths hn hk _ (filter_subset _ _)
  intro B hb
  exact gamma_iff d hk (by omega) hF hs hb

lemma obsSet_sub (d m k : ℕ) (A : Block) : obsSet d m k A ⊆ range m :=
  filter_subset _ _

lemma lift_sub (n d m : ℕ) (f : Block → Prop) :
    liftFamily n d m f ⊆ layer n (d+m) := filter_subset _ _

lemma obsSet_mono (hn : n = d + 2*m + e) (h : ∀ s ≤ n, pref A s ≤ pref B s + k) :
    obsSet d m 0 A ⊆ obsSet d m k B := by
  intro i hi
  obtain ⟨hi,hp⟩ := mem_filter.mp hi
  have him := mem_range.mp hi
  have h' := h (d+2*i+1) (by omega)
  exact mem_filter.mpr ⟨hi,by omega⟩

theorem lift_shifted (hn : n = d + 2*m + e) (hf : MonInt m f) :
    Shifted n (d+m) (liftFamily n d m f) := by
  intro A ha B hb h
  refine mem_filter.mpr ⟨hb, hf.1 _ _ ?_ (obsSet_sub ..) (mem_filter.mp ha).2⟩
  apply obsSet_mono hn
  simpa using h

lemma inter_bound (A B : Block) (s : ℕ) :
    pref A s + pref B s ≤ s + (A ∩ B).card := by
  have h1 : ((A ∩ range s) ∪ (B ∩ range s)) ⊆ range s :=
    union_subset inter_subset_right inter_subset_right
  have h2 : ((A ∩ range s) ∩ (B ∩ range s)) ⊆ A ∩ B := by
    intro i hi
    obtain ⟨hA,hB⟩ := mem_inter.mp hi
    exact mem_inter.mpr ⟨(mem_inter.mp hA).1,(mem_inter.mp hB).1⟩
  have hu := card_le_card h1
  rw [card_range] at hu
  unfold pref
  rw [← card_union_add_card_inter]
  exact add_le_add hu (card_le_card h2)

theorem lift_meets (n d : ℕ) (hf : MonInt m f) :
    meets (d+1) (liftFamily n d m f) := by
  intro A ha B hb
  have h : ¬Disjoint (obsSet d m 0 A) (obsSet d m 0 B) := by
    intro hd
    exact hf.2 _ _ (obsSet_sub ..) (obsSet_sub ..) hd
      (mem_filter.mp ha).2 (mem_filter.mp hb).2
  obtain ⟨i,hi,hj⟩ := not_disjoint_iff.mp h
  have h1 := (mem_filter.mp hi).2
  have h2 := (mem_filter.mp hj).2
  have h3 := inter_bound A B (d+2*i+1)
  omega

lemma capped_signs (hn : n = d + 2*m + e)
    (h : ∀ s ≤ n, pref A s = min (min s (pref B s+k)) (d+m)) :
    obsSet d m 0 A = obsSet d m k B := by
  ext i
  by_cases hi : i < m
  · have h' := h (d+2*i+1) (by omega)
    simp only [obsSet, mem_filter, mem_range, hi, true_and]
    omega
  simp [obsSet,hi]

/-- All endpoint pairs use the very same lift. -/
theorem gamma_lift_iff (hn : n = d + 2*m + e) (hk : k ≤ d+m) (hl : l ≤ m+e)
    (hf : MonInt m f) (hb : B ∈ layer n (d+m-k+l)) :
    B ∈ gamma n (d+m) k l (liftFamily n d m f) ↔ f (obsSet d m k B) := by
  constructor
  · intro h
    obtain ⟨A,ha,hnear⟩ := (mem_filter.mp h).2
    exact hf.1 _ _ (obsSet_mono hn (fun s _ => pref_near hnear s))
      (obsSet_sub ..) (mem_filter.mp ha).2
  intro h
  obtain ⟨A,ha,hnear,hcap⟩ := capped hk (by omega) hb
  refine mem_filter.mpr ⟨hb,A,mem_filter.mpr ⟨ha,?_⟩,hnear⟩
  rwa [capped_signs hn hcap]

theorem gamma_lift_count (hn : n = d + 2*m + e) (hk : k ≤ d+m) (hl : l ≤ m+e)
    (hf : MonInt m f) :
    (gamma n (d+m) k l (liftFamily n d m f)).card = signCount n d m e k l f := by
  unfold signCount
  apply count_paths hn hk _ (filter_subset _ _)
  intro B hb
  rw [obs_eq hn]
  exact gamma_lift_iff hn hk hl hf hb

theorem lift_count (hn : n = d + 2*m + e) (f : Block → Prop) :
    (liftFamily n d m f).card = signCount n d m e 0 0 f := by
  unfold signCount
  apply count_paths hn (Nat.zero_le _) _ (lift_sub n d m f)
  intro B hb
  rw [obs_eq hn]
  exact ⟨fun ha => (mem_filter.mp ha).2, fun h => mem_filter.mpr ⟨hb,h⟩⟩

theorem realized (hn : n = d + 2*m + e) (hf : MonInt m f) :
    ∃ F ⊆ layer n (d+m), Shifted n (d+m) F ∧ meets (d+1) F ∧
      F.card = signCount n d m e 0 0 f ∧
      ∀ k ≤ d+m, ∀ l ≤ m+e, (gamma n (d+m) k l F).card = signCount n d m e k l f :=
  ⟨liftFamily n d m f, lift_sub .., lift_shifted hn hf, lift_meets n d hf,
    lift_count hn f, fun _ hk _ hl => gamma_lift_count hn hk hl hf⟩

/-- Two accepted low paths cannot be bounded above by one another's reflection. -/
theorem no_reflected_pair (hn : n = d + 2*m + e)
    (hF : F ⊆ layer n (d+m)) (hs : Shifted n (d+m) F) (ht : meets (d+1) F)
    (ha : A ∈ F) (hb : B ∈ F) :
    ¬ path n (-(d:ℤ)) A ≤ -path n (-(d:ℤ)) B := by
  intro h
  obtain ⟨hB,hcardB⟩ := mem_layer.mp (hF hb)
  obtain ⟨Y,hY,hy,hyp⟩ := initial (k := d) hB (by omega)
  have hd : Disjoint (range n \ B) Y :=
    disjoint_left.mpr (fun _ hx hxy => (mem_sdiff.mp hx).2 (hY hxy))
  have hsub : (range n \ B) ∪ Y ⊆ range n :=
    union_subset sdiff_subset (Subset.trans hY hB)
  have hsize : d+m ≤ ((range n \ B) ∪ Y).card := by
    rw [card_union_of_disjoint hd,card_sdiff_of_subset hB,card_range]
    omega
  obtain ⟨C,hC,hc,hcp⟩ := initial hsub hsize
  have hdom : ∀ s ≤ n, pref A s ≤ pref C s := by
    intro s hsn
    rw [hcp, pref_union hd, hyp]
    have h1 := h s
    simp only [Pi.neg_apply, path, ite_eq_left hsn] at h1
    have h2 := pref_complement B hsn
    have h3 := pref_time A s
    have h4 := pref_size A s
    have h5 := (mem_layer.mp (hF ha)).2
    omega
  have hcF := hs A ha C (mem_layer.mpr ⟨Subset.trans hC hsub,hc⟩) hdom
  have hI : C ∩ B ⊆ Y := by
    intro x hx
    obtain ⟨hc',hb'⟩ := mem_inter.mp hx
    rcases mem_union.mp (hC hc') with hdiff|hy'
    · exact False.elim ((mem_sdiff.mp hdiff).2 hb')
    exact hy'
  have h6 := card_le_card hI
  have h7 := ht C hcF B hb
  omega

/-- Deterministic part of the low-path coupling. -/
theorem sampled_monInt (hn : n = d + 2*m + e)
    (hF : F ⊆ layer n (d+m)) (hs : Shifted n (d+m) F) (ht : meets (d+1) F)
    (P : Block → Trace)
    (hmono : ∀ S U : Block, S ⊆ U → U ⊆ range m → P S ≤ P U)
    (hneg : ∀ S ⊆ range m, P S ≤ -P (range m \ S)) :
    MonInt m (fun S => acceptsAt n d F (P S)) := by
  constructor
  · rintro S U hsu hu ⟨A,ha,h⟩
    exact ⟨A,ha,le_trans h (hmono S U hsu hu)⟩
  rintro S U hs' hu hd ⟨A,ha,hA⟩ ⟨B,hb,hB⟩
  have hus : U ⊆ range m \ S := by
    intro i hi
    exact mem_sdiff.mpr ⟨hu hi, disjoint_left.mp hd.symm hi⟩
  have hm := hmono U (range m \ S) hus sdiff_subset
  exact no_reflected_pair hn hF hs ht ha hb
    (le_trans hA (le_trans (hneg S hs') (fun i => neg_le_neg (le_trans (hB i) (hm i)))))

/-- j follows the paper: 0 is the empty template and 1,...,m are coordinates. -/
def coord (j : ℕ) (S : Block) : Prop := j ≠ 0 ∧ j-1 ∈ S

def template (n d m j : ℕ) : Fam :=
  if j = 0 then ∅ else
    (layer n (d+m)).filter (fun A => d+j ≤ pref A (d+2*j-1))

lemma coord_monInt (m j : ℕ) : MonInt m (coord j) := by
  constructor
  · rintro S U hsu _ ⟨hj,h⟩
    exact ⟨hj,hsu h⟩
  rintro S U _ _ hd ⟨_,h⟩ ⟨_,h'⟩
  exact disjoint_left.mp hd h h'

lemma template_eq_lift (n d : ℕ) {j : ℕ} (hj : j ≤ m) :
    template n d m j = liftFamily n d m (coord j) := by
  by_cases hj0 : j = 0
  · simp [hj0,template,liftFamily,coord]
  ext A
  have hlt : j-1 < m := by omega
  have he : d+2*(j-1)+1 = d+2*j-1 := by omega
  simp [template, hj0, liftFamily, coord, obsSet, hlt, he]
  omega

theorem template_count (hn : n = d + 2*m + e) {j : ℕ} (hj : j ≤ m) :
    (template n d m j).card = signCount n d m e 0 0 (coord j) := by
  rw [template_eq_lift n d hj, lift_count hn]

theorem template_gamma_count (hn : n = d + 2*m + e) {j : ℕ} (hj : j ≤ m)
    (hk : k ≤ d+m) (hl : l ≤ m+e) :
    (gamma n (d+m) k l (template n d m j)).card = signCount n d m e k l (coord j) := by
  rw [template_eq_lift n d hj, gamma_lift_count hn hk hl (coord_monInt m j)]

/-- Probability weights on 0,...,m. -/
def law (m : ℕ) (w : ℕ → ℝ) : Prop :=
  (∀ j ≤ m, 0 ≤ w j) ∧ (∑ j ∈ range (m+1), w j) = 1

/-- A *single prescribed* law works for every mixed neighbourhood of F. -/
def familyBound (n d m e : ℕ) (F : Fam) (w : ℕ → ℝ) : Prop :=
  law m w ∧
  (F.card : ℝ) = ∑ j ∈ range (m+1), w j * (template n d m j).card ∧
  ∀ k ≤ d+m, ∀ l ≤ m+e,
    (∑ j ∈ range (m+1), w j * (gamma n (d+m) k l (template n d m j)).card) ≤
      ((gamma n (d+m) k l F).card : ℝ)

/-- The corresponding constraint in terms of the signs of paths. -/
def signBound (n d m e : ℕ) (f : Block → Prop) (w : ℕ → ℝ) : Prop :=
  law m w ∧
  (signCount n d m e 0 0 f : ℝ) =
    ∑ j ∈ range (m+1), w j * signCount n d m e 0 0 (coord j) ∧
  ∀ k ≤ d+m, ∀ l ≤ m+e,
    (∑ j ∈ range (m+1), w j * signCount n d m e k l (coord j)) ≤
      (signCount n d m e k l f : ℝ)

/-- No probability weights are lost or added by the lift. -/
theorem bound_iff (hn : n = d + 2*m + e) (hf : MonInt m f) (w : ℕ → ℝ) :
    familyBound n d m e (liftFamily n d m f) w ↔ signBound n d m e f w := by
  have hlows :
      (∑ j ∈ range (m+1), w j * (template n d m j).card) =
      ∑ j ∈ range (m+1), w j * signCount n d m e 0 0 (coord j) := by
    apply sum_congr rfl
    intro j hj
    have h := mem_range.mp hj
    rw [template_count hn (show j ≤ m by omega)]
  unfold familyBound signBound
  rw [lift_count hn, hlows]
  refine and_congr_right' (and_congr_right' ?_)
  refine forall_congr' (fun k => forall_congr' (fun hk =>
    forall_congr' (fun l => forall_congr' (fun hl => ?_))))
  have hhigh :
      (∑ j ∈ range (m+1), w j * (gamma n (d+m) k l (template n d m j)).card) =
      ∑ j ∈ range (m+1), w j * signCount n d m e k l (coord j) := by
    apply sum_congr rfl
    intro j hj
    have h := mem_range.mp hj
    rw [template_gamma_count hn (show j ≤ m by omega) hk hl]
  rw [gamma_lift_count hn hk hl hf, hhigh]

/-- A counterexample on signs produces a shifted family counterexample. -/
theorem counterexample_transfer (hn : n = d + 2*m + e) (hf : MonInt m f)
    (h : ¬ ∃ w, signBound n d m e f w) :
    ∃ F ⊆ layer n (d+m), Shifted n (d+m) F ∧ meets (d+1) F ∧
      ¬ ∃ w, familyBound n d m e F w := by
  refine ⟨liftFamily n d m f, lift_sub .., lift_shifted hn hf, lift_meets n d hf, ?_⟩
  rintro ⟨w,hw⟩
  exact h ⟨w,(bound_iff hn hf w).mp hw⟩

/-- Universal family domination forces universal sign domination. -/
theorem necessary (hn : n = d + 2*m + e)
    (hall : ∀ F ⊆ layer n (d+m), Shifted n (d+m) F → meets (d+1) F →
      ∃ w, familyBound n d m e F w) :
    ∀ f, MonInt m f → ∃ w, signBound n d m e f w := by
  intro f hf
  obtain ⟨w,hw⟩ := hall _ (lift_sub ..) (lift_shifted hn hf) (lift_meets n d hf)
  exact ⟨w,(bound_iff hn hf w).mp hw⟩

/-- The mixed neighbourhood of a nonempty template is another prefix threshold. -/
theorem gamma_template (hn : n = d + 2*m + e) {j : ℕ} (hj0 : 1 ≤ j)
    (hj : j ≤ m) (hk : k ≤ d+m) (hl : l ≤ m+e) :
    gamma n (d+m) k l (template n d m j) =
      (layer n (d+m-k+l)).filter (fun B => d+j ≤ pref B (d+2*j-1)+k) := by
  rw [template_eq_lift n d hj]
  ext B
  by_cases hb : B ∈ layer n (d+m-k+l)
  · rw [gamma_lift_iff hn hk hl (coord_monInt m j) hb, mem_filter]
    have hlt : j-1 < m := by omega
    have he : d+2*(j-1)+1 = d+2*j-1 := by omega
    have hj' : j ≠ 0 := by omega
    simp only [coord, hj', ne_eq, not_false_eq_true, true_and,
      obsSet, mem_filter, mem_range, hlt, hb, he]
    omega
  simp [gamma,hb]

/-- An explicit integer table for checking the block columns of a linear program. -/
theorem mixed_binomial (hn : n = d + 2*m + e) {j : ℕ} (hj0 : 1 ≤ j)
    (hj : j ≤ m) (hk : k ≤ d+m) (hl : l ≤ m+e) :
    (gamma n (d+m) k l (template n d m j)).card =
      ∑ q ∈ Icc (d+j-k) (d+m-k+l),
        (d+2*j-1).choose q * (n-(d+2*j-1)).choose (d+m-k+l-q) := by
  let s := layer n (d+m-k+l)
  let t := Icc (d+j-k) (d+m-k+l)
  let g : Block → ℕ := fun B => pref B (d+2*j-1)
  have he : gamma n (d+m) k l (template n d m j) = s.filter (fun B => g B ∈ t) := by
    rw [gamma_template hn hj0 hj hk hl]
    ext B
    simp only [s,g,t,mem_filter,mem_Icc]
    apply and_congr_right
    intro hb
    have hsize := (mem_layer.mp hb).2
    have hbound := pref_size B (d+2*j-1)
    omega
  rw [he,← sum_card_fiberwise_eq_card_filter]
  refine sum_congr rfl ?_
  intro q hq
  exact Maj.pref_card (by omega) (mem_Icc.mp hq).2

#print axioms gamma_iff
#print axioms gamma_paths
#print axioms no_reflected_pair
#print axioms sampled_monInt
#print axioms gamma_lift_iff
#print axioms realized
#print axioms template_count
#print axioms template_gamma_count
#print axioms bound_iff
#print axioms counterexample_transfer
#print axioms necessary

#print axioms gamma_template
#print axioms mixed_binomial

end Mixed
