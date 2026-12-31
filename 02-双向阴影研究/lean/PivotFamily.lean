import PivotCenter

/-! Passage from signs to arbitrary t-intersecting families containing the
union of the two intersections of templates on either side of the pivot. -/

noncomputable section
open Finset Deep Deep.Shift
open scoped Classical
namespace Mixed.Pivot

variable {n d m e k l j : ℕ} {P : Trace} {f : Block → Prop} {F : Fam}

lemma mem_lift {A : Block} :
    A ∈ liftFamily n d m f ↔ A ∈ layer n (d+m) ∧ f (obsSet d m 0 A) := mem_filter

/-- Internal zero-based version of the required subfamily. -/
def core (n d m j : ℕ) :=
  liftFamily n d m (fun S => range (j+1) ⊆ S ∨ Ico j m ⊆ S)

lemma core_shifted (hn : n = d + 2*m + e) (j : ℕ) :
    Shifted n (d+m) (core n d m j) := by
  intro A ha B hb h
  have he : obsSet d m 0 A ⊆ obsSet d m 0 B := obsSet_mono hn (by simpa using h)
  refine mem_lift.mpr ⟨hb,?_⟩
  rcases (mem_lift.mp ha).2 with h'|h'
  · exact .inl (h'.trans he)
  exact .inr (h'.trans he)

lemma keep {R a b : ℕ} {G : Fam}
    (hF : F ⊆ layer n R) (hG : G ⊆ F) (hs : Shifted n R G) (hab : a < b) :
    G ⊆ shift a b F := by
  intro X hx
  apply stays (hG hx)
  rintro ⟨hb,ha,hbad⟩
  have hbn : b < n := mem_range.mp ((mem_layer.mp (hF (hG hx))).1 hb)
  refine hbad (hG (hs X hx _ (replace_layer (hF (hG hx)) ha hb (hab.trans hbn)) ?_))
  intro t _
  exact Compression.gain ha (fun h => h.2 (mem_range.mpr (hab.trans (mem_range.mp h.1))))

theorem shift_keep {R t : ℕ} {H : Fam}
    (hF : F ⊆ layer n R) (hi : meets t F) (hH : H ⊆ F) (hs : Shifted n R H) :
    ∃ G : Fam, G ⊆ layer n R ∧ G.card = F.card ∧ meets t G ∧ Shifted n R G ∧
      H ⊆ G ∧ ∀ k l, (gamma n R k l G).card ≤ (gamma n R k l F).card := by
  let T := (layer n R).powerset.filter (fun G =>
    G.card = F.card ∧ meets t G ∧ H ⊆ G ∧
    ∀ k l, (gamma n R k l G).card ≤ (gamma n R k l F).card)
  have hT : T.Nonempty :=
    ⟨F, mem_filter.mpr ⟨mem_powerset.mpr hF,rfl,hi,hH,fun _ _ => le_rfl⟩⟩
  obtain ⟨G,hG,hm⟩ := exists_min_image T totalWeight hT
  obtain ⟨hsub,hcard,hinter,hkeep,hshadow⟩ := mem_filter.mp hG
  have hGL : G ⊆ layer n R := mem_powerset.mp hsub
  refine ⟨G,hGL,hcard,hinter,prefix_closed hGL ?_,hkeep,hshadow⟩
  intro X hX a c hac hc ha
  by_contra hbad
  have hcn : c < n := mem_range.mp ((mem_layer.mp (hGL hX)).1 hc)
  have hnew : shift a c G ∈ T := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (layer_shift hGL hac),
      (size_shift a c G).trans hcard,Compression.meets_shift a c hinter,
      keep hGL hkeep hs hac,?_⟩
    exact fun k l => (Compression.gamma_shift hGL hac hcn k l).trans (hshadow k l)
  exact (less_weight hac hX ⟨hc,ha,hbad⟩).not_ge (hm _ hnew)

lemma accepted_core (hn : n = d + 2*m + e) (hF : core n d m j ⊆ F)
    (hp : Walk n (-(d:ℤ)) (-(e:ℤ)) P)
    (h : range (j+1) ⊆ obs d m P ∨ Ico j m ⊆ obs d m P) :
    acceptsAt n d F P := by
  obtain ⟨A,hA,rfl⟩ := hp.repr
  have hc := hp.2.1
  rw [path_end _ hA] at hc
  have he : obs d m (path n (-(d:ℤ)) A) = obsSet d m 0 A := by
    simpa only [Nat.cast_zero,mul_zero,zero_sub] using obs_eq hn 0 A
  rw [he] at h
  exact ⟨A,hF (mem_lift.mpr ⟨mem_layer.mpr ⟨hA,by omega⟩,h⟩),le_rfl⟩

lemma sampled_strong (hn : n = d + 2*m + e)
    (hj : j < m) (hF : F ⊆ layer n (d+m)) (hs : Shifted n (d+m) F)
    (ht : meets (d+1) F) (hcore : core n d m j ⊆ F)
    (x : Config) (hx : Low.Good n d m e x) :
    Strong m j (fun S => acceptsAt n d F (x S)) := by
  refine ⟨sampled_monInt hn hF hs ht x hx.2.1 hx.2.2,?_,?_⟩
  · obtain ⟨hp,he⟩ := Splice.mem_stratum.mp (hx.1 _ (range_mono hj))
    exact accepted_core hn hcore hp (.inl he.ge)
  have hsub : Ico j m ⊆ range m := fun _ hz => mem_range.mpr (mem_Ico.mp hz).2
  obtain ⟨hp,he⟩ := Splice.mem_stratum.mp (hx.1 _ hsub)
  exact accepted_core hn hcore hp (.inr he.ge)

open Mixed.Splice in
/-- A finite distribution supported entirely on rules containing both pivot certificates. -/
theorem expected_strong (hn : n = d + 2*m + e) (hj : j < m) (hF : F ⊆ layer n (d+m))
    (hs : Shifted n (d+m) F) (ht : meets (d+1) F) (hcore : core n d m j ⊆ F) :
    ∃ U : Finset Config, ∃ w : Config → ℝ, ∃ f : Config → Block → Prop,
      (∀ x ∈ U, Strong m j (f x)) ∧ (∀ x ∈ U, 0 ≤ w x) ∧ (∑ x ∈ U, w x) = 1 ∧
      (∑ x ∈ U, w x * signCount n d m e 0 0 (f x)) = F.card ∧
      ∀ k ≤ d+m, ∀ l ≤ m+e, (∑ x ∈ U, w x * signCount n d m e k l (f x)) ≤
        (gamma n (d+m) k l F).card := by
  let χ := acceptsAt n d F
  let A := (range m).powerset
  obtain ⟨U,w,hgood,hw,h1,hlaw⟩ := Low.uniform_arrays hn
  let mean := fun S => ∑ x ∈ U, w x * if χ (x S) then (1:ℝ) else 0
  have eq (a b : ℤ) :
      (∑ x ∈ U, w x * count (paths n a b) (fun p => χ (x (obs d m p)))) =
        ∑ S ∈ A, (stratum n d m a b S).card * mean S := by
    have hx (x : Config) :
        count (paths n a b) (fun p => χ (x (obs d m p))) =
          ∑ S ∈ A, (stratum n d m a b S).card * (if χ (x S) then (1:ℝ) else 0) := by
      rw [decompose n d m]
      exact sum_congr rfl fun S _ => obs_count n d m a b S (fun P => χ (x P))
    simp_rw [hx,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun S _ => by
      rw [show mean S = ∑ x ∈ U, w x * if χ (x S) then (1:ℝ) else 0 from rfl,mul_sum]
      exact sum_congr rfl fun x _ => mul_left_comm _ _ _
  refine ⟨U,w,fun x S => χ (x S),?_,hw,h1,?_,?_⟩
  · intro x hx
    exact sampled_strong hn hj hF hs ht hcore x (hgood x hx)
  · change (∑ x ∈ U, w x * count (paths n (2*((0:ℕ):ℤ)-d) (2*((0:ℕ):ℤ)-e))
      (fun p => χ (x (obs d m p)))) = _
    simp only [Nat.cast_zero,mul_zero,zero_sub]
    rw [eq,← count_low hn hF hs,decompose n d m]
    exact sum_congr rfl fun S hS => hlaw χ S (mem_powerset.mp hS)
  intro k hk l hl
  change (∑ x ∈ U, w x * count (paths n (2*(k:ℤ)-d) (2*(l:ℤ)-e))
      (fun p => χ (x (obs d m p)))) ≤ _
  rw [eq,← count_acceptsAt hn hk hl hF hs,decompose n d m]
  apply sum_le_sum
  intro S hS
  apply le_of_mul_le_mul_left _ (low_pos hn hS)
  rw [mul_left_comm,show ((Low.low n d m e S).card:ℝ)*mean S = count _ χ
    from hlaw χ S (mem_powerset.mp hS)]
  exact order_real hn (mem_powerset.mp hS) k l χ (fun _ _ h => acceptsAt_mono h)

lemma center_eq (d : ℕ) (hj : j < m) :
    center d j = test d m (coord (j+1)) := by
  funext X
  apply propext
  simp [test,coord,obs,hj,center,atTime]

lemma center_low (hn : n = d + 2*m + e) (hj : j < m) :
    num n d e 0 0 (center d j) = ((template n d m (j+1)).card:ℝ) := by
  rw [template_count hn hj,center_eq d hj]
  rfl

lemma center_high (hn : n = d + 2*m + e) (hj : j < m)
    (hk : k ≤ d+m) (hl : l ≤ m+e) :
    num n d e k l (center d j) =
      ((gamma n (d+m) k l (template n d m (j+1))).card:ℝ) := by
  rw [template_gamma_count hn hj hk hl,center_eq d hj]
  rfl

lemma aggregate {α : Type} {T : Finset α} {w a b : α → ℝ} {x y u v r : ℝ}
    (hw : ∀ t ∈ T, 0 ≤ w t) (h1 : (∑ t ∈ T, w t) = 1)
    (hu : (∑ t ∈ T, w t * a t) = u) (hv : (∑ t ∈ T, w t * b t) ≤ v)
    (ha : ∀ t ∈ T, a t ≤ x) (hb : ∀ t ∈ T, y - b t ≤ r * (x - a t)) :
    u ≤ x ∧ y - v ≤ r * (x - u) := by
  constructor
  · have h := sum_le_sum (s := T) fun t ht => mul_le_mul_of_nonneg_left (ha t ht) (hw t ht)
    rwa [hu,←sum_mul,h1,one_mul] at h
  have he (t : α) (ht : t ∈ T) :
      w t * y - w t * b t ≤ r * (w t * x - w t * a t) := by
    have h := mul_le_mul_of_nonneg_left (hb t ht) (hw t ht)
    rwa [mul_left_comm (w t) r,mul_sub,mul_sub (w t)] at h
  have h := sum_le_sum he
  rw [sum_sub_distrib,←mul_sum,sum_sub_distrib,←sum_mul,←sum_mul,h1,one_mul,one_mul,hu] at h
  exact le_trans (sub_le_sub_left hv y) h

theorem family_bound (hn : n = d + 2*m + e) (hj : j < m)
    (hF : F ⊆ layer n (d+m)) (ht : meets (d+1) F) (hcore : core n d m j ⊆ F)
    (hkr : k ≤ d+m) (hlr : l ≤ m+e) (hk : Allowed d k) (hl : Allowed e l) :
    F.card ≤ (template n d m (j+1)).card ∧
    ((gamma n (d+m) k l (template n d m (j+1))).card:ℝ) -
      (gamma n (d+m) k l F).card ≤
      slope d m e j k l * (((template n d m (j+1)).card:ℝ) - F.card) ∧
    F.card * (gamma n (d+m) k l (template n d m (j+1))).card ≤
      (gamma n (d+m) k l F).card * (template n d m (j+1)).card := by
  obtain ⟨G,hG,hcard,hI,hs,hkeep,hnear⟩ := shift_keep hF ht hcore (core_shifted hn j)
  obtain ⟨T,w,f,hf,hw,h1,hsize,hupper⟩ := expected_strong hn hj hG hs hI hkeep
  let a := fun x => num n d e 0 0 (test d m (f x))
  let b := fun x => num n d e k l (test d m (f x))
  have hu : (∑ x ∈ T, w x * a x) = (F.card:ℝ) := by
    rw [← hcard]
    exact hsize
  have hv : (∑ x ∈ T, w x * b x) ≤ ((gamma n (d+m) k l F).card:ℝ) :=
    le_trans (hupper k hkr l hlr) (by exact_mod_cast hnear k l)
  obtain ⟨hA,hB⟩ := aggregate hw h1 hu hv
    (fun x hx => low_bound hn hj (hf x hx))
    (fun x hx => sharp_bound hn hj (hf x hx) hk hl)
  have hC := ratio_from_sharp (num_nn ..) hA hB (slope_gain hn hj hk hl)
  rw [center_low hn hj] at hA hB hC
  rw [center_high hn hj hkr hlr] at hB hC
  exact ⟨by exact_mod_cast hA,hB,by exact_mod_cast hC⟩

#print axioms shift_keep
#print axioms expected_strong
#print axioms family_bound

end Mixed.Pivot
