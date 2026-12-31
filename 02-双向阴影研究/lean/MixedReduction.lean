import MixedLow
import MixedShift

/-!
The exact reduction, for arbitrary parameters. It compares the existence
of a single law simultaneously for all (k,l) on the two sides. It does
not assume that all increasing intersecting sign families admit this law.
-/

noncomputable section
open Finset Deep Mixed.Splice
open scoped Classical
namespace Mixed

variable {n d m e R k l : ℕ} {F : Fam}

lemma gamma_zero (hF : F ⊆ layer n R) : gamma n R 0 0 F = F := by
  ext Y
  constructor
  · intro h
    obtain ⟨hy,A,ha,hnear⟩ := mem_filter.mp h
    have hempty : A \ Y = ∅ := card_eq_zero.mp (by omega)
    have hsub : A ⊆ Y := by
      intro i hi
      by_contra h'
      have hh := mem_sdiff.mpr (show i ∈ A ∧ i ∉ Y from ⟨hi,h'⟩)
      rw [hempty] at hh
      exact notMem_empty _ hh
    have he : A = Y := eq_of_subset_of_card_le hsub (by
      have h1 := (mem_layer.mp (hF ha)).2
      have h2 := (mem_layer.mp hy).2
      omega)
    rwa [← he]
  intro h
  exact mem_filter.mpr ⟨hF h,Y,h,by simp⟩

lemma acceptsAt_mono {P Q : Trace} (h : P ≤ Q) : acceptsAt n d F P → acceptsAt n d F Q := by
  rintro ⟨A,ha,hA⟩
  exact ⟨A,ha,le_trans hA h⟩

lemma count_acceptsAt (hn : n = d + 2*m + e) (hk : k ≤ d+m) (hl : l ≤ m+e)
    (hF : F ⊆ layer n (d+m)) (hs : Shifted n (d+m) F) :
    count (paths n (2*(k:ℤ)-d) (2*(l:ℤ)-e)) (acceptsAt n d F) =
      ((gamma n (d+m) k l F).card : ℝ) := by
  unfold count
  rw [gamma_paths hn hk hl hF hs]

lemma count_low (hn : n = d + 2*m + e)
    (hF : F ⊆ layer n (d+m)) (hs : Shifted n (d+m) F) :
    count (paths n (-(d:ℤ)) (-(e:ℤ))) (acceptsAt n d F) = (F.card : ℝ) := by
  simpa only [Nat.cast_zero,mul_zero,zero_sub,gamma_zero hF] using
    count_acceptsAt hn (Nat.zero_le _) (Nat.zero_le _) hF hs

lemma decompose (n d m : ℕ) (a b : ℤ) (χ : Trace → Prop) :
    count (paths n a b) χ =
    ∑ S ∈ (range m).powerset, count (stratum n d m a b S) χ := by
  have h : ∀ P ∈ paths n a b, obs d m P ∈ (range m).powerset :=
    fun P _ => mem_powerset.mpr (filter_subset _ _)
  simp only [← Heat.sum_count, stratum]
  exact (sum_fiberwise_of_maps_to h _).symm

lemma obs_count (n d m : ℕ) (a b : ℤ) (S : Block) (f : Block → Prop) :
    count (stratum n d m a b S) (fun P => f (obs d m P)) =
      ((stratum n d m a b S).card:ℝ) * (if f S then 1 else 0) := by
  rw [← Heat.sum_count]
  calc
    _ = ∑ _P ∈ stratum n d m a b S, if f S then (1:ℝ) else 0 := by
      apply sum_congr rfl
      intro P hp
      simp only [(mem_stratum.mp hp).2]
    _ = _ := by rw [sum_const,nsmul_eq_mul]

lemma low_pos (hn : n = d + 2*m + e) {S : Block} (hs : S ∈ (range m).powerset) :
    0 < ((Low.low n d m e S).card : ℝ) := by
  have he : (Low.low n d m e S).Nonempty := ⟨_,Low.initial_mem hn (mem_powerset.mp hs)⟩
  exact_mod_cast card_pos.mpr he

lemma order_real (hn : n = d + 2*m + e) {S : Block} (hs : S ⊆ range m) (k l : ℕ)
    (χ : Trace → Prop) (hχ : ∀ P Q, P ≤ Q → χ P → χ Q) :
    (stratum n d m (2*(k:ℤ)-d) (2*(l:ℤ)-e) S).card * count (Low.low n d m e S) χ ≤
      (Low.low n d m e S).card * count (stratum n d m (2*(k:ℤ)-d) (2*(l:ℤ)-e) S) χ := by
  rw [mul_comm]
  unfold count
  exact_mod_cast stratum_order hn (Subset.refl _) hs k l χ hχ

abbrev Config := Block → Trace

/-- A single finite distribution of sign rules with all the desired expectations. -/
theorem expected (hn : n = d + 2*m + e) (hF : F ⊆ layer n (d+m))
    (hs : Shifted n (d+m) F) (ht : meets (d+1) F) :
    ∃ U : Finset Config, ∃ w : Config → ℝ, ∃ f : Config → Block → Prop,
      (∀ x ∈ U, MonInt m (f x)) ∧ (∀ x ∈ U, 0 ≤ w x) ∧ (∑ x ∈ U, w x) = 1 ∧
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
    exact sampled_monInt hn hF hs ht x (hgood x hx).2.1 (hgood x hx).2.2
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

/-- Sufficient direction without any shifted-family hypothesis. -/
theorem sufficient (hn : n = d + 2*m + e)
    (hall : ∀ f, MonInt m f → ∃ w, signBound n d m e f w)
    (hF : F ⊆ layer n (d+m)) (ht : meets (d+1) F) :
    ∃ v, familyBound n d m e F v := by
  obtain ⟨G,hG,hcard,hI,hs,hnear⟩ := Compression.shift_all hF ht
  obtain ⟨U,w,f,hf,hw,h1,hsize,hbound⟩ := expected hn hG hs hI
  have hchoose : ∀ x, ∃ p, x ∈ U → signBound n d m e (f x) p := by
    intro x
    by_cases hx : x ∈ U
    · obtain ⟨p,hp⟩ := hall (f x) (hf x hx)
      exact ⟨p,fun _ => hp⟩
    exact ⟨fun _ => 0,fun h => False.elim (hx h)⟩
  choose p hp using hchoose
  let v := fun j => ∑ x ∈ U, w x * p x j
  have collapse (C : ℕ → ℝ) :
      (∑ j ∈ range (m+1), v j * C j) =
        ∑ x ∈ U, w x * (∑ j ∈ range (m+1), p x j * C j) := by
    simp only [v,sum_mul,mul_sum,mul_assoc]
    rw [sum_comm]
  refine ⟨v,⟨?_,?_⟩,?_,?_⟩
  · intro j hj
    exact sum_nonneg fun x hx => mul_nonneg (hw x hx) ((hp x hx).1.1 j hj)
  · have hc := collapse (fun _ => 1)
    simp only [mul_one] at hc
    rw [hc,← h1]
    exact sum_congr rfl fun x hx => by rw [(hp x hx).1.2,mul_one]
  · rw [← hcard,← hsize,collapse (fun j => (template n d m j).card)]
    refine sum_congr rfl ?_
    intro x hx
    rw [(hp x hx).2.1]
    apply congrArg (fun z : ℝ => w x * z)
    refine sum_congr rfl ?_
    intro j hj
    have hj' := mem_range.mp hj
    rw [template_count hn (show j ≤ m by omega)]
  intro k hk l hl
  rw [collapse (fun j => (gamma n (d+m) k l (template n d m j)).card)]
  refine le_trans ?_ ((hbound k hk l hl).trans (by exact_mod_cast hnear k l))
  apply sum_le_sum
  intro x hx
  refine mul_le_mul_of_nonneg_left ?_ (hw x hx)
  refine le_trans (le_of_eq ?_) ((hp x hx).2.2 k hk l hl)
  refine sum_congr rfl ?_
  intro j hj
  have hj' := mem_range.mp hj
  rw [template_gamma_count hn (show j ≤ m by omega) hk hl]

/-- The exact equivalence, valid at every rank and for all nonnegative d and e. -/
theorem family_iff_signs (hn : n = d + 2*m + e) :
    (∀ F ⊆ layer n (d+m), meets (d+1) F → ∃ w, familyBound n d m e F w) ↔
    (∀ f, MonInt m f → ∃ w, signBound n d m e f w) := by
  constructor
  · intro hall
    exact necessary hn (fun F hF _ ht => hall F hF ht)
  intro hall F hF ht
  exact sufficient hn hall hF ht

/-- The same equivalence in the paper's original n,R,t parameters. -/
theorem paper_iff_signs {t : ℕ} (ht : 1 ≤ t) (htr : t ≤ R) (hn : 2*R-t < n) :
    (∀ F ⊆ layer n R, meets t F →
      ∃ w, familyBound n (t-1) (R-(t-1)) (n+(t-1)-2*R) F w) ↔
    (∀ f, MonInt (R-(t-1)) f →
      ∃ w, signBound n (t-1) (R-(t-1)) (n+(t-1)-2*R) f w) := by
  have he := family_iff_signs (n := n) (d := t-1) (m := R-(t-1)) (e := n+(t-1)-2*R)
    (by omega)
  rw [show t-1+(R-(t-1)) = R by omega, show t-1+1 = t by omega] at he
  exact he

#print axioms expected
#print axioms sufficient
#print axioms family_iff_signs
#print axioms paper_iff_signs

end Mixed
