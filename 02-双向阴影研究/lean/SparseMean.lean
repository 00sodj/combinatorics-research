import MixedReduction

/-! A finite common grid of conditional quantiles. Ties in the height are
broken by an arbitrary fixed enumeration. No random real variables occur. -/

noncomputable section
open Finset Deep
open scoped Classical
namespace Mixed.Sparse

variable {α β : Type} {A : Finset α} {B : Finset β} {g h : α → ℝ}

def mean (A : Finset α) (g : α → ℝ) : ℝ := (∑ x ∈ A, g x) / A.card

lemma card_pos_real (ha : A.Nonempty) : 0 < (A.card:ℝ) := by exact_mod_cast card_pos.mpr ha

lemma mean_congr (he : ∀ x ∈ A, g x = h x) : mean A g = mean A h := by
  unfold mean
  rw [sum_congr rfl he]

lemma mean_const (ha : A.Nonempty) (c : ℝ) : mean A (fun _ => c) = c := by
  unfold mean
  rw [sum_const,nsmul_eq_mul,mul_comm,mul_div_cancel_right₀ _ (card_pos_real ha).ne']

lemma mean_mul (ha : A.Nonempty) (g : α → ℝ) :
    (A.card:ℝ) * mean A g = ∑ x ∈ A, g x := by
  unfold mean
  exact mul_div_cancel₀ _ (card_pos_real ha).ne'

lemma mean_pair (A : Finset α) (B : Finset β) (g : α × β → ℝ) :
    mean (A ×ˢ B) g = mean A (fun a => mean B (fun b => g (a,b))) := by
  simp only [mean,card_product,Nat.cast_mul,sum_product,div_eq_mul_inv,←sum_mul]
  rw [mul_inv_rev, mul_assoc]

lemma mean_reflect (N : ℕ) (g : ℕ → ℝ) :
    mean (range N) (fun i => g (N-1-i)) = mean (range N) g := by
  unfold mean
  apply congrArg (fun x : ℝ => x / (range N).card)
  have mem : ∀ i ∈ range N, N-1-i ∈ range N := by
    intro i hi
    have h := mem_range.mp hi
    exact mem_range.mpr (by omega)
  have inv : ∀ i ∈ range N, N-1-(N-1-i) = i := by
    intro i hi
    have h := mem_range.mp hi
    omega
  exact sum_bij' (fun i _ => N-1-i) (fun i _ => N-1-i) mem mem inv inv (fun _ _ => rfl)

/-- Enumerate a finite set in order of a possibly non-injective key. -/
lemma enumerate [Inhabited α] (A : Finset α) (f : α → ℤ) :
    ∃ u : ℕ → α, (∀ b < A.card, u b ∈ A) ∧
      (∀ b c, b ≤ c → c < A.card → f (u b) ≤ f (u c)) ∧
      ∀ g : α → ℝ, (∑ b ∈ range A.card, g (u b)) = ∑ x ∈ A, g x := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases ha : A.Nonempty
    case neg =>
      rw [not_nonempty_iff_eq_empty.mp ha]
      exact ⟨fun _ => default,by simp,by simp,by simp⟩
    obtain ⟨a,ha',hmin⟩ := A.exists_min_image f ha
    obtain ⟨v,hv,hord,hsum⟩ := ih (A.erase a) (erase_ssubset ha')
    let u : ℕ → α := fun i => Nat.casesOn i a v
    have hc := card_erase_add_one ha'
    refine ⟨u,?_,?_,?_⟩
    · rintro (_|b) hb
      · exact ha'
      exact mem_of_mem_erase (hv b (by omega))
    · rintro (_|b) (_|c) hbc hc'
      · exact le_rfl
      · exact hmin _ (mem_of_mem_erase (hv c (by omega)))
      · omega
      exact hord b c (by omega) (by omega)
    intro g
    rw [←hc,sum_range_succ',← sum_erase_add _ _ ha']
    change (∑ b ∈ range (A.erase a).card, g (v b)) + g a = _
    rw [hsum]

variable {E F : Finset Trace} {t N : ℕ} {p q : ℕ → Trace}

/-- A uniform path sampler, sorted at the height currently being exposed. -/
structure Deck (E : Finset Trace) (t N : ℕ) (p : ℕ → Trace) : Prop where
  mem : ∀ b < N, p b ∈ E
  sorted : ∀ b c, b ≤ c → c < N → p b t ≤ p c t
  law : ∀ g : Trace → ℝ, mean (range N) (fun b => g (p b)) = mean E g

theorem deck_exists (t : ℕ) (hN : 0 < N) (hd : E.card ∣ N) :
    ∃ p : ℕ → Trace, Deck E t N p := by
  let a := N/E.card
  have he : E.card * a = N := Nat.mul_div_cancel' hd
  have ha : 0 < a := Nat.pos_of_ne_zero (fun h => by rw [h,mul_zero] at he; omega)
  let T := E ×ˢ range a
  have ht : T.card = N := by unfold T; rw [card_product,card_range,he]
  obtain ⟨u,hu,hord,hsum⟩ := enumerate T (fun z => z.1 t)
  rw [ht] at hu hord hsum
  refine ⟨fun b => (u b).1,fun b hb => (mem_product.mp (hu b hb)).1,hord,?_⟩
  intro g
  have h := hsum (fun z => g z.1)
  simp only [T,sum_product,sum_const,card_range,nsmul_eq_mul,←mul_sum] at h
  unfold mean
  rw [card_range,h,←he,Nat.cast_mul,mul_comm (E.card:ℝ)]
  exact mul_div_mul_left _ _ (show (a:ℝ) ≠ 0 by positivity)

def Dominates (E F : Finset Trace) (t : ℕ) : Prop :=
  ∀ h : ℤ, (E.filter (fun P => h ≤ P t)).card * F.card ≤
    E.card * (F.filter (fun P => h ≤ P t)).card

theorem compare_decks (hp : Deck E t N p) (hq : Deck F t N q) (h : Dominates E F t)
    {b : ℕ} (hb : b < N) : p b t ≤ q b t := by
  by_contra! hlt
  let χ : Trace → ℝ := fun X => if p b t ≤ X t then 1 else 0
  have hE : E.Nonempty := ⟨p b,hp.mem b hb⟩
  have hF : F.Nonempty := ⟨q b,hq.mem b hb⟩
  have hmean : mean E χ ≤ mean F χ := by
    unfold mean χ
    simp only [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    rw [div_le_div_iff₀ (card_pos_real hE) (card_pos_real hF)]
    rw [mul_comm _ (E.card : ℝ)]
    exact_mod_cast h (p b t)
  rw [←hp.law,←hq.law] at hmean
  have hb' := mem_range.mpr hb
  apply (not_lt.mpr hmean)
  unfold mean
  apply div_lt_div_of_pos_right _ (card_pos_real ⟨b,hb'⟩)
  apply sum_lt_sum
  · intro i hi
    rcases le_total i b with h1|h1
    · have hu := lt_of_le_of_lt (hq.sorted i b h1 hb) hlt
      simp only [χ,ite_eq_right (not_le_of_gt hu)]
      split <;> norm_num
    · have hu := hp.sorted b i h1 (mem_range.mp hi)
      simp only [χ,ite_eq_left hu]
      split <;> norm_num
  refine ⟨b,hb',?_⟩
  simp [χ,not_le_of_gt hlt]

theorem reflect_deck (hp : Deck E t N p) :
    Deck (E.image (fun X => -X)) t N (fun b => -p (N-1-b)) := by
  refine ⟨?_,?_,?_⟩
  · intro b hb
    exact mem_image_of_mem _ (hp.mem (N-1-b) (by omega))
  · intro b c hbc hc
    simp only [Pi.neg_apply,neg_le_neg_iff]
    exact hp.sorted _ _ (by omega) (by omega)
  intro g
  rw [mean_reflect N (fun i => g (-p i)), hp.law (fun X => g (-X))]
  have hinj : Function.Injective (fun X : Trace => -X) := fun _ _ h => neg_injective h
  unfold mean
  rw [card_image_of_injective _ hinj,sum_image hinj.injOn]

#print axioms deck_exists
#print axioms compare_decks
#print axioms reflect_deck
end Mixed.Sparse
