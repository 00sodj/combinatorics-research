import SparseArray
import SparseWitness

/-! Exact reduction for a fixed collection of prescribed prefixes.
The allowed mixture support can be chosen independently of that collection. -/

noncomputable section
open Finset Deep
open scoped Classical
namespace Mixed.Sparse

variable {n d m e k l : ℕ} {I S L : Block} {F : Fam}

lemma split_marks (n d : ℕ) (I : Block) (a b : ℤ) (χ : Trace → Prop) :
    count (paths n a b) χ = ∑ S ∈ I.powerset, count (cell n d I a b S) χ := by
  have h : ∀ P ∈ paths n a b, mark d I P ∈ I.powerset :=
    fun P _ => mem_powerset.mpr (filter_subset _ _)
  simp only [← Heat.sum_count, cell]
  exact (sum_fiberwise_of_maps_to h _).symm

lemma mark_count (n d : ℕ) (I : Block) (a b : ℤ) (S : Block) (f : Block → Prop) :
    count (cell n d I a b S) (fun P => f (mark d I P)) =
      ((cell n d I a b S).card:ℝ) * (if f S then 1 else 0) := by
  rw [← Heat.sum_count]
  calc
    _ = ∑ _P ∈ cell n d I a b S, if f S then (1:ℝ) else 0 := by
      apply sum_congr rfl
      intro P hp
      simp only [(mem_cell.mp hp).2]
    _ = _ := by rw [sum_const,nsmul_eq_mul]

lemma base_pos (hn : n = d+2*m+e) (hI : I ⊆ range m) (hs : S ⊆ I) :
    0 < ((base n d e I S).card : ℝ) :=
  card_pos_real ⟨_,start hn hI hs⟩

lemma compare_counts (n d e k l : ℕ) (I S : Block)
    (χ : Trace → Prop) (hχ : ∀ P Q, P ≤ Q → χ P → χ Q) :
    (cell n d I (2*(k:ℤ)-d) (2*(l:ℤ)-e) S).card * count (base n d e I S) χ ≤
      (base n d e I S).card * count (cell n d I (2*(k:ℤ)-d) (2*(l:ℤ)-e) S) χ := by
  rw [mul_comm]
  unfold count
  exact_mod_cast unpinned n d e k l I S χ hχ

lemma mean_weight {α : Type} (A : Finset α) (g : α → ℝ) :
    (∑ a ∈ A, (A.card : ℝ)⁻¹ * g a) = mean A g := by
  rw [←mul_sum,mean,div_eq_mul_inv,mul_comm]

/-- One finite mixture of rules controls every mixed neighbourhood simultaneously. -/
theorem expected (hn : n = d+2*m+e) (hI : I ⊆ range m)
    (hF : F ⊆ layer n (d+m)) (hs : Shifted n (d+m) F) (ht : Witness d I F) :
    ∃ (α : Type) (A : Finset α) (w : α → ℝ) (f : α → Block → Prop),
      (∀ a ∈ A, MonInt m (f a) ∧ Depends m I (f a)) ∧
      (∀ a ∈ A, 0 ≤ w a) ∧ (∑ a ∈ A, w a) = 1 ∧
      (∑ a ∈ A, w a * signCount n d m e 0 0 (f a)) = F.card ∧
      ∀ k ≤ d+m, ∀ l ≤ m+e, (∑ a ∈ A, w a * signCount n d m e k l (f a)) ≤
        (gamma n (d+m) k l F).card := by
  obtain ⟨α,A,x,hA,_,hmono,hneg,hlaw⟩ := uniform_arrays hn hI
  let χ := acceptsAt n d F
  let w : α → ℝ := fun _ => (A.card:ℝ)⁻¹
  let f := fun a => rule n d I F (x a)
  let μ := fun S => ∑ a ∈ A, w a * if χ (x a S) then (1:ℝ) else 0
  have hμ (S : Block) (hS : S ⊆ I) :
      (base n d e I S).card * μ S = count (base n d e I S) χ := by
    have hne : (base n d e I S).Nonempty := ⟨_,start hn hI hS⟩
    unfold μ w
    rw [mean_weight,hlaw S hS (fun P => if χ P then (1:ℝ) else 0),mean_mul hne,Heat.sum_count]
  have eq (u v : ℤ) :
      (∑ a ∈ A, w a * count (paths n u v) (fun P => f a (obs d m P))) =
        ∑ S ∈ I.powerset, (cell n d I u v S).card * μ S := by
    have hx (a : α) :
        count (paths n u v) (fun P => f a (obs d m P)) =
          ∑ S ∈ I.powerset, (cell n d I u v S).card *
            (if χ (x a S) then (1:ℝ) else 0) := by
      unfold f rule
      simp_rw [←mark_eq hI]
      rw [split_marks n d I]
      exact sum_congr rfl fun S _ => mark_count n d I u v S (fun P => χ (x a P))
    simp_rw [hx,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun S _ => by
      unfold μ
      rw [mul_sum]
      exact sum_congr rfl fun a _ => mul_left_comm _ _ _
  refine ⟨α,A,w,f,?_,?_,?_,?_,?_⟩
  · intro a ha
    exact ⟨rule_monInt hn hI ht _ (hmono a ha) (hneg a ha),rule_depends n d m I F (x a)⟩
  · intro a _
    unfold w
    positivity
  · unfold w
    rw [sum_const,nsmul_eq_mul,mul_inv_cancel₀ (card_pos_real hA).ne']
  · change (∑ a ∈ A, w a * count (paths n (2*((0:ℕ):ℤ)-d) (2*((0:ℕ):ℤ)-e))
      (fun P => f a (obs d m P))) = _
    simp only [Nat.cast_zero,mul_zero,zero_sub]
    rw [eq,←count_low hn hF hs,split_marks n d I]
    exact sum_congr rfl fun S hS => hμ S (mem_powerset.mp hS)
  intro k hk l hl
  change (∑ a ∈ A, w a * count (paths n (2*(k:ℤ)-d) (2*(l:ℤ)-e))
      (fun P => f a (obs d m P))) ≤ _
  rw [eq,←count_acceptsAt hn hk hl hF hs,split_marks n d I]
  apply sum_le_sum
  intro S hS
  apply le_of_mul_le_mul_left _ (base_pos hn hI (mem_powerset.mp hS))
  rw [mul_left_comm,hμ S (mem_powerset.mp hS)]
  exact compare_counts n d e k l I S χ (fun _ _ h => acceptsAt_mono h)

/-- Sufficient direction for arbitrary families, no shifting assumption.
In particular L can equal I, as in the separated-observation theorem. -/
theorem sufficient (hn : n = d+2*m+e) (hI : I ⊆ range m)
    (hall : ∀ f, MonInt m f → Depends m I f →
      ∃ w, signBound n d m e f w ∧ Supported m L w)
    (hF : F ⊆ layer n (d+m)) (ht : Witness d I F) :
    ∃ v, familyBound n d m e F v ∧ Supported m L v := by
  obtain ⟨G,hG,hcard,hcert,hs,hnear⟩ := shift_all hF ht
  obtain ⟨α,U,w,f,hf,hw,h1,hsize,hbound⟩ := expected hn hI hG hs hcert
  have hchoose : ∀ x, ∃ p, x ∈ U → signBound n d m e (f x) p ∧ Supported m L p := by
    intro x
    by_cases hx : x ∈ U
    · obtain ⟨p,hp⟩ := hall (f x) (hf x hx).1 (hf x hx).2
      exact ⟨p,fun _ => hp⟩
    exact ⟨fun _ => 0,fun h => False.elim (hx h)⟩
  choose p hp using hchoose
  let v := fun j => ∑ x ∈ U, w x * p x j
  have hsign (x : α) (hx : x ∈ U) := (hp x hx).1
  have hsupport : Supported m L v := by
    intro j hj hj' hout
    apply sum_eq_zero
    intro x hx
    rw [(hp x hx).2 j hj hj' hout,mul_zero]
  have collapse (C : ℕ → ℝ) :
      (∑ j ∈ range (m+1), v j * C j) =
        ∑ x ∈ U, w x * (∑ j ∈ range (m+1), p x j * C j) := by
    simp only [v,sum_mul,mul_sum,mul_assoc]
    rw [sum_comm]
  refine ⟨v,⟨⟨?_,?_⟩,?_,?_⟩,hsupport⟩
  · intro j hj
    exact sum_nonneg fun x hx => mul_nonneg (hw x hx) ((hsign x hx).1.1 j hj)
  · have hc := collapse (fun _ => 1)
    simp only [mul_one] at hc
    rw [hc,← h1]
    exact sum_congr rfl fun x hx => by rw [(hsign x hx).1.2,mul_one]
  · rw [← hcard,← hsize,collapse (fun j => (template n d m j).card)]
    refine sum_congr rfl ?_
    intro x hx
    rw [(hsign x hx).2.1]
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
  refine le_trans (le_of_eq ?_) ((hsign x hx).2.2 k hk l hl)
  refine sum_congr rfl ?_
  intro j hj
  have hj' := mem_range.mp hj
  rw [template_gamma_count hn (show j ≤ m by omega) hk hl]

/-- Exact equivalence for specified witnesses and specified mixture support. -/
theorem family_iff_signs (hn : n = d+2*m+e) (hI : I ⊆ range m) (L : Block) :
    (∀ F ⊆ layer n (d+m), Witness d I F →
      ∃ w, familyBound n d m e F w ∧ Supported m L w) ↔
    (∀ f, MonInt m f → Depends m I f →
      ∃ w, signBound n d m e f w ∧ Supported m L w) := by
  constructor
  · intro hall f hf hi
    obtain ⟨w,hw,hL⟩ := hall _ (lift_sub ..) (lift_witness n d hf hi)
    exact ⟨w,(bound_iff hn hf w).mp hw,hL⟩
  intro hall F hF ht
  exact sufficient hn hI hall hF ht

/-- If no specific support is required, all m templates are available. -/
theorem family_iff_unrestricted (hn : n = d+2*m+e) (hI : I ⊆ range m) :
    (∀ F ⊆ layer n (d+m), Witness d I F → ∃ w, familyBound n d m e F w) ↔
    (∀ f, MonInt m f → Depends m I f → ∃ w, signBound n d m e f w) := by
  simpa only [unrestricted,and_true] using family_iff_signs hn hI (range m)

#print axioms expected
#print axioms sufficient
#print axioms family_iff_signs
#print axioms family_iff_unrestricted
end Mixed.Sparse
