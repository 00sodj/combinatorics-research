import MixedLift

/-!
A direct involution for conditional domination of paths. The endpoints are
ordered and the prescribed signs may be ordered, on any common set of times.
Only equal parity of the two starting heights is needed. The proof neither
normalizes by a possibly zero cardinality nor assumes any mixing limit.
-/

noncomputable section
open Finset Deep
open scoped Classical
namespace Mixed
namespace Splice

variable {n i : ℕ} {D : ℕ → Prop} {P Q : Trace} {a b c d : ℤ}

/-- Exchange the interval between two meetings if there is no barrier between them. -/
def cut (n : ℕ) (D : ℕ → Prop) (P Q : Trace) (i : ℕ) : Prop :=
  ∃ u v, u ≤ i ∧ i ≤ v ∧ v ≤ n ∧ P u = Q u ∧ P v = Q v ∧
    ∀ j, u ≤ j → j ≤ v → ¬ D j

def swap (n : ℕ) (D : ℕ → Prop) (P Q : Trace) : Trace :=
  fun i => if cut n D P Q i then Q i else P i

lemma cut_comm (n : ℕ) (D : ℕ → Prop) (P Q : Trace) (i : ℕ) :
    cut n D P Q i ↔ cut n D Q P i := by
  constructor <;> rintro ⟨u,v,h1,h2,h3,h4,h5,h6⟩ <;>
    exact ⟨u,v,h1,h2,h3,h4.symm,h5.symm,h6⟩

lemma meeting (n : ℕ) (D : ℕ → Prop) (P Q : Trace) (i : ℕ) :
    swap n D P Q i = swap n D Q P i ↔ P i = Q i := by
  unfold swap
  rw [cut_comm n D Q P]
  split <;> simp [eq_comm]

lemma cut_unchanged (n : ℕ) (D : ℕ → Prop) (P Q : Trace) (i : ℕ) :
    cut n D (swap n D P Q) (swap n D Q P) i ↔ cut n D P Q i := by
  simp only [cut, meeting]

lemma involution (n : ℕ) (D : ℕ → Prop) (P Q : Trace) :
    swap n D (swap n D P Q) (swap n D Q P) = P := by
  funext i
  rw [swap, cut_unchanged]
  unfold swap
  rw [cut_comm n D Q P]
  split <;> rfl

lemma fixed_barrier (h : D i) (n : ℕ) (P Q : Trace) : swap n D P Q i = P i := by
  have hc : ¬ cut n D P Q i := by
    rintro ⟨u,v,h1,h2,_,_,_,h6⟩
    exact h6 i h1 h2 h
  simp [swap,hc]

theorem walk (D : ℕ → Prop) (hp : Walk n a b P) (hq : Walk n c d Q) :
    Walk n a b (swap n D P Q) := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [swap]
    split
    · rename_i hc
      obtain ⟨u,v,h1,_,_,hu,_,_⟩ := hc
      have hu0 : u = 0 := by omega
      rw [hu0] at hu
      exact hu.symm.trans hp.1
    exact hp.1
  · rw [swap]
    split
    · rename_i hc
      obtain ⟨u,v,_,h2,h3,_,hv,_⟩ := hc
      have hvn : v = n := by omega
      rw [hvn] at hv
      exact hv.symm.trans hp.2.1
    exact hp.2.1
  · intro j hj
    rw [swap]
    split
    · exact hq.2.2.1 j hj
    exact hp.2.2.1 j hj
  intro j hj
  have s1 := hp.2.2.2 j hj
  have s2 := hq.2.2.2 j hj
  unfold swap
  by_cases h : cut n D P Q j
  · by_cases h' : cut n D P Q (j+1)
    · simp only [h,h',ite_true]; exact s2
    obtain ⟨u,v,h1,h2,h3,h4,h5,h6⟩ := h
    have he : j = v := by
      by_contra he'
      exact h' ⟨u,v,by omega,by omega,h3,h4,h5,h6⟩
    have hj' : P j = Q j := by rwa [he]
    have h : cut n D P Q j := ⟨u,v,h1,h2,h3,h4,h5,h6⟩
    simp only [h,h',ite_true,ite_false,← hj']
    exact s1
  by_cases h' : cut n D P Q (j+1)
  · obtain ⟨u,v,h1,h2,h3,h4,h5,h6⟩ := h'
    have he : j+1 = u := by
      by_contra he'
      exact h ⟨u,v,by omega,by omega,h3,h4,h5,h6⟩
    have hj' : P (j+1) = Q (j+1) := by rwa [he]
    have h' : cut n D P Q (j+1) := ⟨u,v,h1,h2,h3,h4,h5,h6⟩
    simp only [h,h',ite_true,ite_false,← hj']
    exact s1
  simp only [h,h',ite_false]; exact s1

theorem dominates (hp : Walk n a b P) (hq : Walk n c d Q)
    (hstart : a ≤ c) (hend : b ≤ d) (hpar : (a-c)%2 = 0)
    (hbar : ∀ i ≤ n, D i → P i < Q i) :
    P ≤ swap n D Q P := by
  have hprev : ∀ i ≤ n, Q i ≤ P i →
      ∃ u ≤ i, P u = Q u ∧ ∀ j, u ≤ j → j ≤ i → ¬D j := by
    intro i
    induction i with
    | zero =>
      intro hi h
      refine ⟨0,le_rfl,?_,?_⟩
      · have h1 := hp.1
        have h2 := hq.1
        omega
      intro j _ hj hd
      have he : j = 0 := by omega
      subst j
      exact (hbar 0 hi hd).not_ge h
    | succ i ih =>
      intro hi h
      by_cases he : P (i+1) = Q (i+1)
      · refine ⟨i+1,le_rfl,he,?_⟩
        intro j hj hj' hd
        have heq : j = i+1 := by omega
        subst j
        exact (hbar (i+1) hi hd).not_ge h
      have h1 := hp.parity (i+1) hi
      have h2 := hq.parity (i+1) hi
      have h3 := hp.2.2.2 i (by omega)
      have h4 := hq.2.2.2 i (by omega)
      obtain ⟨u,hu,heq,hfree⟩ := ih (by omega) (by omega)
      refine ⟨u,by omega,heq,?_⟩
      intro j hj hj' hd
      by_cases heq : j = i+1
      · subst j
        exact (hbar (i+1) hi hd).not_ge h
      exact hfree j hj (by omega) hd
  have hnext : ∀ r i, i + r = n → Q i ≤ P i →
      ∃ v, i ≤ v ∧ v ≤ n ∧ P v = Q v ∧ ∀ j, i ≤ j → j ≤ v → ¬D j := by
    intro r
    induction r with
    | zero =>
      intro i hi h
      have he : i = n := by omega
      subst i
      refine ⟨n,le_rfl,le_rfl,?_,?_⟩
      · have h1 := hp.2.1
        have h2 := hq.2.1
        omega
      intro j hj hj' hd
      have heq : j = n := by omega
      subst j
      exact (hbar n le_rfl hd).not_ge h
    | succ r ih =>
      intro i hi h
      by_cases he : P i = Q i
      · refine ⟨i,le_rfl,by omega,he,?_⟩
        intro j hj hj' hd
        have heq : j = i := by omega
        subst j
        exact (hbar i (by omega) hd).not_ge h
      have h1 := hp.parity i (by omega)
      have h2 := hq.parity i (by omega)
      have h3 := hp.2.2.2 i (by omega)
      have h4 := hq.2.2.2 i (by omega)
      obtain ⟨v,hv,hvn,heq,hfree⟩ := ih (i+1) (by omega) (by omega)
      refine ⟨v,by omega,hvn,heq,?_⟩
      intro j hj hj' hd
      by_cases heq : j = i
      · subst j
        exact (hbar i (by omega) hd).not_ge h
      exact hfree j (by omega) hj' hd
  intro i
  rw [swap]
  split
  · exact le_rfl
  rename_i hc
  by_contra! h
  have hi : i ≤ n := by
    by_contra! h'
    rw [hp.2.2.1 i h',hq.2.2.1 i h'] at h
    exact (lt_irrefl (0:ℤ)) h
  obtain ⟨u,hu,he,h1⟩ := hprev i hi h.le
  obtain ⟨v,hv,hvn,hv',h2⟩ := hnext (n-i) i (by omega) h.le
  apply hc
  refine ⟨u,v,hu,hv,hvn,he.symm,hv'.symm,?_⟩
  intro j hj hj'
  by_cases hji : j ≤ i
  · exact h1 j hj hji
  exact h2 j (by omega) hj'

/-- A common set of times with possibly different prescribed signs. -/
def slice (n : ℕ) (a b : ℤ) (I S : ℕ → Prop) : Finset Trace :=
  (paths n a b).filter (fun P => ∀ i ≤ n, I i → (0 < P i ↔ S i))

def barrier (I S U : ℕ → Prop) (i : ℕ) : Prop := I i ∧ ¬S i ∧ U i

variable {I S U : ℕ → Prop}

lemma preserves (hp : P ∈ slice n a b I S) (hq : Q ∈ slice n c d I U)
    (hsu : ∀ i ≤ n, I i → S i → U i) :
    swap n (barrier I S U) P Q ∈ slice n a b I S ∧
    swap n (barrier I S U) Q P ∈ slice n c d I U := by
  obtain ⟨hp',hs⟩ := mem_filter.mp hp
  obtain ⟨hq',hu⟩ := mem_filter.mp hq
  have hpw := mem_paths.mp hp'
  have hqw := mem_paths.mp hq'
  have hr : ∀ i ≤ n, I i →
      (0 < swap n (barrier I S U) P Q i ↔ S i) ∧
      (0 < swap n (barrier I S U) Q P i ↔ U i) := by
    intro i hi hi'
    have hs' := hs i hi hi'
    have hu' := hu i hi hi'
    by_cases hb : barrier I S U i
    · rw [fixed_barrier hb, fixed_barrier hb]
      exact ⟨hs',hu'⟩
    have heq : S i ↔ U i := ⟨hsu i hi hi', fun h => by
      by_contra h'
      exact hb ⟨hi',h',h⟩⟩
    unfold swap
    rw [cut_comm n (barrier I S U) Q P]
    split
    · exact ⟨hu'.trans heq.symm,hs'.trans heq⟩
    exact ⟨hs',hu'⟩
  exact ⟨mem_filter.mpr ⟨mem_paths.mpr (walk _ hpw hqw),fun i hi h => (hr i hi h).1⟩,
    mem_filter.mpr ⟨mem_paths.mpr (walk _ hqw hpw),fun i hi h => (hr i hi h).2⟩⟩

def exchange (n : ℕ) (D : ℕ → Prop) (z : Trace × Trace) : Trace × Trace :=
  (swap n D z.1 z.2,swap n D z.2 z.1)

theorem exchange_twice (n : ℕ) (D : ℕ → Prop) :
    Function.Involutive (exchange n D) := by
  rintro ⟨P,Q⟩
  simp only [exchange, involution]

/-- Uniform low path paired with the transformed high path gives a monotone coupling. -/
theorem exchange_order (hp : P ∈ slice n a b I S) (hq : Q ∈ slice n c d I U)
    (hstart : a ≤ c) (hend : b ≤ d) (hpar : (a-c)%2 = 0) :
    P ≤ (exchange n (barrier I S U) (P,Q)).2 := by
  obtain ⟨hp',hs⟩ := mem_filter.mp hp
  obtain ⟨hq',hu⟩ := mem_filter.mp hq
  apply dominates (mem_paths.mp hp') (mem_paths.mp hq') hstart hend hpar
  rintro i hi ⟨hI,hS,hU⟩
  have hlo := mt (hs i hi hI).mp hS
  have hhi := (hu i hi hI).mpr hU
  omega

/-- Conditional domination as an integer inequality, also valid for empty slices. -/
theorem ordered_counts (n : ℕ) (hstart : a ≤ c) (hend : b ≤ d) (hpar : (a-c)%2 = 0)
    (hsu : ∀ i ≤ n, I i → S i → U i) (χ : Trace → Prop)
    (hχ : ∀ P Q, P ≤ Q → χ P → χ Q) :
    ((slice n a b I S).filter χ).card * (slice n c d I U).card ≤
      (slice n a b I S).card * ((slice n c d I U).filter χ).card := by
  rw [← card_product, ← card_product]
  refine card_le_card_of_injOn (exchange n (barrier I S U)) ?_
    (exchange_twice n (barrier I S U)).injective.injOn
  rintro ⟨P,Q⟩ hz
  obtain ⟨hpχ,hq⟩ := mem_product.mp hz
  obtain ⟨hp,hχP⟩ := mem_filter.mp hpχ
  obtain ⟨hs,hu⟩ := preserves hp hq hsu
  exact mem_product.mpr ⟨hs,mem_filter.mpr
    ⟨hu,hχ _ _ (exchange_order hp hq hstart hend hpar) hχP⟩⟩

/-- The actual observation times and the prescribed positive coordinates. -/
def times (d m i : ℕ) : Prop := ∃ j < m, i = d+2*j+1
def positive (d : ℕ) (S : Block) (i : ℕ) : Prop := (i-d-1)/2 ∈ S

def stratum (n d m : ℕ) (a b : ℤ) (S : Block) :=
  (paths n a b).filter (fun P => obs d m P = S)

variable {d' m e : ℕ} {V W : Block}

@[simp] lemma mem_stratum :
    P ∈ stratum n d' m a b V ↔ Walk n a b P ∧ obs d' m P = V := by
  simp [stratum]

lemma stratum_as_slice (hn : n = d' + 2*m + e) (hv : V ⊆ range m) (a b : ℤ) :
    stratum n d' m a b V = slice n a b (times d' m) (positive d' V) := by
  ext P
  rw [mem_stratum, slice, mem_filter, mem_paths]
  refine and_congr_right' ?_
  constructor
  · rintro he i _ ⟨j,hj,rfl⟩
    have hj' : (d'+2*j+1-d'-1)/2 = j := by omega
    rw [positive,hj',←he,obs,mem_filter,mem_range]
    exact (and_iff_right hj).symm
  intro h
  ext j
  by_cases hj : j < m
  · have he := h (d'+2*j+1) (by omega) ⟨j,hj,rfl⟩
    have hj' : (d'+2*j+1-d'-1)/2 = j := by omega
    rw [positive,hj'] at he
    rw [obs,mem_filter,mem_range,and_iff_right hj]
    exact he
  have hv' : j ∉ V := fun h' => hj (mem_range.mp (hv h'))
  simp [obs,hj,hv']

theorem stratum_order (hn : n = d' + 2*m + e)
    (hvw : V ⊆ W) (hw : W ⊆ range m) (k l : ℕ)
    (χ : Trace → Prop) (hχ : ∀ P Q, P ≤ Q → χ P → χ Q) :
    ((stratum n d' m (-(d':ℤ)) (-(e:ℤ)) V).filter χ).card *
      (stratum n d' m (2*(k:ℤ)-d') (2*(l:ℤ)-e) W).card ≤
    (stratum n d' m (-(d':ℤ)) (-(e:ℤ)) V).card *
      ((stratum n d' m (2*(k:ℤ)-d') (2*(l:ℤ)-e) W).filter χ).card := by
  rw [stratum_as_slice hn (Subset.trans hvw hw),stratum_as_slice hn hw]
  exact ordered_counts n (by omega) (by omega) (by omega)
    (fun _ _ _ h => hvw h) χ hχ

#print axioms exchange_twice
#print axioms preserves
#print axioms exchange_order
#print axioms ordered_counts
#print axioms stratum_order

end Splice
end Mixed
