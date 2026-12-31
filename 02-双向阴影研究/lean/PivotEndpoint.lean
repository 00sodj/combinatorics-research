import PivotArith

/-! Swapping the initial pieces of a full path and an auxiliary prefix up to
their first meeting. This gives one-sided comparison without division by
the size of a possibly empty conditional class. -/

noncomputable section
open Finset Deep
open scoped Classical
namespace Mixed.Pivot

variable {n m t i : ℕ} {P Q : Trace} {a b c z h : ℤ}

def before (P Q : Trace) (i : ℕ) := ∀ j ≤ i, P j ≠ Q j
def piece (P Q : Trace) : Trace := fun i => if before P Q i then Q i else P i

lemma before_comm (P Q : Trace) (i : ℕ) : before P Q i ↔ before Q P i :=
  ⟨fun H j hj => (H j hj).symm, fun H j hj => (H j hj).symm⟩

lemma same (P Q : Trace) (i : ℕ) : piece P Q i = piece Q P i ↔ P i = Q i := by
  unfold piece
  rw [before_comm Q P]
  split <;> simp [eq_comm]

lemma before_after (P Q : Trace) (i : ℕ) :
    before (piece P Q) (piece Q P) i ↔ before P Q i := by
  simp only [before,ne_eq,same]

lemma twice (P Q : Trace) : piece (piece P Q) (piece Q P) = P := by
  funext i
  rw [piece,before_after]
  unfold piece
  rw [before_comm Q P]
  split <;> rfl

lemma after (he : P t = Q t) (hi : t ≤ i) : piece P Q i = P i :=
  ite_eq_right (fun H => H t hi he)

lemma piece_walk (hp : Walk n a b P) (hq : Walk m c z Q)
    (ht : t ≤ n) (ht' : t ≤ m) (he : P t = Q t) :
    Walk n c b (piece P Q) := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [piece]
    split
    · exact hq.1
    rename_i h
    have h0 : P 0 = Q 0 := by
      by_contra hh
      exact h (fun j hj => by rwa [show j = 0 by omega])
    exact h0.trans hq.1
  · rw [after he ht,hp.2.1]
  · intro j hj
    rw [after he (by omega : t ≤ j),hp.2.2.1 j hj]
  intro j hj
  by_cases H : before P Q j
  · have hlt : j < t := by
      by_contra! h
      exact H t h he
    have hs := hq.2.2.2 j (by omega)
    have e : piece P Q (j+1) = Q (j+1) := by
      rw [piece]
      split
      · rfl
      rename_i hn
      by_contra hne
      apply hn
      intro u hu
      by_cases h : u ≤ j
      · exact H u h
      rwa [show u = j+1 by omega]
    rw [e,piece,ite_eq_left H]
    exact hs
  have H' : ¬before P Q (j+1) := fun h => H (fun u hu => h u (by omega))
  simp only [piece,H,H',ite_false]
  exact hp.2.2.2 j hj

lemma before_order (hp : Walk n a b P) (hq : Walk m c z Q) (ha : a ≤ c)
    (hpar : (a-c)%2 = 0) (hi : i ≤ n) (hi' : i ≤ m) (h : before P Q i) :
    P i < Q i := by
  induction i with
  | zero =>
    have h1 := hp.1
    have h2 := hq.1
    have h3 := h 0 le_rfl
    omega
  | succ j ih =>
    have h1 := ih (by omega) (by omega) (fun u hu => h u (by omega))
    have h2 := hp.parity j (by omega)
    have h3 := hq.parity j (by omega)
    have h4 := hp.2.2.2 j (by omega)
    have h5 := hq.2.2.2 j (by omega)
    have h6 := h (j+1) le_rfl
    omega

def order (up : Bool) (x y : ℤ) : Prop := if up then x ≤ y else y ≤ x
def follows (up : Bool) (P Q : Trace) : Prop := ∀ i, order up (P i) (Q i)

lemma piece_order (hp : Walk n a b P) (hq : Walk t c h Q)
    (ht : t ≤ n) (he : P t = h) {up : Bool}
    (ha : order up a c) (hpar : (a-c)%2 = 0) :
    follows up P (piece P Q) := by
  intro i
  rw [piece]
  split
  · rename_i H
    have hi : i < t := by
      by_contra! h'
      exact H t h' (he.trans hq.2.1.symm)
    cases up
    · exact (before_order hq hp ha (by omega) hi.le (by omega)
        ((before_comm P Q i).mp H)).le
    exact (before_order hp hq ha hpar (by omega) hi.le H).le
  cases up <;> exact le_rfl

def size (n : ℕ) (a b : ℤ) (g : Trace → Prop) : ℝ := count (paths n a b) g
def ways (n : ℕ) (a b : ℤ) : ℝ := ((paths n a b).card:ℝ)
def Holds (n t : ℕ) (a b h : ℤ) (g : Trace → Prop) : Prop :=
  ∀ P, Walk n a b P → g P → P t = h
def StableFront (n t : ℕ) (up : Bool) (a b c : ℤ) (g : Trace → Prop) : Prop :=
  ∀ P Q, Walk n a b P → Walk n c b Q → follows up P Q →
    (∀ i, t ≤ i → Q i = P i) → g P → g Q

theorem compare_front {up : Bool} {g : Trace → Prop}
    (ht : t ≤ n) (ha : order up a c) (hpar : (a-c)%2 = 0)
    (hh : Holds n t a b h g) (hs : StableFront n t up a b c g) :
    size n a b g * ways t c h ≤ size n c b g * ways t a h := by
  unfold size count ways
  suffices H : ((paths n a b).filter g).card * (paths t c h).card ≤
      ((paths n c b).filter g).card * (paths t a h).card by exact_mod_cast H
  let map := fun p : Trace × Trace => (piece p.1 p.2,piece p.2 p.1)
  have hinv : Function.Involutive map := by
    rintro ⟨X,Y⟩
    simp only [map, twice]
  rw [← card_product,← card_product]
  refine card_le_card_of_injOn map ?_ hinv.injective.injOn
  rintro ⟨X,Y⟩ hy
  obtain ⟨hx,hy⟩ := mem_product.mp hy
  obtain ⟨hx,hg⟩ := mem_filter.mp hx
  have hp := mem_paths.mp hx
  have hq := mem_paths.mp hy
  have he := hh X hp hg
  have he' := he.trans hq.2.1.symm
  have hw := piece_walk hp hq ht le_rfl he'
  exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_paths.mpr hw,
    hs X _ hp hw (piece_order hp hq ht he ha hpar) (fun _ hi => after he' hi) hg⟩,
    mem_paths.mpr (piece_walk hq hp le_rfl ht he'.symm)⟩

def rev (n : ℕ) (P : Trace) (i : ℕ) : ℤ := if i ≤ n then P (n-i) else 0

lemma rev_walk (hp : Walk n a b P) : Walk n b a (rev n P) := by
  refine ⟨by simp [rev,hp.2.1],by simp [rev,hp.1],?_,?_⟩
  · intro i hi
    simp [rev,not_le.mpr hi]
  intro i hi
  have h := hp.2.2.2 (n-(i+1)) (by omega)
  rw [show n-(i+1)+1 = n-i by omega] at h
  simp only [rev,ite_eq_left hi.le,ite_eq_left (Nat.succ_le_of_lt hi)]
  omega

lemma rev_rev (hp : Walk n a b P) : rev n (rev n P) = P := by
  funext i
  by_cases hi : i ≤ n
  · simp only [rev,ite_eq_left hi,ite_eq_left (Nat.sub_le n i),Nat.sub_sub_self hi]
  simp only [rev,ite_eq_right hi,hp.2.2.1 i (by omega)]

lemma size_rev (n : ℕ) (a b : ℤ) (g : Trace → Prop) :
    size n a b g = size n b a (fun P => g (rev n P)) := by
  unfold size count
  apply congrArg (fun z : ℕ => (z:ℝ))
  apply card_bij' (fun P _ => rev n P) (fun P _ => rev n P)
  · intro P hp
    obtain ⟨hw,hg⟩ := mem_filter.mp hp
    have h := mem_paths.mp hw
    exact mem_filter.mpr ⟨mem_paths.mpr (rev_walk h),by rwa [rev_rev h]⟩
  · intro P hp
    obtain ⟨hw,hg⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_paths.mpr (rev_walk (mem_paths.mp hw)),hg⟩
  · intro P hp
    exact rev_rev (mem_paths.mp (mem_filter.mp hp).1)
  intro P hp
  exact rev_rev (mem_paths.mp (mem_filter.mp hp).1)

def StableBack (n t : ℕ) (up : Bool) (a b c : ℤ) (g : Trace → Prop) : Prop :=
  ∀ P Q, Walk n a b P → Walk n a c Q → follows up P Q →
    (∀ i, i ≤ n-t → Q i = P i) → g P → g Q

theorem compare_back {up : Bool} {g : Trace → Prop}
    (ht : t ≤ n) (hb : order up b c) (hpar : (b-c)%2 = 0)
    (hh : Holds n (n-t) a b h g) (hs : StableBack n t up a b c g) :
    size n a b g * ways t c h ≤ size n a c g * ways t b h := by
  rw [size_rev n a b g,size_rev n a c g]
  apply compare_front ht hb hpar
  · intro P hp hg
    have he := hh _ (rev_walk hp) hg
    unfold rev at he
    rwa [ite_eq_left (Nat.sub_le n t),Nat.sub_sub_self ht] at he
  intro P Q hp hq ho he hg
  refine hs _ _ (rev_walk hp) (rev_walk hq) ?_ ?_ hg
  · intro i
    by_cases hi : i ≤ n
    · simp only [rev,ite_eq_left hi]
      exact ho _
    simp only [rev,ite_eq_right hi]
    cases up <;> exact le_rfl
  intro i hi
  simp only [rev,ite_eq_left (show i ≤ n by omega)]
  exact he _ (by omega)

lemma ways_up (n a' : ℕ) (a b : ℤ) (he : a+2*(a':ℤ) = b+n) :
    ways n a b = bin n a' := by
  unfold ways bin
  apply congrArg (fun z : ℕ => (z:ℝ))
  have hc : (layer n a').card = n.choose a' := by simp [layer]
  rw [←hc]
  symm
  apply card_bij (fun A _ => path n a A)
  · intro A hA
    obtain ⟨ha,hc'⟩ := mem_layer.mp hA
    have hw := path_walk n a A
    have hend : path n a A n = b := by rw [path_end _ ha]; omega
    rw [hend] at hw
    exact mem_paths.mpr hw
  · intro A hA B hB h
    exact Deep.Translate.path_inj (mem_layer.mp hA).1 (mem_layer.mp hB).1 h
  intro P hp
  have hw := mem_paths.mp hp
  obtain ⟨A,hA,rfl⟩ := hw.repr
  have h1 := hw.2.1
  rw [path_end _ hA] at h1
  exact ⟨A,mem_layer.mpr ⟨hA,by omega⟩,rfl⟩

lemma ways_down (n a' : ℕ) (a b : ℤ) (he : b+2*(a':ℤ) = a+n) :
    ways n a b = bin n a' := by
  rw [← ways_up n a' b a he]
  unfold ways
  apply congrArg (fun z : ℕ => (z:ℝ))
  apply card_bij' (fun P _ => rev n P) (fun P _ => rev n P)
  · exact fun _ hp => mem_paths.mpr (rev_walk (mem_paths.mp hp))
  · exact fun _ hp => mem_paths.mpr (rev_walk (mem_paths.mp hp))
  · exact fun _ hp => rev_rev (mem_paths.mp hp)
  exact fun _ hp => rev_rev (mem_paths.mp hp)

def endpt (d k : ℕ) : ℤ := 2*(k:ℤ)-d

lemma ways_pos {d i q : ℕ} {h : ℤ} (he : h+2*(q:ℤ) = 2*(i:ℤ)+1) (k : ℕ) :
    ways (atTime d i) (endpt d k) h = bin (atTime d i) (q+k) :=
  ways_down _ _ _ _ (by unfold atTime endpt; omega)

/-- The event fixes both boundary heights, and is monotone in a given
direction whenever the middle segment is kept unchanged. -/
structure Local (n t u : ℕ) (h : ℤ) (up : Bool) (g : Trace → Prop) : Prop where
  span : t + u ≤ n
  heights : ∀ P, g P → P t = h ∧ P (n-u) = h
  stable : ∀ P Q, follows up P Q → (∀ i, t ≤ i → i ≤ n-u → Q i = P i) → g P → g Q

def num (n d e k l : ℕ) (g : Trace → Prop) : ℝ := size n (endpt d k) (endpt e l) g

lemma size_nn (n : ℕ) (a b : ℤ) (g : Trace → Prop) : 0 ≤ size n a b g := by
  unfold size count
  positivity

lemma num_nn (n d e k l : ℕ) (g : Trace → Prop) : 0 ≤ num n d e k l g :=
  size_nn ..

variable {d e r s p q : ℕ} {g : Trace → Prop} {up : Bool}

lemma Local.front (H : Local n (atTime d r) (atTime e s) h up g)
    (he : h+2*(p:ℤ) = 2*(r:ℤ)+1) {k k' : ℕ} (l : ℕ)
    (ho : order up (endpt d k) (endpt d k')) :
    num n d e k l g * bin (atTime d r) (p+k') ≤
      num n d e k' l g * bin (atTime d r) (p+k) := by
  have ht := H.span
  unfold num
  rw [← ways_pos he k',← ways_pos he k]
  refine compare_front (by omega) ho (by unfold endpt; omega) ?_ ?_
  · exact fun P _ hP => (H.heights P hP).1
  exact fun P Q _ _ hPQ heq => H.stable P Q hPQ (fun i hi _ => heq i hi)

lemma Local.back (H : Local n (atTime d r) (atTime e s) h up g)
    (he : h+2*(q:ℤ) = 2*(s:ℤ)+1) {l l' : ℕ} (k : ℕ)
    (ho : order up (endpt e l) (endpt e l')) :
    num n d e k l g * bin (atTime e s) (q+l') ≤
      num n d e k l' g * bin (atTime e s) (q+l) := by
  have ht := H.span
  unfold num
  rw [← ways_pos he l',← ways_pos he l]
  refine compare_back (by omega) ho (by unfold endpt; omega) ?_ ?_
  · exact fun P _ hP => (H.heights P hP).2
  exact fun P Q _ _ hPQ heq => H.stable P Q hPQ (fun i _ hi => heq i hi)

theorem gain_two (H : Local n (atTime d r) (atTime e s) h true g)
    (hp : p ≤ atTime d r) (hq : q ≤ atTime e s)
    (he : h+2*(p:ℤ) = 2*(r:ℤ)+1) (he' : h+2*(q:ℤ) = 2*(s:ℤ)+1) (k l : ℕ) :
    ratio (atTime d r) p k * ratio (atTime e s) q l * num n d e 0 0 g ≤ num n d e k l g := by
  have hf : ratio (atTime d r) p k * num n d e 0 0 g ≤ num n d e k 0 g := by
    rw [ratio,div_mul_eq_mul_div,mul_comm (bin _ _),div_le_iff₀ (bin_pos hp)]
    apply H.front he 0
    change endpt d 0 ≤ endpt d k
    unfold endpt
    omega
  have hb : ratio (atTime e s) q l * num n d e k 0 g ≤ num n d e k l g := by
    rw [ratio,div_mul_eq_mul_div,mul_comm (bin _ _),div_le_iff₀ (bin_pos hq)]
    apply H.back he' k
    change endpt e 0 ≤ endpt e l
    unfold endpt
    omega
  rw [mul_comm (ratio (atTime d r) p k),mul_assoc]
  exact le_trans (mul_le_mul_of_nonneg_left hf (ratio_nn ..)) hb

lemma loss_helper {x y : ℝ} {a b k : ℕ} (hb : b ≤ a)
    (h : x * bin a (b+0) ≤ y * bin a (b+k)) : x ≤ ratio a b k * y := by
  rw [ratio,div_mul_eq_mul_div,mul_comm (bin _ _),le_div_iff₀ (bin_pos hb)]
  exact h

set_option maxHeartbeats 600000 in
theorem loss_two (H : Local n (atTime d r) (atTime e s) (-1) false g)
    (k l : ℕ) : num n d e k l g ≤ V d r k * V e s l * num n d e 0 0 g := by
  have hp : r+1 ≤ atTime d r := by unfold atTime; omega
  have hq : s+1 ≤ atTime e s := by unfold atTime; omega
  have hf : num n d e k 0 g ≤ V d r k * num n d e 0 0 g := by
    have ho : order false (endpt d k) (endpt d 0) := by
      change endpt d 0 ≤ endpt d k
      unfold endpt
      omega
    have hz := H.front (p := r+1) (k:=k) (k':=0) (by omega) 0 ho
    exact loss_helper hp hz
  have hb : num n d e k l g ≤ V e s l * num n d e k 0 g := by
    have ho : order false (endpt e l) (endpt e 0) := by
      change endpt e 0 ≤ endpt e l
      unfold endpt
      omega
    have hz := H.back (q := s+1) (l:=l) (l':=0) (by omega) k ho
    exact loss_helper hq hz
  rw [mul_comm (V d r k),mul_assoc]
  exact le_trans hb (mul_le_mul_of_nonneg_left hf (V_nn ..))

#print axioms gain_two
#print axioms loss_two

end Mixed.Pivot
