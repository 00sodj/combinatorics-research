import MixedSplice

/-!
A finite simultaneous coupling of all low sign classes with two arbitrary
nonpositive endpoints. The update and finite linear algebra come from
DeepShadows.lean sections 5–9 and 31–32. We adapt the single-site arguments
to signs at d+2*i+1, including the case of odd d. No probability limits.
-/

noncomputable section
open Finset Deep Deep.Heat Mixed.Splice
open scoped Classical
namespace Mixed.Low

variable {n d m e i : ℕ} {S : Block} {P Q : Trace} {j : ℕ × Bool} {u : Bool}

abbrev low (n d m e : ℕ) (S : Block) := stratum n d m (-(d:ℤ)) (-(e:ℤ)) S

lemma tick_obs (hp : Walk n (-(d:ℤ)) (-(e:ℤ)) P) :
    obs d m (tick n i u P) = obs d m P := by
  ext j
  simp only [obs,mem_filter]
  unfold tick
  split
  · rename_i h
    obtain ⟨hi,hin,he⟩ := h
    rw [he]
    have hpar := hp.parity i hin.le
    have hodd : P i % 2 ≠ 0 := by omega
    rw [turn_sign u (internal hp hi hin) hodd]
  · rfl

lemma tick_le {a b c z : ℤ} (hpar : (a-c)%2 = 0)
    (hp : Walk n a b P) (hq : Walk n c z Q) (h : P ≤ Q) :
    tick n i u P ≤ tick n i u Q := by
  intro t
  unfold tick
  split
  · rename_i H
    obtain ⟨hi,hin,-⟩ := H
    have hp' := hp.parity i hin.le
    have hq' := hq.parity i hin.le
    exact turn_mono u (internal hp hi hin) (internal hq hi hin)
      (h _) (h _) (h _) (by omega)
  exact h t

lemma start_bound {a b : ℤ} (hp : Walk n a b P) (hi : i ≤ n) : P i ≤ a + i := by
  induction i with
  | zero => simp [hp.1]
  | succ i ih =>
    have h1 := ih (by omega)
    have h2 := hp.2.2.2 i (by omega)
    omega

/-- A move across zero would change one of the prescribed signs. -/
lemma no_cross (hn : n = d + 2*m + e)
    (hp : Walk n (-(d:ℤ)) (-(e:ℤ)) P) (hq : Walk n (-(d:ℤ)) (-(e:ℤ)) Q)
    (hs : obs d m P = obs d m Q) (hi : i ≤ n) (h1 : P i + 1 = 0) (h2 : 0 < Q i) :
    False := by
  have hb := start_bound hq hi
  have ht := hq.finish i hi
  have hp' := hp.parity i hi
  let r := (i-d)/2
  have hr : r < m := by unfold r; omega
  have he : d+2*r+1 = i := by unfold r; omega
  have hv : r ∈ obs d m Q := mem_filter.mpr ⟨mem_range.mpr hr,by rwa [he]⟩
  rw [←hs] at hv
  have h := (mem_filter.mp hv).2
  rw [he] at h
  omega

lemma raise (hn : n = d + 2*m + e)
    (hp : Walk n (-(d:ℤ)) (-(e:ℤ)) P) (hq : Walk n (-(d:ℤ)) (-(e:ℤ)) Q)
    (hs : obs d m P = obs d m Q) (ex : ∃ j ≤ n, P j < Q j) :
    ∃ (i : ℕ) (u : Bool), 0 < i ∧ i < n ∧ tick n i u P ≠ P ∧
        gap n (tick n i u P) Q < gap n P Q := by
  let D := (range (n+1)).filter (fun j => P j < Q j)
  have ne : D.Nonempty := by
    obtain ⟨j,hj,hlt⟩ := ex
    exact ⟨j, mem_filter.mpr ⟨mem_range.mpr (by omega), hlt⟩⟩
  obtain ⟨i,hi,hm⟩ := D.exists_min_image P ne
  have hin : i ≤ n := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hi).1)
  have hlt := (mem_filter.mp hi).2
  have hi0 : 0 < i := by
    by_contra! h
    have e : i = 0 := by omega
    rw [e,hp.1,hq.1] at hlt
    omega
  have hi' : i < n := by
    by_contra! h
    have e : i = n := by omega
    rw [e,hp.2.1,hq.2.1] at hlt
    omega
  have least : ∀ j ≤ n, P j < Q j → P i ≤ P j := by
    intro j hj h
    exact hm j (mem_filter.mpr ⟨mem_range.mpr (by omega), h⟩)
  obtain ⟨pl,pr⟩ := internal hp hi0 hi'
  obtain ⟨ql,qr⟩ := internal hq hi0 hi'
  have vl : P (i-1) = P i + 1 := by
    by_contra h
    have hle := least (i-1) (by omega) (by omega)
    omega
  have vr : P (i+1) = P i + 1 := by
    by_contra h
    have hle := least (i+1) (by omega) (by omega)
    omega
  have ep := hp.parity i hin
  have eq := hq.parity i hin
  have hgap : P i + 2 ≤ Q i := by omega
  have hnz : P i + 1 ≠ 0 := by
    intro h
    exact no_cross hn hp hq hs hin h (by omega)
  let u := decide (0 < P i + 1)
  have up : tick n i u P i = P i + 2 := by
    rw [tick_here hi0 hi', vl, vr]
    by_cases h : 0 < P i + 1
    · simp [turn,u,h,hnz]
      omega
    · have hneg : P i+1 < 0 := by omega
      simp [turn,u,h,hneg,hnz]
      omega
  have lt : (tick n i u P i - Q i).natAbs < (P i - Q i).natAbs := by
    rw [up]
    omega
  refine ⟨i,u,hi0,hi',?_,?_⟩
  · intro H
    rw [H] at up
    omega
  · unfold gap
    refine sum_lt_sum ?_ ⟨i,mem_range.mpr (by omega),lt⟩
    intro j _
    by_cases e : j = i
    · subst j
      exact lt.le
    · rw [tick_ne e]

lemma closed (hn : n = d + 2*m + e)
    (hp : Walk n (-(d:ℤ)) (-(e:ℤ)) P) (hq : Walk n (-(d:ℤ)) (-(e:ℤ)) Q) (hs : obs d m P = obs d m Q)
    (W : Trace → Prop) (hw : W P)
    (step : ∀ X, Walk n (-(d:ℤ)) (-(e:ℤ)) X → obs d m X = obs d m P → W X →
        ∀ (i : ℕ) (u : Bool), 0 < i → i < n → W (tick n i u X)) :
    W Q := by
  suffices H : ∀ X Y : Trace, Walk n (-(d:ℤ)) (-(e:ℤ)) X → Walk n (-(d:ℤ)) (-(e:ℤ)) Y →
      obs d m X = obs d m P → obs d m Y = obs d m P → W X → W Y from
    H P Q hp hq rfl hs.symm hw
  intro X Y
  generalize hdis : gap n X Y = r
  induction r using Nat.strong_induction_on generalizing X Y with
  | ind r ih =>
    intro hx hy sx sy wx
    by_cases ex : ∃ j ≤ n, X j < Y j
    · obtain ⟨i,u,hi,hin,-,lt⟩ :=
        raise hn hx hy (sx.trans sy.symm) ex
      rw [hdis] at lt
      exact ih _ lt (tick n i u X) Y rfl (tick_walk hx) hy
        ((tick_obs hx).trans sx) sy (step X hx sx wx i u hi hin)
    by_cases ey : ∃ j ≤ n, Y j < X j
    · obtain ⟨i,u,hi,hin,ne,lt⟩ :=
        raise hn hy hx (sy.trans sx.symm) ey
      rw [gap_comm n (tick n i u Y) X, gap_comm n Y X, hdis] at lt
      have ht : Walk n (-(d:ℤ)) (-(e:ℤ)) (tick n i u Y) := tick_walk hy
      have st : obs d m (tick n i u Y) = obs d m P := (tick_obs hy).trans sy
      have wt := ih _ lt X (tick n i u Y) rfl hx ht sx st wx
      have wy := step _ ht st wt i (!u) hi hin
      rwa [tick_reverse hy ne] at wy
    have hxy : X = Y := by
      funext j
      by_cases hj : j ≤ n
      · have h₁ : ¬ X j < Y j := fun h => ex ⟨j,hj,h⟩
        have h₂ : ¬ Y j < X j := fun h => ey ⟨j,hj,h⟩
        omega
      · rw [hx.2.2.1 j (by omega), hy.2.2.1 j (by omega)]
    exact hxy ▸ wx


lemma step_low (hp : P ∈ low n d m e S) :
    step n j P ∈ low n d m e S := by
  obtain ⟨hw,hs⟩ := mem_stratum.mp hp
  exact mem_stratum.mpr ⟨tick_walk hw,(tick_obs hw).trans hs⟩

lemma partner_low {z : Trace × (ℕ × Bool)}
    (hz : z ∈ low n d m e S ×ˢ moves n) :
    partner n z ∈ low n d m e S ×ˢ moves n := by
  obtain ⟨hp,hj⟩ := mem_product.mp hz
  unfold partner
  split
  · exact hz
  · have hj' := mem_moves.mp hj
    exact mem_product.mpr ⟨step_low hp, mem_moves.mpr hj'⟩

lemma back_low {z : Trace × (ℕ × Bool)}
    (hz : z ∈ low n d m e S ×ˢ moves n) :
    partner n (partner n z) = z := by
  obtain ⟨P,i,u⟩ := z
  have hw := (mem_stratum.mp (mem_product.mp hz).1).1
  by_cases he : step n (i,u) P = P
  · simp [partner, he]
  have back : step n (i,!u) (step n (i,u) P) = P := tick_reverse hw he
  have hne : P ≠ step n (i,u) P := Ne.symm he
  simp [partner, he, hne, back]

lemma balanced (S : Block) (g : Trace → ℝ) :
    ∑ P ∈ low n d m e S, Sync.lap (moves n) (step n) g P = 0 := by
  unfold Sync.lap
  rw [← sum_product', sum_sub_distrib]
  apply sub_eq_zero.mpr
  symm
  refine sum_bij' (fun z _ => partner n z) (fun z _ => partner n z)
    (fun _ h => partner_low h) (fun _ h => partner_low h)
    (fun _ h => back_low h) (fun _ h => back_low h) ?_
  intro z _
  exact congrArg g (partner_first n z).symm


theorem kernel (hn : n = d + 2*m + e) (S : Block) :
    Sync.Kernel (low n d m e S) (moves n) (step n) := by
  refine ⟨fun _ h _ _ => step_low h, balanced S, ?_⟩
  intro P hp Q hq W wp closed
  obtain ⟨pw,ps⟩ := mem_stratum.mp hp
  obtain ⟨qw,qs⟩ := mem_stratum.mp hq
  apply Mixed.Low.closed hn pw qw (ps.trans qs.symm) W wp
  intro X xw xs wx i u hi hin
  exact closed X (mem_stratum.mpr ⟨xw,xs.trans ps⟩) wx (i,u)
    (mem_moves.mpr ⟨hi,hin⟩)

/-- Start at -d, rise to 0, visit the specified signs, then descend to -e. -/
def initialArray (n d m : ℕ) (S : Block) (i : ℕ) : ℤ :=
  if i < d then (i:ℤ)-d else Sync.zig (n-d) m S (i-d)

lemma initial_mem (hn : n = d + 2*m + e) (hs : S ⊆ range m) :
    initialArray n d m S ∈ low n d m e S := by
  have hz := (mem_fibre.mp (Sync.zig_mem (n := n-d) (by omega) hs)).1
  refine mem_stratum.mpr ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · by_cases hd : 0 < d
    · simp [initialArray,hd]
    have hd0 : d = 0 := by omega
    simp [initialArray,hd0,Sync.zig]
  · rw [initialArray,ite_eq_right (show ¬n < d by omega),hz.2.1]
    omega
  · intro i hi
    rw [initialArray,ite_eq_right (show ¬i < d by omega),hz.2.2.1 _ (by omega)]
  · intro i hi
    by_cases h : i < d
    · by_cases h' : i+1 < d
      · simp only [initialArray,h,h',ite_true]
        omega
      have he : i+1-d = 0 := by omega
      simp only [initialArray,h,h',ite_true,ite_false,he,hz.1]
      omega
    have he : i+1-d = (i-d)+1 := by omega
    have h' : ¬ i+1 < d := by omega
    simp only [initialArray,h,h',ite_false,he]
    exact hz.2.2.2 (i-d) (by omega)
  have hs' := (mem_fibre.mp (Sync.zig_mem (n := n-d) (by omega) hs)).2
  ext i
  have h := show i ∈ signs m (Sync.zig (n-d) m S) ↔ i ∈ S by rw [hs']
  have he : d+2*i+1-d = 2*i+1 := by omega
  rw [obs,mem_filter,mem_range,initialArray,
    ite_eq_right (show ¬d+2*i+1 < d by omega),he]
  rwa [mem_signs] at h

/-- A coherent array consists of *all* sign classes at once. -/
def Good (n d m e : ℕ) (x : Block → Trace) : Prop :=
  (∀ S ⊆ range m, x S ∈ low n d m e S) ∧
  (∀ S U : Block, S ⊆ U → U ⊆ range m → x S ≤ x U) ∧
  (∀ S ⊆ range m, x S ≤ -x (range m \ S))

lemma start (hn : n = d + 2*m + e) : Good n d m e (initialArray n d m) := by
  refine ⟨fun S hs => initial_mem hn hs,?_,?_⟩
  · intro S U h _ i
    unfold initialArray
    split
    · exact le_rfl
    exact Sync.zig_le h _
  intro S _ i
  simp only [initialArray,Pi.neg_apply]
  split
  · omega
  exact Sync.zig_opposite S _

lemma update {x : Block → Trace} (hx : Good n d m e x) (j : ℕ × Bool) :
    Good n d m e (fun S => step n j (x S)) := by
  have walk : ∀ S ⊆ range m, Walk n (-(d:ℤ)) (-(e:ℤ)) (x S) :=
    fun S hs => (mem_stratum.mp (hx.1 S hs)).1
  refine ⟨fun S hs => step_low (hx.1 S hs),?_,?_⟩
  · intro S U hsub hu
    exact tick_le (by omega)
      (walk S (Subset.trans hsub hu)) (walk U hu) (hx.2.1 S U hsub hu)
  intro S hs
  have hw := walk (range m \ S) sdiff_subset
  unfold step
  rw [← tick_neg hw]
  exact tick_le (by omega) (walk S hs) (Sync.neg_walk hw) (hx.2.2 S hs)

variable {x : Block → Trace}

lemma finite_configs (n d m e : ℕ) (A : Fam) (ha : A ⊆ (range m).powerset) :
    ∃ V : Finset (Block → Trace), ∀ x, Good n d m e x → Sync.canon A x ∈ V := by
  induction A using Finset.induction_on with
  | empty =>
    refine ⟨{fun _ => 0},fun x _ => mem_singleton.mpr ?_⟩
    funext S
    simp [Sync.canon]
  | @insert S A h ih =>
    obtain ⟨V,hV⟩ := ih (Subset.trans (subset_insert ..) ha)
    let U := low n d m e S
    let set := fun p : Trace × (Block → Trace) => fun B : Block =>
      if B=S then p.1 else p.2 B
    refine ⟨(U ×ˢ V).image set, ?_⟩
    intro x hx
    refine mem_image.mpr ⟨(x S,Sync.canon A x),mem_product.mpr
      ⟨hx.1 _ (mem_powerset.mp (ha (mem_insert_self ..))),hV x hx⟩,?_⟩
    funext B
    by_cases e : B=S
    · simp [set,Sync.canon,e]
    · simp [set,Sync.canon,e]

lemma canon_good (hx : Good n d m e x) : Good n d m e (Sync.canon (range m).powerset x) := by
  have eq (S : Block) (hs : S ⊆ range m) : Sync.canon (range m).powerset x S = x S :=
    ite_eq_left (mem_powerset.mpr hs)
  refine ⟨fun S hs => ?_,fun S U h hu => ?_,fun S hs => ?_⟩
  · rw [eq S hs]
    exact hx.1 _ hs
  · rw [eq S (h.trans hu),eq U hu]
    exact hx.2.1 _ _ h hu
  · rw [eq S hs,eq _ sdiff_subset]
    exact hx.2.2 _ hs

/-- A single finite distribution on coherent arrays, with the desired
uniform expectation on every coordinate for any given test. -/
theorem uniform_arrays (hn : n = d + 2*m + e) :
    ∃ U : Finset (Block → Trace), ∃ w : (Block → Trace) → ℝ,
      (∀ x ∈ U, Good n d m e x) ∧ (∀ x ∈ U, 0 ≤ w x) ∧ (∑ x ∈ U, w x) = 1 ∧
      ∀ (χ : Trace → Prop) (S : Block), S ⊆ range m →
      (low n d m e S).card * (∑ x ∈ U, w x * if χ (x S) then (1:ℝ) else 0) =
      count (low n d m e S) χ := by
  let A := (range m).powerset
  obtain ⟨V,hV⟩ := finite_configs n d m e A (Subset.refl _)
  let E := V.filter (Good n d m e)
  have hE (x) (hx : Good n d m e x) : Sync.canon A x ∈ E :=
    mem_filter.mpr ⟨hV x hx,canon_good hx⟩
  let T := fun j : ℕ × Bool => fun x : Block → Trace => Sync.canon A (fun S => step n j (x S))
  have hc : Sync.Closed (moves n) T E := by
    intro x hx j _
    exact hE _ (update (mem_filter.mp hx).2 j)
  obtain ⟨U,hu,w,hw,h1,hstat⟩ := Sync.stationary ⟨_,hE _ (start hn)⟩ hc
  have good : ∀ x ∈ U, Good n d m e x := fun x hx => (mem_filter.mp (hu hx)).2
  refine ⟨U,w,good,hw,h1,?_⟩
  intro χ S hs
  let F : Trace → ℝ := fun p => if χ p then 1 else 0
  obtain ⟨g,hg⟩ := Sync.poisson (kernel hn S) F
  have he := hstat (fun x => g (x S))
  have ht : ∀ x ∈ U, Sync.lap (moves n) T (fun x => g (x S)) x =
      (low n d m e S).card * F (x S) - count (low n d m e S) χ := by
    intro x hx
    have hm : S ∈ A := mem_powerset.mpr hs
    have hb := hg (x S) ((good x hx).1 S hs)
    rw [show (∑ z ∈ low n d m e S,F z) = count _ χ from Deep.Heat.sum_count _ χ] at hb
    simpa only [Sync.lap,T,Sync.canon,ite_eq_left hm] using hb
  have heq : ∀ x ∈ U, w x * Sync.lap (moves n) T (fun x => g (x S)) x =
      (low n d m e S).card * (w x * F (x S)) - w x * count (low n d m e S) χ := by
    intro x hx
    rw [ht x hx]
    ring
  rw [sum_congr (s₁:=U) rfl heq,sum_sub_distrib,←mul_sum,←sum_mul,h1,one_mul] at he
  exact sub_eq_zero.mp he

#print axioms kernel
#print axioms initial_mem
#print axioms update
#print axioms uniform_arrays

end Mixed.Low
