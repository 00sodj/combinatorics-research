import TraceOpt

/-!
Closed deficit formula for a prescribed exception, and its sharp first threshold.
The part sizes are 2s+1, 2r+1 (the paper uses s+1 and r+1 for its parameters).
The depth d of an exception is one-based. Internal summation starts at i = 0.
-/

open Finset
open scoped Classical
noncomputable section
namespace TwoTraces
variable {α β : Type*} [Fintype α] [Fintype β]
variable {s r d : ℕ}

def halfSize (s r : ℕ) := (2*(s+r+1)).choose (s+r+1) / 2

def deficit (s r : ℕ) (F : Fam α β) := halfSize s r - F.card

def width (s i : ℕ) := (2*s+1).choose (s-i)

def cost (a b p q : ℕ) := p*b + q*a - 2*p*q

/-- Formula (7), with P_{i+1} = choose (s+d) (d-i-1), and likewise on the right. -/
def loss (s r d : ℕ) :=
  ∑ i ∈ range d, cost (width s i) (width r i)
    ((s+d).choose (d-i-1)) ((r+d).choose (d-i-1))

/-- Partitioning the full middle layer into complementary pairs also proves
that division by two is exact. -/
theorem full_count (h : Frame α β s r) :
    (2*(s+r+1)).choose (s+r+1) =
       2 * ∑ i ∈ range (min s r+1), width s i * width r i := by
  let F := lev (α ⊕ β) (s+r+1)
  have hf : Middle s r F := fun _ ha => mem_lev.mp ha
  have e : (2*(s+r+1)).choose (s+r+1) = F.card := by
    unfold F
    rw [card_lev, Fintype.card_sum,h.left,h.right]
    congr 1
    omega
  rw [e,total h hf,two_mul,← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  have hle := Nat.le_of_lt_succ (mem_range.mp hi)
  have lo : low F (s-i) (r-i) = lev α (s-i) ×ˢ lev β (r-i) := by
    apply filter_true_of_mem
    intro p hp
    exact mem_lev.mpr (pack_size h hle hp)
  have up : high F (s-i) (r-i) = lev α (s-i) ×ˢ lev β (r-i) := by
    apply filter_true_of_mem
    intro p hp
    exact mem_lev.mpr (opposite h (pack_size h hle hp))
  unfold amount width
  rw [lo,up,card_product,card_lev,card_lev,h.left,h.right]

lemma score_cost {a b p q : ℕ} (hp : p ≤ a) (hq : q ≤ b) :
    score a b p q + cost a b p q = a*b := by
  have h1 : 2*p*q ≤ p*b+q*a := by
    have e := Nat.mul_le_mul_left p hq
    have g := Nat.mul_le_mul_left q hp
    nlinarith
  have h2 : score a b p q + (p*b+q*a) = a*b + 2*p*q := by
    unfold score
    generalize ha : a-p = u
    generalize hb : b-q = v
    have e : a = p+u := by omega
    have g : b = q+v := by omega
    rw [e,g]
    ring
  unfold cost
  omega

lemma forced_upper (h : Fintype.card α = 2*s+1) (U : Finset α) (i : ℕ) :
    forced (2*s+1) U.card (s-i) ≤ width s i := by
  have hs : cone U (s-i) ⊆ lev α (s-i) := filter_subset _ _
  simpa only [card_cone, card_lev, h, width] using card_le_card hs

lemma forced_at {x i : ℕ} (e : x+d = s+1) (hi : i < d) :
    forced (2*s+1) x (s-i) = (s+d).choose (d-i-1) := by
  rw [forced,ite_eq_left (show x ≤ s-i by omega),
    show 2*s+1-x = s+d by omega, show s-i-x = d-i-1 by omega]

theorem best_plus_loss (h : Frame α β s r) {W : Member α β} (hd : d ≤ min s r)
    (hx : (X W).card+d = s+1) (hy : (Y W).card+d = r+1) :
    (best s r W).card + loss s r d = halfSize s r := by
  have eh : halfSize s r = ∑ i ∈ range (min s r+1), width s i * width r i := by
    rw [halfSize, full_count h]
    omega
  let fees := fun i => cost (width s i) (width r i)
    (forced (2*s+1) (X W).card (s-i)) (forced (2*r+1) (Y W).card (r-i))
  have e : loss s r d = ∑ i ∈ range (min s r+1), fees i := by
    calc
      _ = ∑ i ∈ range d, fees i := by
        unfold loss
        refine sum_congr rfl fun i hi => ?_
        dsimp only [fees]
        rw [forced_at hx (mem_range.mp hi),forced_at hy (mem_range.mp hi)]
      _ = _ := by
        apply sum_subset (range_mono (show d ≤ min s r+1 by omega))
        intro i hi ho
        have di : d ≤ i := by simpa using ho
        have x : ¬(X W).card ≤ s-i := by omega
        have y : ¬(Y W).card ≤ r-i := by omega
        simp [fees,cost,forced,x,y]
  rw [e,best_card h W,formula,eh,← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  exact score_cost (forced_upper h.left (X W) i) (forced_upper h.right (Y W) i)


/-- Exact deficit, admissible construction, and uniqueness for a prescribed W.
The conditions hx, hy encode that the exceptional member has depth d. -/
theorem exact_deficit (h : Frame α β s r) {W : Member α β}
    (hd : 1 ≤ d) (hm : d ≤ min s r) (hw : W.card = s+r+1)
    (hx : (X W).card+d = s+1) (hy : (Y W).card+d = r+1) :
    Middle s r (best s r W) ∧ Meets (best s r W) ∧ W ∈ best s r W ∧
    deficit s r (best s r W) = loss s r d ∧
    ∀ F : Fam α β, Middle s r F → Meets F → W ∈ F →
      loss s r d ≤ deficit s r F ∧
      (deficit s r F = loss s r d ↔ F = best s r W) := by
  have hx' : (X W).card ≤ s := by omega
  have e := best_plus_loss h hm hx hy
  refine ⟨best_middle _ _ _,best_meets h (by omega) (by omega),best_self hw hx',?_,?_⟩
  · unfold deficit
    omega
  · intro F mF hF hw'
    obtain ⟨w,g⟩ := optimal_unique h mF hF hw' hx'
    unfold deficit
    rw [←g]
    omega

def threshold (s r : ℕ) := (2*s+1).choose (s+1) + (2*r+1).choose (r+1) - 2

lemma width_zero (s : ℕ) : width s 0 = (2*s+1).choose (s+1) := by
  unfold width
  rw [Nat.sub_zero,← Nat.choose_symm (show s ≤ 2*s+1 by omega),
    show 2*s+1-s = s+1 by omega]

theorem loss_one (s r : ℕ) : loss s r 1 = threshold s r := by
  simp only [loss,sum_range_one,width_zero,cost,threshold,Nat.sub_zero,Nat.sub_self,
    Nat.choose_zero_right,one_mul,mul_one]
  rw [Nat.add_comm]


/-- Strict cap on the number of traces forced by a fixed exception.
The exceptional side has size s+1-d. -/
lemma fixed_cap {i : ℕ} (hi : i < d) (hd : d ≤ s) :
    2*(s+d).choose (d-i-1) < width s i := by
  let T := Fin (2*s+1)
  have hn : Fintype.card T = 2*s+1 := Fintype.card_fin _
  obtain ⟨U, _, _, hu⟩ := exists_subsuperset_card_eq
    (empty_subset (univ : Finset T)) (Nat.zero_le (s+1-d) : (∅ : Finset T).card ≤ s+1-d)
    (by rw [card_univ,hn]; omega)
  have non : 0 < U.card := by omega
  have cap := projection_cap (k:=s-i) (D:=cone U (s-i)) non (by omega) (by omega)
    (fun V hV => ⟨(mem_cone.mp hV).1,
      meet_same non (mem_cone.mp hV).2 (by exact Subset.rfl)⟩)
  rw [card_cone, card_lev, hn, forced_at (show U.card+d = s+1 by omega) hi, ← two_mul] at cap
  exact cap

lemma cost_mono {a b x y p q : ℕ} (hx : p ≤ x) (hy : q ≤ y)
    (ha : 2*x < a) (hb : 2*y < b) :
    cost a b p q ≤ cost a b x y := by
  have e := score_diff hx hy (show x+p < a by omega) (show y+q < b by omega)
  have t := score_cost (show x ≤ a by omega) (show y ≤ b by omega)
  have t' := score_cost (show p ≤ a by omega) (show q ≤ b by omega)
  omega

/-- Each further exceptional level strictly enlarges the minimum deficit. -/
theorem loss_step (hd : d+1 ≤ min s r) :
    loss s r d < loss s r (d+1) := by
  unfold loss
  rw [sum_range_succ]
  apply lt_of_le_of_lt
    (b := ∑ i ∈ range d, cost (width s i) (width r i)
      ((s+(d+1)).choose (d+1-i-1)) ((r+(d+1)).choose (d+1-i-1)))
  · refine sum_le_sum fun i hi => ?_
    have i' := mem_range.mp hi
    have step (a : ℕ) :
        (a+d).choose (d-i-1) ≤ (a+(d+1)).choose (d+1-i-1) := by
      rw [show d+1-i-1 = (d-i-1)+1 by omega, ← Nat.add_assoc,Nat.choose_succ_succ]
      omega
    exact cost_mono (step s) (step r) (fixed_cap (by omega) (by omega))
      (fixed_cap (by omega) (by omega))
  · have a := fixed_cap (s:=s) (d:=d+1) (i:=d) (by omega) (by omega)
    have b := fixed_cap (s:=r) (d:=d+1) (i:=d) (by omega) (by omega)
    have e : d+1-d-1 = 0 := by omega
    rw [e,Nat.choose_zero_right,mul_one] at a b
    simp only [e,Nat.choose_zero_right,cost,one_mul,mul_one]
    omega

theorem loss_lower (hd : 1 ≤ d) (hm : d ≤ min s r) :
    threshold s r + (d-1) ≤ loss s r d := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases he : d = 0
    · simp [he,loss_one]
    · have t := loss_step hm
      have g := ih (by omega) (by omega)
      omega


/-- The least price of any exception is the first-layer price. Equality
determines both its depth and the entire family. -/
theorem sharp_threshold (h : Frame α β s r) {F : Fam α β} {W : Member α β}
    (mF : Middle s r F) (hF : Meets F) (hw : W ∈ F) (hx : (X W).card ≤ s) :
    threshold s r ≤ deficit s r F ∧
      (deficit s r F = threshold s r ↔ (X W).card = s ∧ F = best s r W) := by
  have e := balance h (mF W hw)
  obtain ⟨x,hx',_⟩ := not_disjoint_iff.mp (hF W hw W hw).1
  obtain ⟨y,hy',_⟩ := not_disjoint_iff.mp (hF W hw W hw).2
  have xp : 0 < (X W).card := card_pos.mpr ⟨x,hx'⟩
  have yp : 0 < (Y W).card := card_pos.mpr ⟨y,hy'⟩
  let d := s+1-(X W).card
  have ex : (X W).card+d = s+1 := by dsimp [d]; omega
  have ey : (Y W).card+d = r+1 := by omega
  have hd : 1 ≤ d := by omega
  have hm : d ≤ min s r := by omega
  obtain ⟨_,_,_,_,bound⟩ := exact_deficit h hd hm (mF W hw) ex ey
  obtain ⟨low,uniq⟩ := bound F mF hF hw
  have b := loss_lower hd hm
  refine ⟨by omega, ?_⟩
  constructor
  · intro eq
    exact ⟨by omega,uniq.mp (by omega)⟩
  · rintro ⟨hx'',he⟩
    have ed : d = 1 := by omega
    rw [uniq.mpr he,ed,loss_one]

theorem below_threshold (h : Frame α β s r) {F : Fam α β} (mF : Middle s r F)
    (hF : Meets F) (hsmall : deficit s r F < threshold s r) :
    ∀ A ∈ F, s < (X A).card ∧ r < (Y A).card := by
  intro A ha
  have e := balance h (mF A ha)
  by_cases hx : (X A).card ≤ s
  · exact False.elim ((not_le_of_gt hsmall) (sharp_threshold h mF hF ha hx).1)
  · omega

/-- All permitted depths occur, and each exact lower bound is attained. -/
theorem depth_attained (h : Frame α β s r) (hd : 1 ≤ d) (hm : d ≤ min s r) :
    ∃ (F : Fam α β) (W : Member α β), Middle s r F ∧ Meets F ∧ W ∈ F ∧
      (X W).card+d = s+1 ∧ (Y W).card+d = r+1 ∧ deficit s r F = loss s r d := by
  obtain ⟨U,hU⟩ := card_pos.mp (show 0 < (lev α (s-(d-1))).card by
    rw [card_lev,h.left]; exact Nat.choose_pos (by omega))
  obtain ⟨V,hV⟩ := card_pos.mp (show 0 < (lev β (r-(d-1))).card by
    rw [card_lev,h.right]; exact Nat.choose_pos (by omega))
  let W := pack (U,V)
  have hw : W.card = s+r+1 :=
    pack_size h (i:=d-1) (by omega) (p:=(U,V)) (mem_product.mpr ⟨hU,hV⟩)
  have ex : (X W).card+d = s+1 := by
    rw [show W = pack (U,V) from rfl,X_pack]
    change U.card+d = _
    rw [mem_lev.mp hU]
    omega
  have ey : (Y W).card+d = r+1 := by
    rw [show W = pack (U,V) from rfl,Y_pack]
    change V.card+d = _
    rw [mem_lev.mp hV]
    omega
  obtain ⟨a,b,c,e,_⟩ := exact_deficit h hd hm hw ex ey
  exact ⟨best s r W,W,a,b,c,ex,ey,e⟩

theorem threshold_attained (h : Frame α β s r) (hs : 0 < s) (hr : 0 < r) :
    ∃ (F : Fam α β) (W : Member α β), Middle s r F ∧ Meets F ∧ W ∈ F ∧
      (X W).card = s ∧ (Y W).card = r ∧ deficit s r F = threshold s r := by
  obtain ⟨F,W,a,b,c,ex,ey,e⟩ := depth_attained h (d:=1) (by omega) (by omega)
  rw [loss_one] at e
  exact ⟨F,W,a,b,c,by omega,by omega,e⟩


def majorityFamily (α β : Type*) [Fintype α] [Fintype β] (s r : ℕ) : Fam α β :=
  (lev (α ⊕ β) (s+r+1)).filter fun A => s < (X A).card

/-- If one part is a singleton, intersection with oneself rules out exceptions. -/
theorem singleton_side (h : Frame α β s r) {F : Fam α β} (mF : Middle s r F)
    (hF : Meets F) (side : s = 0 ∨ r = 0) : F ⊆ majorityFamily α β s r := by
  intro W hw
  have e := balance h (mF W hw)
  obtain ⟨x,hx,_⟩ := not_disjoint_iff.mp (hF W hw W hw).1
  obtain ⟨y,hy,_⟩ := not_disjoint_iff.mp (hF W hw W hw).2
  have xp : 0 < (X W).card := card_pos.mpr ⟨x,hx⟩
  have yp : 0 < (Y W).card := card_pos.mpr ⟨y,hy⟩
  exact mem_filter.mpr ⟨mem_lev.mpr (mF W hw),by omega⟩

theorem majority_size (h : Frame α β s r) :
    Middle s r (majorityFamily α β s r) ∧ Meets (majorityFamily α β s r) ∧
    (majorityFamily α β s r).card = halfSize s r := by
  let H := majorityFamily α β s r
  have mH : Middle s r H := fun _ ha => mem_lev.mp (mem_filter.mp ha).1
  refine ⟨mH,?_,?_⟩
  · intro A ha B hb
    have e := balance h (mH A ha)
    have f := balance h (mH B hb)
    have x : s < (X A).card := (mem_filter.mp ha).2
    have y : s < (X B).card := (mem_filter.mp hb).2
    exact ⟨majority (by rw [h.left]; omega),majority (by rw [h.right]; omega)⟩
  · change H.card = _
    have eh : halfSize s r = ∑ i ∈ range (min s r+1), width s i * width r i := by
      rw [halfSize, full_count h]
      omega
    rw [total h mH,eh]
    refine sum_congr rfl fun i hi => ?_
    have hle := Nat.le_of_lt_succ (mem_range.mp hi)
    have lo : low H (s-i) (r-i) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hp',hp''⟩ := mem_filter.mp hp
      have c : s < (X (pack p)).card := (mem_filter.mp hp'').2
      rw [X_pack,mem_lev.mp (mem_product.mp hp').1] at c
      omega
    have up : high H (s-i) (r-i) = lev α (s-i) ×ˢ lev β (r-i) := by
      apply filter_true_of_mem
      intro p hp
      refine mem_filter.mpr ⟨mem_lev.mpr (opposite h (pack_size h hle hp)),?_⟩
      rw [X_compl,X_pack,card_compl,h.left,mem_lev.mp (mem_product.mp hp).1]
      omega
    unfold amount width
    rw [lo,up,card_empty,zero_add,card_product,card_lev,card_lev,h.left,h.right]

/-- Without any prescribed member the majority family is the unique optimum. -/
theorem majority_unique (h : Frame α β s r) {F : Fam α β} (mF : Middle s r F)
    (hF : Meets F) : F.card ≤ halfSize s r ∧
      (F.card = halfSize s r ↔ F = majorityFamily α β s r) := by
  have e := (majority_size h).2.2
  by_cases c : F.card < halfSize s r
  · exact ⟨c.le, fun he => False.elim (ne_of_lt c he), fun he => by rw [he,e]⟩
  have sub : F ⊆ majorityFamily α β s r := by
    by_cases side : s = 0 ∨ r = 0
    · exact singleton_side h mF hF side
    have pos := loss_step (s:=s) (r:=r) (d:=0) (by omega)
    rw [loss_one] at pos
    have small : deficit s r F < threshold s r := by unfold deficit; omega
    intro A ha
    exact mem_filter.mpr ⟨mem_lev.mpr (mF A ha),(below_threshold h mF hF small A ha).1⟩
  have eq := eq_of_subset_of_card_le sub (by omega)
  rw [eq,e]
  simp

/-- At the first threshold there is just one low member if there is any. -/
theorem unique_exception (h : Frame α β s r) {F : Fam α β} {W : Member α β}
    (mF : Middle s r F) (hF : Meets F) (hw : W ∈ F) (hx : (X W).card ≤ s)
    (eq : deficit s r F = threshold s r) :
    ∀ A ∈ F, (X A).card ≤ s → A = W := by
  obtain ⟨xw,f⟩ := (sharp_threshold h mF hF hw hx).2.mp eq
  intro A ha a
  have ea := balance h (mF A ha)
  have ew := balance h (mF W hw)
  rw [f] at ha
  have z := (mem_filter.mp ha).2
  rw [ite_eq_left a] at z
  have x := eq_of_subset_of_card_le z.1 (by omega)
  have y := eq_of_subset_of_card_le z.2 (by omega)
  calc
    A = pack (X A,Y A) := (pack_XY A).symm
    _ = pack (X W,Y W) := by rw [x,y]
    _ = W := pack_XY W

theorem numerical_example : halfSize 2 3 = 462 ∧ loss 2 3 1 = 43 ∧ loss 2 3 2 = 174 := by
  decide

#print axioms full_count
#print axioms best_plus_loss
#print axioms exact_deficit
#print axioms loss_one
#print axioms loss_step
#print axioms loss_lower
#print axioms sharp_threshold
#print axioms below_threshold
#print axioms depth_attained
#print axioms threshold_attained
#print axioms singleton_side
#print axioms majority_size
#print axioms majority_unique
#print axioms unique_exception
#print axioms numerical_example

end TwoTraces
