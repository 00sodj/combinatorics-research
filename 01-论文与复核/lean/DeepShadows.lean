/-
Deep shadows of uniform intersecting families, including all finite parameters.
The statements and proof in this file have no project-local dependencies.
Lean 4.36.0 + mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
Ground set: range n. For the notation of Li and Wu (arXiv:2612.34910v1)
put R = r+1, and take the index j here to be one less than the
one-based index in the accompanying note.

Main results in namespace Deep:
* weighted_dominance         arbitrary nonnegative sums of gains
* exact_shadow_maximum       maximum over all families vs majorities
* explicit_shadow_maximum    maximum given by finite binomial sums
* all_extremizers            equality classification for n > 2R and k >= 2
* price_maximum               arbitrary nonnegative shadow costs
* price_opt_iff               all maximizers for positive size reward
* price_nonpos_iff            classification for nonpositive size reward
* simultaneous_shadows       one distribution for all depths and size
The explicit formula uses ordinary integer subtraction, with no truncation.
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/- ===== 01. Common ===== -/

/-
Finite intersecting shadows. Common definitions.
Ground set = {0,...,n-1}; sign index i refers to time 2*i+1.
A path is made into an ordinary function by extending it by zero after n.
-/

noncomputable section
open Finset
open scoped Classical
namespace Deep

abbrev Block := Finset ℕ
abbrev Fam := Finset Block
abbrev Trace := ℕ → ℤ

def layer (n r : ℕ) : Fam := powersetCard r (range n)
def shad (n b : ℕ) (F : Fam) : Fam :=
  (layer n b).filter (fun A => ∃ B ∈ F, A ⊆ B)
def Inter (F : Fam) : Prop := ∀ A ∈ F, ∀ B ∈ F, ¬ Disjoint A B
def pref (A : Block) (i : ℕ) : ℕ := (A ∩ range i).card
def Shifted (n r : ℕ) (F : Fam) : Prop :=
  ∀ A ∈ F, ∀ B ∈ layer n r, (∀ i ≤ n, pref A i ≤ pref B i) → B ∈ F

def majority (n R j : ℕ) : Fam :=
  (layer n R).filter (fun A => j < pref A (2*j+1))

def Walk (n : ℕ) (a b : ℤ) (P : Trace) : Prop :=
  P 0 = a ∧ P n = b ∧ (∀ i > n, P i = 0) ∧
    ∀ i < n, P (i+1) = P i + 1 ∨ P (i+1) = P i - 1

def path (n : ℕ) (a : ℤ) (A : Block) : Trace :=
  fun i => if i ≤ n then a + 2 * (pref A i : ℤ) - (i:ℤ) else 0

def signs (R : ℕ) (P : Trace) : Block :=
  (range R).filter (fun i => 0 < P (2*i+1))

def paths (n : ℕ) (a b : ℤ) : Finset Trace :=
  ((range n).powerset.image (path n a)).filter (fun P => P n = b)

def count (s : Finset Trace) (f : Trace → Prop) : ℝ :=
  ((s.filter f).card : ℝ)

def MonInt (R : ℕ) (f : Block → Prop) : Prop :=
  (∀ S U : Block, S ⊆ U → U ⊆ range R → f S → f U) ∧
  (∀ S U : Block, S ⊆ range R → U ⊆ range R → Disjoint S U → f S → ¬ f U)

@[simp] lemma mem_layer {n r : ℕ} {A : Block} :
    A ∈ layer n r ↔ A ⊆ range n ∧ A.card = r := by
  simp [layer]

@[simp] lemma mem_shad {n b : ℕ} {F : Fam} {A : Block} :
    A ∈ shad n b F ↔ A ∈ layer n b ∧ ∃ B ∈ F, A ⊆ B := by
  exact mem_filter

@[simp] lemma mem_signs {R i : ℕ} {P : Trace} :
    i ∈ signs R P ↔ i < R ∧ 0 < P (2*i+1) := by
  simp [signs]

lemma signs_sub (R : ℕ) (P : Trace) : signs R P ⊆ range R := filter_subset _ _

lemma pref_succ (A : Block) (i : ℕ) :
    pref A (i+1) = pref A i + if i ∈ A then 1 else 0 := by
  unfold pref
  rw [range_add_one]
  by_cases h : i ∈ A
  · rw [inter_insert_of_mem h, card_insert_of_notMem (by simp), ite_eq_left h]
  · simp [inter_insert_of_notMem h, h]

lemma path_step (n : ℕ) (a : ℤ) (A : Block) (i : ℕ) (hi : i < n) :
    path n a A (i+1) = path n a A i + if i ∈ A then 1 else -1 := by
  simp only [path,ite_eq_left hi.le, pref_succ, ite_eq_left (Nat.succ_le_of_lt hi)]
  split <;> omega

lemma path_start (n : ℕ) (a : ℤ) (A : Block) : path n a A 0 = a := by
  simp [path,pref]

lemma path_end {n : ℕ} {A : Block} (a : ℤ) (h : A ⊆ range n) :
    path n a A n = a + 2 * (A.card:ℤ) - (n:ℤ) := by
  simp [path,pref, inter_eq_left.mpr h]

lemma path_walk (n : ℕ) (a : ℤ) (A : Block) :
    Walk n a (path n a A n) (path n a A) := by
  refine ⟨path_start .., rfl, fun i hi => ?_, fun i hi => ?_⟩
  · simp [path, not_le.mpr hi]
  · rw [path_step n a A i hi]
    split <;> omega

lemma Walk.repr {n : ℕ} {a b : ℤ} {P : Trace} (h : Walk n a b P) :
    ∃ A ⊆ range n, path n a A = P := by
  let A := (range n).filter (fun i => P (i+1) = P i + 1)
  refine ⟨A, filter_subset _ _, ?_⟩
  funext i
  by_cases hi : i ≤ n
  · induction i with
    | zero => rw [path_start, h.1]
    | succ i ih =>
      have hi' : i < n := hi
      rw [path_step n a A i hi',ih hi'.le]
      simp only [A,mem_filter,mem_range,hi',true_and]
      have step := h.2.2.2 i hi'
      split <;> omega
  · rw [h.2.2.1 i (by omega)]
    simp [path,hi]

@[simp] lemma mem_paths {n : ℕ} {a b : ℤ} {P : Trace} :
    P ∈ paths n a b ↔ Walk n a b P := by
  constructor
  · intro h
    obtain ⟨he,hb⟩ := mem_filter.mp h
    obtain ⟨A,_,rfl⟩ := mem_image.mp he
    exact hb ▸ path_walk n a A
  · intro h
    obtain ⟨A,hA,e⟩ := h.repr
    exact mem_filter.mpr ⟨mem_image.mpr ⟨A,mem_powerset.mpr hA,e⟩,h.2.1⟩

lemma Walk.parity {n : ℕ} {a b : ℤ} {P : Trace} (h : Walk n a b P)
    (i : ℕ) (hi : i ≤ n) : (P i + (i:ℤ) - a) % 2 = 0 := by
  obtain ⟨A,_,rfl⟩ := h.repr
  simp only [path, ite_eq_left hi]
  omega

lemma Walk.finish {n : ℕ} {a b : ℤ} {P : Trace} (h : Walk n a b P)
    (i : ℕ) (hi : i ≤ n) : P i ≤ b + (n:ℤ) - (i:ℤ) := by
  obtain ⟨A,hA,rfl⟩ := h.repr
  have ha := h.2.1
  rw [path_end a hA] at ha
  have h' : pref A i ≤ A.card := card_le_card inter_subset_left
  simp only [path, ite_eq_left hi]
  omega

end Deep
end

/- ===== 02. Shift ===== -/

noncomputable section
open Finset
open scoped Classical
namespace Deep

namespace Shift

/- Replace b by a. Membership and inversion below are used on every rank,
including rank zero in the shadow. -/
def replacePt (a b : ℕ) (X : Block) : Block := insert a (X.erase b)

variable {a b n R k : ℕ} {X Y : Block} {F : Fam}

lemma mem_replace {i : ℕ} :
    i ∈ replacePt a b X ↔ i = a ∨ i ≠ b ∧ i ∈ X := by
  simp only [replacePt, mem_insert, mem_erase]

lemma mem_new (a b : ℕ) (X : Block) : a ∈ replacePt a b X :=
  mem_replace.mpr (.inl rfl)

lemma removed (hab : a ≠ b) (X : Block) : b ∉ replacePt a b X := by
  intro hb
  rcases mem_replace.mp hb with e | ⟨e,_⟩
  · exact hab e.symm
  · exact e rfl

lemma replace_mono (a b : ℕ) (h : X ⊆ Y) : replacePt a b X ⊆ replacePt a b Y := by
  intro x hx
  rcases mem_replace.mp hx with e | ⟨hne, hX⟩
  · exact mem_replace.mpr (.inl e)
  · exact mem_replace.mpr (.inr ⟨hne, h hX⟩)

lemma replace_back (ha : a ∉ X) (hb : b ∈ X) :
    replacePt b a (replacePt a b X) = X := by
  have h : a ∉ X.erase b := notMem_mono (erase_subset b X) ha
  unfold replacePt
  rw [erase_insert h, insert_erase hb]

lemma replace_card (ha : a ∉ X) (hb : b ∈ X) :
    (replacePt a b X).card = X.card := by
  unfold replacePt
  rw [card_insert_of_notMem (notMem_mono (erase_subset b X) ha), card_erase_add_one hb]

lemma replace_layer (hX : X ∈ layer n R) (ha : a ∉ X) (hb : b ∈ X)
    (han : a < n) : replacePt a b X ∈ layer n R := by
  obtain ⟨hsub, hc⟩ := mem_layer.mp hX
  refine mem_layer.mpr ⟨?_, (replace_card ha hb).trans hc⟩
  intro x hx
  rcases mem_replace.mp hx with rfl | ⟨_,h⟩
  · exact mem_range.mpr han
  · exact hsub h

def weight (X : Block) : ℕ := ∑ i ∈ X, i

lemma replace_lt (hab : a < b) (ha : a ∉ X) (hb : b ∈ X) :
    weight (replacePt a b X) < weight X := by
  unfold weight replacePt
  rw [sum_insert (notMem_mono (erase_subset b X) ha)]
  exact (Nat.add_lt_add_right hab _).trans_eq (add_sum_erase X (fun i => i) hb)

/- The conditional move is injective on the old family. The same definition
will be used independently on the original family and on its shadow. -/
def Moves (a b : ℕ) (F : Fam) (X : Block) : Prop :=
  b ∈ X ∧ a ∉ X ∧ replacePt a b X ∉ F

def move (a b : ℕ) (F : Fam) (X : Block) : Block :=
  if Moves a b F X then replacePt a b X else X

def shift (a b : ℕ) (F : Fam) : Fam := F.image (move a b F)

lemma moving (h : Moves a b F X) : move a b F X = replacePt a b X :=
  ite_eq_left h

lemma fixed (h : ¬ Moves a b F X) : move a b F X = X :=
  ite_eq_right h

lemma injective (a b : ℕ) (F : Fam) : Set.InjOn (move a b F) (↑F : Set Block) := by
  intro X hX Y hY he
  change X ∈ F at hX
  change Y ∈ F at hY
  by_cases hx : Moves a b F X
  · rw [moving hx] at he
    by_cases hy : Moves a b F Y
    · rw [moving hy] at he
      exact (replace_back hx.2.1 hx.1).symm.trans
        ((congrArg (replacePt b a) he).trans (replace_back hy.2.1 hy.1))
    · rw [fixed hy] at he
      exact False.elim (hx.2.2 (he.symm ▸ hY))
  · rw [fixed hx] at he
    by_cases hy : Moves a b F Y
    · rw [moving hy] at he
      exact False.elim (hy.2.2 (he ▸ hX))
    · rw [fixed hy] at he
      exact he

lemma size_shift (a b : ℕ) (F : Fam) : (shift a b F).card = F.card :=
  card_image_of_injOn (injective a b F)

lemma layer_shift (hF : F ⊆ layer n R) (hab : a < b) :
    shift a b F ⊆ layer n R := by
  intro Y hY
  obtain ⟨X, hX, rfl⟩ := mem_image.mp hY
  by_cases hm : Moves a b F X
  · rw [moving hm]
    exact replace_layer (hF hX) hm.2.1 hm.1
      (hab.trans (mem_range.mp ((mem_layer.mp (hF hX)).1 hm.1)))
  · rw [fixed hm]
    exact hF hX

def totalWeight (F : Fam) : ℕ := ∑ X ∈ F, weight X

lemma less_weight (hab : a < b) (hX : X ∈ F) (hm : Moves a b F X) :
    totalWeight (shift a b F) < totalWeight F := by
  unfold totalWeight shift
  rw [sum_image (injective a b F)]
  refine sum_lt_sum (fun Y _ => ?_) ⟨X, hX, ?_⟩
  · by_cases hy : Moves a b F Y
    · rw [moving hy]
      exact (replace_lt hab hy.2.1 hy.1).le
    · rw [fixed hy]
  · rw [moving hm]
    exact replace_lt hab hm.2.1 hm.1

/- If the image of X misses an unchanged Y, then X missed the mate of Y
before shifting. In the case b ∉ Y the old X and Y already missed. -/
lemma mixed (hi : Inter F) (hX : X ∈ F) (hY : Y ∈ F)
    (hx : Moves a b F X) (hy : ¬ Moves a b F Y) :
    ¬ Disjoint (replacePt a b X) Y := by
  intro h
  have hay : a ∉ Y := disjoint_left.mp h (mem_new a b X)
  have hby : b ∈ Y := by
    by_contra hby
    apply hi X hX Y hY
    refine disjoint_left.mpr ?_
    intro x hx' hy'
    have hxb : x ≠ b := by
      intro e
      exact hby (e ▸ hy')
    exact disjoint_left.mp h (mem_replace.mpr (.inr ⟨hxb, hx'⟩)) hy'
  have hrep : replacePt a b Y ∈ F := by
    by_contra bad
    exact hy ⟨hby, hay, bad⟩
  apply hi X hX _ hrep
  refine disjoint_left.mpr ?_
  intro x hx' hy'
  rcases mem_replace.mp hy' with rfl | ⟨hxb, hxy⟩
  · exact hx.2.1 hx'
  · exact disjoint_left.mp h (mem_replace.mpr (.inr ⟨hxb, hx'⟩)) hxy

lemma inter_shift (a b : ℕ) (hi : Inter F) : Inter (shift a b F) := by
  intro A hA B hB
  obtain ⟨X, hX, rfl⟩ := mem_image.mp hA
  obtain ⟨Y, hY, rfl⟩ := mem_image.mp hB
  by_cases hx : Moves a b F X
  · rw [moving hx]
    by_cases hy : Moves a b F Y
    · rw [moving hy]
      exact fun h => disjoint_left.mp h (mem_new a b X) (mem_new a b Y)
    · rw [fixed hy]
      exact mixed hi hX hY hx hy
  · rw [fixed hx]
    by_cases hy : Moves a b F Y
    · rw [moving hy]
      exact fun h => mixed hi hY hX hy hx h.symm
    · rw [fixed hy]
      exact hi X hX Y hY

lemma stays (hX : X ∈ F) (hm : ¬ Moves a b F X) : X ∈ shift a b F :=
  mem_image.mpr ⟨X, hX, fixed hm⟩

lemma enters (hX : X ∈ F) (ha : a ∉ X) (hb : b ∈ X) :
    replacePt a b X ∈ shift a b F := by
  by_cases h : replacePt a b X ∈ F
  · exact stays h (fun hm => hm.2.1 (mem_new a b X))
  · exact mem_image.mpr ⟨X, hX, moving ⟨hb, ha, h⟩⟩

/- A lower set of an unchanged member cannot be removed from the shadow.
Its mate, if needed, lies under the same member or under that member's mate. -/
lemma sub_fixed (hX : X ∈ F) (hx : ¬ Moves a b F X) (hY : Y ∈ layer n k)
    (hsub : Y ⊆ X) (han : a < n) :
    Y ∈ shift a b (shad n k F) := by
  refine stays (mem_shad.mpr ⟨hY, X, hX, hsub⟩) ?_
  intro hm
  apply hm.2.2
  refine mem_shad.mpr ⟨replace_layer hY hm.2.1 hm.1 han, ?_⟩
  by_cases ha : a ∈ X
  · refine ⟨X, hX, ?_⟩
    intro z hz
    rcases mem_replace.mp hz with rfl | ⟨_,h⟩
    · exact ha
    · exact hsub h
  · have h : replacePt a b X ∈ F := by
      by_contra bad
      exact hx ⟨hsub hm.1, ha, bad⟩
    exact ⟨_, h, replace_mono a b hsub⟩

/- For a subset of a moved member, reverse the move on the lower set
exactly when the newly inserted point occurs in it. -/
lemma sub_moving (hX : X ∈ F) (hx : Moves a b F X) (hY : Y ∈ layer n k)
    (hsub : Y ⊆ replacePt a b X) (hab : a < b) (hbn : b < n) :
    Y ∈ shift a b (shad n k F) := by
  have hby : b ∉ Y := notMem_mono hsub (removed hab.ne X)
  by_cases hay : a ∈ Y
  · have hZ : replacePt b a Y ∈ shad n k F := by
      refine mem_shad.mpr ⟨replace_layer hY hby hay hbn, X, hX, ?_⟩
      have h := replace_mono b a hsub
      rwa [replace_back hx.2.1 hx.1] at h
    have h := enters hZ (removed hab.ne.symm Y) (mem_new b a Y)
    rwa [replace_back hby hay] at h
  · refine stays (mem_shad.mpr ⟨hY, X, hX, ?_⟩) (fun hm => hby hm.1)
    intro z hz
    rcases mem_replace.mp (hsub hz) with rfl | ⟨_,h⟩
    · exact False.elim (hay hz)
    · exact h

lemma shadow_shift (a b : ℕ) (hab : a < b) (hbn : b < n) :
    shad n k (shift a b F) ⊆ shift a b (shad n k F) := by
  intro Y hY
  obtain ⟨hy, Z, hZ, hsub⟩ := mem_shad.mp hY
  obtain ⟨X, hX, rfl⟩ := mem_image.mp hZ
  by_cases hx : Moves a b F X
  · rw [moving hx] at hsub
    exact sub_moving hX hx hy hsub hab hbn
  · rw [fixed hx] at hsub
    exact sub_fixed hX hx hy hsub (hab.trans hbn)

lemma shadow_card (a b : ℕ) (hab : a < b) (hbn : b < n) :
    (shad n k (shift a b F)).card ≤ (shad n k F).card :=
  (card_le_card (shadow_shift a b hab hbn)).trans_eq (size_shift a b _)

/- The first point b of X \ Y must have a replacement a < b in Y \ X.
Before b, X is already contained in Y. After b the prefix counts are
unchanged by the replacement. -/
lemma next_move (hX : X ∈ layer n R) (hY : Y ∈ layer n R)
    (hdom : ∀ i ≤ n, pref X i ≤ pref Y i) (hne : X ≠ Y) :
    ∃ a b, a < b ∧ b ∈ X ∧ a ∉ X ∧
      ∀ i ≤ n, pref (replacePt a b X) i ≤ pref Y i := by
  obtain ⟨hx, cx⟩ := mem_layer.mp hX
  obtain ⟨_, cy⟩ := mem_layer.mp hY
  have hnon : (X \ Y).Nonempty := by
    apply sdiff_nonempty.mpr
    intro h
    exact hne (eq_of_subset_of_card_le h (by omega))
  let b := (X \ Y).min' hnon
  have hb : b ∈ X ∧ b ∉ Y := mem_sdiff.mp (min'_mem _ hnon)
  have hbn : b < n := mem_range.mp (hx hb.1)
  have hlt : pref X b < pref Y b := by
    have h := hdom (b+1) hbn
    rw [pref_succ, pref_succ, ite_eq_left hb.1, ite_eq_right hb.2] at h
    omega
  have hnon' : ((Y ∩ range b) \ X).Nonempty := by
    apply sdiff_nonempty.mpr
    intro h
    have inc : Y ∩ range b ⊆ X ∩ range b := by
      intro x hx'
      exact mem_inter.mpr ⟨h hx', (mem_inter.mp hx').2⟩
    exact hlt.not_ge (card_le_card inc)
  obtain ⟨a, ha⟩ := hnon'
  obtain ⟨hay, hax⟩ := mem_sdiff.mp ha
  obtain ⟨hay', hab'⟩ := mem_inter.mp hay
  have hab : a < b := mem_range.mp hab'
  refine ⟨a, b, hab, hb.1, hax, ?_⟩
  intro i hi
  by_cases hbi : b < i
  · have hai : a ∈ range i := mem_range.mpr (hab.trans hbi)
    have hbx : b ∈ X ∩ range i := mem_inter.mpr ⟨hb.1, mem_range.mpr hbi⟩
    have hax' : a ∉ X ∩ range i := notMem_mono inter_subset_left hax
    have he : pref (replacePt a b X) i = pref X i := by
      unfold pref
      rw [replacePt, insert_inter_of_mem hai, erase_inter]
      exact replace_card hax' hbx
    exact he.trans_le (hdom i hi)
  · apply card_le_card
    intro x hx'
    obtain ⟨hrep, hxi⟩ := mem_inter.mp hx'
    refine mem_inter.mpr ⟨?_, hxi⟩
    rcases mem_replace.mp hrep with rfl | ⟨_,hxX⟩
    · exact hay'
    · by_contra hxY
      have hbx : b ≤ x := min'_le _ _ (mem_sdiff.mpr ⟨hxX, hxY⟩)
      exact hbi (hbx.trans_lt (mem_range.mp hxi))

def Stable (F : Fam) : Prop :=
  ∀ X ∈ F, ∀ a b, a < b → b ∈ X → a ∉ X → replacePt a b X ∈ F

lemma prefix_closed (hF : F ⊆ layer n R) (hs : Stable F) : Shifted n R F := by
  intro A hA Y hY hdom
  let T := F.filter (fun X => ∀ i ≤ n, pref X i ≤ pref Y i)
  have hT : T.Nonempty := ⟨A, mem_filter.mpr ⟨hA, hdom⟩⟩
  obtain ⟨X, hX, hm⟩ := exists_min_image T weight hT
  obtain ⟨hx, hxdom⟩ := mem_filter.mp hX
  by_cases he : X = Y
  · exact he ▸ hx
  obtain ⟨a, b, hab, hb, ha, hnew⟩ := next_move (hF hx) hY hxdom he
  have hrep : replacePt a b X ∈ T :=
    mem_filter.mpr ⟨hs X hx a b hab hb ha, hnew⟩
  exact False.elim ((replace_lt hab ha hb).not_ge (hm _ hrep))

end Shift

/-- Left shift a uniform intersecting family without increasing any
lower shadow. Choose a family minimizing total label sum under
these constraints. Any allowed move would strictly decrease that sum. -/
theorem shift_family_all {n R : ℕ} (F : Fam) (hF : F ⊆ layer n R) (hi : Inter F) :
    ∃ G : Fam, G ⊆ layer n R ∧ G.card = F.card ∧ Inter G ∧ Shifted n R G ∧
      ∀ b, (shad n b G).card ≤ (shad n b F).card := by
  let T := (layer n R).powerset.filter (fun G =>
    G.card = F.card ∧ Inter G ∧ ∀ b, (shad n b G).card ≤ (shad n b F).card)
  have hT : T.Nonempty :=
    ⟨F, mem_filter.mpr ⟨mem_powerset.mpr hF, rfl, hi, fun _ => le_rfl⟩⟩
  obtain ⟨G, hG, hm⟩ := exists_min_image T Shift.totalWeight hT
  obtain ⟨hsub, hcard, hinter, hshadow⟩ := mem_filter.mp hG
  have hGL : G ⊆ layer n R := mem_powerset.mp hsub
  refine ⟨G, hGL, hcard, hinter, Shift.prefix_closed hGL ?_, hshadow⟩
  intro X hX a c hac hc ha
  by_contra hbad
  have hcn : c < n := mem_range.mp ((mem_layer.mp (hGL hX)).1 hc)
  have hnew : Shift.shift a c G ∈ T := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (Shift.layer_shift hGL hac),
      (Shift.size_shift a c G).trans hcard, Shift.inter_shift a c hinter, ?_⟩
    exact fun b => (Shift.shadow_card a c hac hcn).trans (hshadow b)
  exact (Shift.less_weight hac hX ⟨hc, ha, hbad⟩).not_ge (hm _ hnew)

theorem shift_family {n R b : ℕ} (F : Fam) (hF : F ⊆ layer n R) (hi : Inter F) :
    ∃ G : Fam, G ⊆ layer n R ∧ G.card = F.card ∧ Inter G ∧ Shifted n R G ∧
      (shad n b G).card ≤ (shad n b F).card := by
  obtain ⟨G, hG, hcard, hint, hshift, hsh⟩ := shift_family_all F hF hi
  exact ⟨G, hG, hcard, hint, hshift, hsh b⟩

end Deep
end

/- ===== 03. Translate ===== -/

/-
The path representation of a shifted intersecting family and all its lower
shadows. Initial segments of a finite set are constructed by cutting at a
prefix with the requested number of points.
-/

noncomputable section
open Finset
open scoped Classical
namespace Deep

def accepts (n : ℕ) (F : Fam) (P : Trace) : Prop :=
  ∃ A ∈ F, path n 0 A ≤ P

lemma accepts_mono {n : ℕ} {F : Fam} {P Q : Trace} (hle : P ≤ Q) :
    accepts n F P → accepts n F Q := by
  rintro ⟨A,hA,h⟩
  exact ⟨A,hA,le_trans h hle⟩

namespace Translate

variable {n R k i j : ℕ} {A B C : Block} {F : Fam}

lemma pref_full (hA : A ⊆ range n) : pref A n = A.card := by
  rw [pref,inter_eq_left.mpr hA]

lemma pref_size (A : Block) (i : ℕ) : pref A i ≤ A.card :=
  card_le_card inter_subset_left

lemma pref_time (A : Block) (i : ℕ) : pref A i ≤ i := by
  have h : pref A i ≤ (range i).card := card_le_card inter_subset_right
  simpa using h

lemma pref_inc (A : Block) (hij : i ≤ j) : pref A i ≤ pref A j := by
  apply card_le_card
  intro x hx
  obtain ⟨h1,h2⟩ := mem_inter.mp hx
  exact mem_inter.mpr ⟨h1,range_mono hij h2⟩

lemma pref_cut (A : Block) (h : k ≤ pref A n) :
    ∃ q ≤ n, pref A q = k := by
  induction n with
  | zero =>
    have h0 : pref A 0 = 0 := by simp [pref]
    exact ⟨0,le_rfl,by omega⟩
  | succ n ih =>
    by_cases he : k ≤ pref A n
    · obtain ⟨q,hq,hk⟩ := ih he
      exact ⟨q,by omega,hk⟩
    refine ⟨n+1,le_rfl,?_⟩
    have hs := pref_succ A n
    split at hs <;> omega

lemma initial (hA : A ⊆ range n) (h : k ≤ A.card) :
    ∃ X ⊆ A, X.card = k ∧ ∀ i, pref X i = min (pref A i) k := by
  obtain ⟨q,_,hq⟩ := pref_cut A (show k ≤ pref A n by rwa [pref_full hA])
  refine ⟨A ∩ range q, inter_subset_left, hq, ?_⟩
  intro i
  by_cases hi : i ≤ q
  · have h1 := pref_inc A hi
    rw [min_eq_left (le_trans h1 hq.le)]
    simp only [pref, inter_assoc, inter_eq_right.mpr (range_mono hi)]
  have h1 : q ≤ i := by omega
  have h2 := pref_inc A h1
  have h3 : A ∩ range q ⊆ range i := Subset.trans inter_subset_right (range_mono h1)
  rw [min_eq_right (le_trans hq.ge h2), pref_full h3]
  exact hq

lemma pref_complement (A : Block) (hi : i ≤ n) :
    pref (range n \ A) i + pref A i = i := by
  induction i with
  | zero => simp [pref]
  | succ i ih =>
    have h := ih (by omega)
    rw [pref_succ, pref_succ A]
    simp only [mem_sdiff,mem_range,show i < n by omega, true_and]
    by_cases he : i ∈ A <;> simp only [he,not_true_eq_false,not_false_eq_true,
      ite_true,ite_false] <;> omega

lemma pref_union (hd : Disjoint A B) (i : ℕ) :
    pref (A ∪ B) i = pref A i + pref B i := by
  induction i with
  | zero => simp [pref]
  | succ i ih =>
    rw [pref_succ, pref_succ A, pref_succ B]
    by_cases ha : i ∈ A
    · have hb := disjoint_left.mp hd ha
      simp only [mem_union,ha,hb,true_or,ite_true,ite_false]
      omega
    · simp only [mem_union,ha,false_or,ite_false]
      omega

lemma pref_gap (h : B ⊆ A) (i : ℕ) :
    pref A i ≤ pref B i + (A.card - B.card) := by
  have hd : Disjoint B (A \ B) := by
    exact disjoint_left.mpr (fun _ hb hc => (mem_sdiff.mp hc).2 hb)
  have hu := pref_union hd i
  rw [union_sdiff_of_subset h] at hu
  have hh := pref_size (A \ B) i
  rw [card_sdiff_of_subset h] at hh
  omega

/-- Add the first k missing points. -/
lemma complete (hB : B ⊆ range n) (hb : B.card = R-k) (hk : k ≤ R)
    (hn : R ≤ n) :
    ∃ U ∈ layer n R, B ⊆ U ∧ ∀ i ≤ n, pref U i = min i (pref B i+k) := by
  have hc : range n \ B ⊆ range n := sdiff_subset
  have hcard : k ≤ (range n \ B).card := by
    rw [card_sdiff_of_subset hB,card_range]
    omega
  obtain ⟨X,hX,hx,hh⟩ := initial hc hcard
  have hd : Disjoint B X :=
    disjoint_left.mpr (fun _ hb h => (mem_sdiff.mp (hX h)).2 hb)
  refine ⟨B ∪ X,mem_layer.mpr ⟨union_subset hB (Subset.trans hX hc),?_⟩,
    subset_union_left,?_⟩
  · rw [card_union_of_disjoint hd]
    omega
  · intro i hi
    rw [pref_union hd,hh]
    have h := pref_complement B hi
    omega

lemma path_le (A B : Block) :
    path n 0 A ≤ path n (2*(k:ℤ)) B ↔
      ∀ i ≤ n, pref A i ≤ pref B i + k := by
  constructor
  · intro h i hi
    have hh := h i
    simp only [path,ite_eq_left hi] at hh
    omega
  · intro h i
    by_cases hi : i ≤ n
    · have hh := h i hi
      simp only [path,ite_eq_left hi]
      omega
    simp [path,hi]

lemma path_inj {a : ℤ} (hA : A ⊆ range n) (hB : B ⊆ range n)
    (h : path n a A = path n a B) : A = B := by
  ext i
  by_cases hi : i < n
  · have h1 := path_step n a A i hi
    have h2 := path_step n a B i hi
    rw [h] at h1
    by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;>
      simp only [ha,hb,ite_true,ite_false] at h1 h2 ⊢ <;> omega
  · have ha : i ∉ A := fun h => hi (mem_range.mp (hA h))
    have hb : i ∉ B := fun h => hi (mem_range.mp (hB h))
    simp [ha,hb]


lemma layer_count (hk : k ≤ R) (hF : F ⊆ layer n (R-k)) (g : Trace → Prop)
    (hg : ∀ B ∈ layer n (R-k), B ∈ F ↔ g (path n (2*(k:ℤ)) B)) :
    count (paths n (2*(k:ℤ)) (2*(R:ℤ)-n)) g = (F.card:ℝ) := by
  unfold count
  apply congrArg (fun m : ℕ => (m:ℝ))
  symm
  apply card_bij (fun A _ => path n (2*(k:ℤ)) A)
  · intro A hA
    have hl := hF hA
    obtain ⟨ha,he⟩ := mem_layer.mp hl
    refine mem_filter.mpr ⟨mem_paths.mpr ?_,(hg A hl).mp hA⟩
    have hw := path_walk n (2*(k:ℤ)) A
    have hend : path n (2*(k:ℤ)) A n = 2*(R:ℤ)-n := by
      rw [path_end _ ha]
      omega
    rwa [hend] at hw
  · intro A hA B hB h
    exact path_inj (mem_layer.mp (hF hA)).1 (mem_layer.mp (hF hB)).1 h
  · intro P hp
    obtain ⟨hw,hgP⟩ := mem_filter.mp hp
    have hw' := mem_paths.mp hw
    obtain ⟨B,hB,e⟩ := hw'.repr
    have hcard : B.card = R-k := by
      have he := path_end (2*(k:ℤ)) hB
      rw [e,hw'.2.1] at he
      omega
    refine ⟨B,(hg B (mem_layer.mpr ⟨hB,hcard⟩)).mpr ?_,e⟩
    rwa [e]

lemma accepts_original (hs : Shifted n R F) (hB : B ∈ layer n R) :
    B ∈ F ↔ accepts n F (path n 0 B) := by
  constructor
  · intro hb
    exact ⟨B,hb,le_rfl⟩
  · rintro ⟨A,ha,hl⟩
    refine hs A ha B hB ?_
    intro i hi
    have h := hl i
    simp only [path,ite_eq_left hi] at h
    omega

lemma accepts_shadow (hF : F ⊆ layer n R) (hs : Shifted n R F)
    (hn : R ≤ n) (hk : k ≤ R) (hB : B ∈ layer n (R-k)) :
    B ∈ shad n (R-k) F ↔ accepts n F (path n (2*(k:ℤ)) B) := by
  obtain ⟨hb,hbc⟩ := mem_layer.mp hB
  constructor
  · intro h
    obtain ⟨_,A,hA,hBA⟩ := mem_shad.mp h
    have hac := (mem_layer.mp (hF hA)).2
    refine ⟨A,hA,(path_le A B).mpr ?_⟩
    intro i _
    have := pref_gap hBA i
    omega
  · rintro ⟨A,hA,hl⟩
    obtain ⟨U,hU,hBU,hu⟩ := complete hb hbc hk hn
    refine mem_shad.mpr ⟨hB,U,hs A hA U hU ?_,hBU⟩
    intro i hi
    rw [hu i hi]
    exact le_min (pref_time A i) ((path_le A B).mp hl i hi)

end Translate

open Translate in
theorem accepts_opp {n R : ℕ} {F : Fam} (hF : F ⊆ layer n R) (hi : Inter F)
    (hs : Shifted n R F) {P Q : Trace} (_hp : Walk n 0 (2*(R:ℤ)-n) P)
    (_hq : Walk n 0 (2*(R:ℤ)-n) Q) (hle : P ≤ -Q) :
    accepts n F P → ¬ accepts n F Q := by
  rintro ⟨A,ha,hA⟩ ⟨B,hb,hB⟩
  obtain ⟨han,hac⟩ := mem_layer.mp (hF ha)
  have hall : ∀ i ≤ n, pref A i ≤ pref (range n \ B) i := by
    intro i h
    have h1 := hA i
    have h2 := hB i
    have h3 : P i ≤ -Q i := hle i
    have h4 := pref_complement B h
    simp only [path,ite_eq_left h] at h1 h2
    omega
  have hC : range n \ B ⊆ range n := sdiff_subset
  have hsize : R ≤ (range n \ B).card := by
    have h := hall n le_rfl
    rwa [pref_full han,hac,pref_full hC] at h
  obtain ⟨X,hX,hx,hpref⟩ := initial hC hsize
  have hxF : X ∈ F := by
    refine hs A ha X (mem_layer.mpr ⟨Subset.trans hX hC,hx⟩) ?_
    intro i h
    rw [hpref]
    exact le_min (hall i h) (le_trans (pref_size _ _) hac.le)
  exact hi X hxF B hb (disjoint_left.mpr (fun _ x b => (mem_sdiff.mp (hX x)).2 b))

open Translate in
theorem count_accepts {n R k : ℕ} {F : Fam} (hn : 2*R ≤ n) (hk : k ≤ R)
    (hF : F ⊆ layer n R) (hs : Shifted n R F) :
    count (paths n 0 (2*(R:ℤ)-n)) (accepts n F) = F.card ∧
    count (paths n (2*(k:ℤ)) (2*(R:ℤ)-n)) (accepts n F) = (shad n (R-k) F).card := by
  constructor
  · have hg : ∀ B ∈ layer n (R-0), B ∈ F ↔ accepts n F (path n (2*((0:ℕ):ℤ)) B) := by
      intro B hB
      simpa using accepts_original hs hB
    simpa using layer_count (Nat.zero_le R) hF (accepts n F) hg
  · have hsub : shad n (R-k) F ⊆ layer n (R-k) := filter_subset _ _
    refine layer_count hk hsub (accepts n F) ?_
    exact fun _ hb => accepts_shadow hF hs (by omega) hk hb

end Deep
end

/- ===== 04. Majority ===== -/

noncomputable section
open Finset
open scoped Classical
namespace Deep

/-- Strict majority on a block of 2j+1 points is intersecting. Its definition
by a single prefix count makes the family left shifted. -/
theorem majority_good {n R j : ℕ} (hn : 2*R ≤ n) (hj : j < R) :
    majority n R j ⊆ layer n R ∧ Inter (majority n R j) ∧
      Shifted n R (majority n R j) := by
  refine ⟨filter_subset _ _, ?_, ?_⟩
  · intro A hA B hB hab
    let L := range (2*j+1)
    have ha : j < (A ∩ L).card := (mem_filter.mp hA).2
    have hb : j < (B ∩ L).card := (mem_filter.mp hB).2
    have hd : Disjoint (A ∩ L) (B ∩ L) :=
      hab.mono inter_subset_left inter_subset_left
    have inc : (A ∩ L) ∪ (B ∩ L) ⊆ L :=
      union_subset inter_subset_right inter_subset_right
    have hc := card_le_card inc
    rw [card_union_of_disjoint hd, show L.card = 2*j+1 from card_range _] at hc
    omega
  · intro A hA B hB hdom
    exact mem_filter.mpr ⟨hB,
      ((mem_filter.mp hA).2).trans_le (hdom (2*j+1) (by omega))⟩

namespace Maj

variable {n R k j : ℕ} {A B : Block}

/-- The layer at depth k with the block threshold lowered by k. -/
def level (n R k j : ℕ) : Fam :=
  (layer n (R-k)).filter (fun X => j < k + pref X (2*j+1))

lemma at_zero (n R j : ℕ) : level n R 0 j = majority n R j := by
  simp [level, majority]

lemma small_prefix (i : ℕ) (hab : A ⊆ B) :
    pref B i ≤ pref A i + (B.card - A.card) := by
  have h : B ∩ range i ⊆ (A ∩ range i) ∪ (B \ A) := by
    intro x hx
    obtain ⟨hB, hi⟩ := mem_inter.mp hx
    by_cases hA : x ∈ A
    · exact mem_union.mpr (.inl (mem_inter.mpr ⟨hA, hi⟩))
    · exact mem_union.mpr (.inr (mem_sdiff.mpr ⟨hB, hA⟩))
  have hle := (card_le_card h).trans (card_union_le _ _)
  rwa [card_sdiff_of_subset hab] at hle

/-- Fill exactly the missing votes inside the block, then extend to the
desired size using arbitrary ground-set points. -/
lemma shadow_level (hn : 2*R ≤ n) (hj : j < R) (hk : k ≤ R) :
    shad n (R-k) (majority n R j) = level n R k j := by
  ext A
  rw [mem_shad, level, mem_filter]
  constructor
  · rintro ⟨hA, B, hB, hab⟩
    obtain ⟨hb, hmaj⟩ := mem_filter.mp hB
    have ca := (mem_layer.mp hA).2
    have cb := (mem_layer.mp hb).2
    have hle := small_prefix (2*j+1) hab
    exact ⟨hA, by omega⟩
  · rintro ⟨hA, hw⟩
    obtain ⟨hs, hc⟩ := mem_layer.mp hA
    let L := range (2*j+1)
    have hr : L ⊆ range n := range_mono (by omega : 2*j+1 ≤ n)
    have ht : j < k + (A ∩ L).card := hw
    have hneed : j+1-(A ∩ L).card ≤ (L \ A).card := by
      have h := card_sdiff_add_card_inter L A
      rw [inter_comm L A, show L.card = 2*j+1 from card_range _] at h
      omega
    obtain ⟨E, hE, ce⟩ := exists_subset_card_eq hneed
    have he : E ⊆ L := fun _ hx => (mem_sdiff.mp (hE hx)).1
    have hd : Disjoint E (A ∩ L) := by
      refine disjoint_left.mpr ?_
      intro x hx h
      exact (mem_sdiff.mp (hE hx)).2 (mem_inter.mp h).1
    have hle : (A ∪ E).card ≤ R := by
      have h := card_union_le A E
      omega
    obtain ⟨B, hsub, hb, cb⟩ := exists_subsuperset_card_eq
      (union_subset hs (he.trans hr)) hle (by rw [card_range]; omega)
    have hab : A ⊆ B := subset_union_left.trans hsub
    have hmaj : E ∪ (A ∩ L) ⊆ B ∩ L := by
      refine union_subset ?_ (inter_subset_inter_right hab)
      intro x hx
      exact mem_inter.mpr ⟨hsub (mem_union.mpr (.inr hx)), he hx⟩
    have h := card_le_card hmaj
    rw [card_union_of_disjoint hd] at h
    have hw' : j < (B ∩ L).card := by omega
    exact ⟨hA, B, mem_filter.mpr ⟨mem_layer.mpr ⟨hb, cb⟩, hw'⟩, hab⟩

/- A path records the original set in its increments, including the last
increment at n. Only sets contained in the ground set are used. -/
lemma path_injective {a : ℤ} (hA : A ⊆ range n) (hB : B ⊆ range n)
    (he : path n a A = path n a B) : A = B := by
  ext i
  by_cases hi : i < n
  · have h := path_step n a A i hi
    rw [he] at h
    have h' := path_step n a B i hi
    by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;>
      simp only [ha, hb, ite_true, ite_false] at h h' ⊢ <;> omega
  · exact ⟨fun h => False.elim (hi (mem_range.mp (hA h))),
           fun h => False.elim (hi (mem_range.mp (hB h)))⟩

lemma positive (hn : 2*R ≤ n) (hj : j < R) (A : Block) (k : ℕ) :
    0 < path n (2*(k:ℤ)) A (2*j+1) ↔ j < k + pref A (2*j+1) := by
  have h : 2*j+1 ≤ n := by omega
  simp only [path, ite_eq_left h]
  omega

lemma image_level (hn : 2*R ≤ n) (hj : j < R) (hk : k ≤ R) :
    ((paths n (2*(k:ℤ)) (2*(R:ℤ)-n)).filter (fun P => 0 < P (2*j+1))) =
      (level n R k j).image (path n (2*(k:ℤ))) := by
  ext P
  rw [mem_filter, mem_paths, mem_image]
  constructor
  · rintro ⟨hp, hpos⟩
    obtain ⟨A, hs, rfl⟩ := hp.repr
    have h := hp.2.1
    rw [path_end _ hs] at h
    have hc : A.card = R-k := by omega
    exact ⟨A, mem_filter.mpr ⟨mem_layer.mpr ⟨hs, hc⟩,
      (positive hn hj A k).mp hpos⟩, rfl⟩
  · rintro ⟨A, hA, rfl⟩
    obtain ⟨hL, hpos⟩ := mem_filter.mp hA
    obtain ⟨hs, hc⟩ := mem_layer.mp hL
    have hw := path_walk n (2*(k:ℤ)) A
    have he : path n (2*(k:ℤ)) A n = 2*(R:ℤ)-n := by
      rw [path_end _ hs]
      omega
    rw [he] at hw
    exact ⟨hw, (positive hn hj A k).mpr hpos⟩

lemma count_level (hn : 2*R ≤ n) (hj : j < R) (hk : k ≤ R) :
    count (paths n (2*(k:ℤ)) (2*(R:ℤ)-n)) (fun P => 0 < P (2*j+1)) =
      (level n R k j).card := by
  have hinj : Set.InjOn (path n (2*(k:ℤ))) (↑(level n R k j) : Set Block) := by
    intro X hX Y hY e
    change X ∈ level n R k j at hX
    change Y ∈ level n R k j at hY
    exact path_injective (mem_layer.mp (mem_filter.mp hX).1).1
      (mem_layer.mp (mem_filter.mp hY).1).1 e
  have he := congrArg Finset.card (image_level hn hj hk)
  rw [card_image_of_injOn hinj] at he
  unfold count
  apply congrArg (fun x : ℕ => (x:ℝ))
  refine Eq.trans ?_ he
  apply congrArg Finset.card
  ext P
  simp only [mem_filter]

end Maj

theorem count_majority {n R k j : ℕ} (hn : 2*R ≤ n) (hj : j < R) (hk : k ≤ R) :
    count (paths n 0 (2*(R:ℤ)-n)) (fun P => 0 < P (2*j+1)) =
      (majority n R j).card ∧
    count (paths n (2*(k:ℤ)) (2*(R:ℤ)-n)) (fun P => 0 < P (2*j+1)) =
      (shad n (R-k) (majority n R j)).card := by
  constructor
  · simpa only [Nat.cast_zero, mul_zero, Maj.at_zero] using
      Maj.count_level hn hj (Nat.zero_le R)
  · rw [Maj.shadow_level hn hj hk]
    exact Maj.count_level hn hj hk

end Deep
end

/- ===== 05. Heat ===== -/

/-
Single-site updates of a nearest-neighbour path.
All arguments concerning the randomness of the updates are separate.
-/

noncomputable section
open Finset
open scoped Classical
namespace Deep

namespace Heat

/-- With equal nonzero neighbours, one bit picks one of two possible
heights. The bit is reversed on the negative side. At a zero common
neighbour a move would switch the prescribed odd-time sign. -/
def turn (u : Bool) (l p r : ℤ) : ℤ :=
  if l = r ∧ l ≠ 0 then
    if (if u then 0 < l else l < 0) then l + 1 else l - 1
  else p

def adjacent (l p r : ℤ) : Prop :=
  (p = l+1 ∨ p = l-1) ∧ (r = p+1 ∨ r = p-1)

variable {n i : ℕ} {a b l p r : ℤ} {P : Trace}

lemma internal (hp : Walk n a b P) (hi : 0 < i) (hin : i < n) :
    adjacent (P (i-1)) (P i) (P (i+1)) := by
  have hl := hp.2.2.2 (i-1) (by omega)
  rw [Nat.sub_add_cancel hi] at hl
  exact ⟨hl, hp.2.2.2 i hin⟩

lemma turn_adj (u : Bool) (h : adjacent l p r) :
    adjacent l (turn u l p r) r := by
  unfold adjacent at *
  unfold turn
  split_ifs <;> omega

lemma turn_sign (u : Bool) (h : adjacent l p r) (ho : p % 2 ≠ 0) :
    0 < turn u l p r ↔ 0 < p := by
  unfold adjacent at *
  unfold turn
  split_ifs <;> omega

lemma turn_neg (u : Bool) (l p r : ℤ) :
    turn u (-l) (-p) (-r) = -turn u l p r := by
  cases u <;> simp only [turn, Bool.false_eq_true, ↓reduceIte] <;>
    split_ifs <;> omega

lemma turn_reverse (u : Bool) (h : adjacent l p r) (hne : turn u l p r ≠ p) :
    turn (!u) l (turn u l p r) r = p := by
  unfold adjacent at h
  cases u <;> simp only [turn, Bool.not_true, Bool.not_false,
    Bool.false_eq_true, ↓reduceIte] at hne ⊢ <;> split_ifs at * <;> omega

lemma turn_mono {L q R : ℤ} (u : Bool)
    (h : adjacent l p r) (H : adjacent L q R)
    (hl : l ≤ L) (hp : p ≤ q) (hr : r ≤ R) (he : (p-q)%2 = 0) :
    turn u l p r ≤ turn u L q R := by
  unfold adjacent at *
  cases u <;> simp only [turn, Bool.false_eq_true, ↓reduceIte] <;>
    split_ifs <;> omega

end Heat

open Heat

/-- Update time i, leaving endpoints and the zero extension unchanged. -/
def tick (n i : ℕ) (u : Bool) (P : Trace) : Trace := fun j =>
  if 0 < i ∧ i < n ∧ j = i then turn u (P (i-1)) (P i) (P (i+1))
  else P j

variable {n i j R : ℕ} {a b c d : ℤ} {P Q : Trace} {u : Bool}

lemma tick_ne (h : j ≠ i) : tick n i u P j = P j := by
  simp [tick, h]

lemma tick_here (hi : 0 < i) (hin : i < n) :
    tick n i u P i = turn u (P (i-1)) (P i) (P (i+1)) := by
  simp [tick, hi, hin]

lemma tick_walk (hp : Walk n a b P) : Walk n a b (tick n i u P) := by
  refine ⟨?_, ?_, ?_, fun j hj => ?_⟩
  · unfold tick
    split
    · omega
    · exact hp.1
  · unfold tick
    split
    · omega
    · exact hp.2.1
  · intro j hj
    unfold tick
    split
    · omega
    · exact hp.2.2.1 j hj
  · by_cases h : 0 < i ∧ i < n
    · have ha := turn_adj u (internal hp h.1 h.2)
      by_cases e : j = i
      · subst j
        rw [tick_ne (by omega : i+1 ≠ i), tick_here h.1 h.2]
        exact ha.2
      by_cases f : j + 1 = i
      · have g : j = i-1 := by omega
        rw [f, tick_here h.1 h.2, tick_ne e, g]
        exact ha.1
      rw [tick_ne f, tick_ne e]
      exact hp.2.2.2 j hj
    · have e : tick n i u P = P := by
        funext t
        unfold tick
        split <;> first | rfl | omega
      rw [e]
      exact hp.2.2.2 j hj

lemma tick_signs (ha : a % 2 = 0) (hp : Walk n a b P) :
    signs R (tick n i u P) = signs R P := by
  ext j
  rw [mem_signs, mem_signs]
  unfold tick
  split
  · rename_i h
    obtain ⟨hi,hin,e⟩ := h
    rw [e]
    have hpar := hp.parity i hin.le
    have hodd : P i % 2 ≠ 0 := by omega
    rw [turn_sign u (internal hp hi hin) hodd]
  · rfl

lemma tick_mono (ha : a % 2 = 0) (hc : c % 2 = 0)
    (hp : Walk n a b P) (hq : Walk n c d Q) (h : P ≤ Q) :
    tick n i u P ≤ tick n i u Q := by
  intro j
  unfold tick
  split
  · rename_i H
    obtain ⟨hi,hin,-⟩ := H
    have hp' := hp.parity i hin.le
    have hq' := hq.parity i hin.le
    exact turn_mono u (internal hp hi hin) (internal hq hi hin)
      (h _) (h _) (h _) (by omega)
  · exact h j

lemma tick_neg (_hp : Walk n a b P) : tick n i u (-P) = -tick n i u P := by
  funext j
  simp only [tick, Pi.neg_apply]
  split
  · exact turn_neg ..
  · rfl

lemma tick_reverse (hp : Walk n a b P) (hne : tick n i u P ≠ P) :
    tick n i (!u) (tick n i u P) = P := by
  have h : 0 < i ∧ i < n ∧ turn u (P (i-1)) (P i) (P (i+1)) ≠ P i := by
    by_contra h
    apply hne
    funext j
    unfold tick
    split
    · rename_i H
      obtain ⟨h₁,h₂,rfl⟩ := H
      exact by_contra (fun hn => h ⟨h₁,h₂,hn⟩)
    · rfl
  obtain ⟨hi,hin,he⟩ := h
  funext j
  by_cases e : j = i
  · subst j
    rw [tick_here hi hin, tick_ne (by omega : i-1 ≠ i),
        tick_here hi hin, tick_ne (by omega : i+1 ≠ i)]
    exact turn_reverse u (internal hp hi hin) he
  rw [tick_ne e, tick_ne e]

namespace Heat

/-- Total vertical distance of two paths. -/
def gap (n : ℕ) (P Q : Trace) : ℕ :=
  ∑ j ∈ range (n+1), (P j - Q j).natAbs

lemma gap_comm (n : ℕ) (P Q : Trace) : gap n P Q = gap n Q P := by
  unfold gap
  refine sum_congr rfl ?_
  intro j _
  omega

/-- The terminal height fixes all odd signs beyond the recorded block. -/
lemma odd_sign (hb : b = 2*(R:ℤ) - (n:ℤ))
    (hp : Walk n a b P) (hq : Walk n a b Q)
    (hs : signs R P = signs R Q) (hi : i ≤ n) (ho : i%2 = 1) :
    0 < P i ↔ 0 < Q i := by
  by_cases h : i < 2*R
  · have hk : i/2 < R := by omega
    have e : 2*(i/2)+1 = i := by omega
    have hh : i/2 ∈ signs R P ↔ i/2 ∈ signs R Q := by rw [hs]
    simpa only [mem_signs, hk, true_and, e] using hh
  · have p := hp.finish i hi
    have q := hq.finish i hi
    omega

/-- At a lowest height among positions with P below Q, P is a valley.
It can be raised by two without changing any prescribed sign. -/
lemma raise_valley (ha : a%2 = 0) (hb : b = 2*(R:ℤ) - (n:ℤ))
    (hp : Walk n a b P) (hq : Walk n a b Q)
    (hs : signs R P = signs R Q) (ex : ∃ j ≤ n, P j < Q j) :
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
    have hs' := odd_sign hb hp hq hs hin (by omega)
    omega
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

end Heat

/-- A nonempty set of paths with fixed endpoints and fixed odd signs,
closed under all single-site updates, contains the whole fiber. -/
lemma heat_closed (ha : a%2 = 0) (hb : b = 2*(R:ℤ) - (n:ℤ))
    (hp : Walk n a b P) (hq : Walk n a b Q) (hs : signs R P = signs R Q)
    (W : Trace → Prop) (hw : W P)
    (step : ∀ X, Walk n a b X → signs R X = signs R P → W X →
        ∀ (i : ℕ) (u : Bool), 0 < i → i < n → W (tick n i u X)) :
    W Q := by
  suffices H : ∀ X Y : Trace, Walk n a b X → Walk n a b Y →
      signs R X = signs R P → signs R Y = signs R P → W X → W Y from
    H P Q hp hq rfl hs.symm hw
  intro X Y
  generalize e : gap n X Y = m
  induction m using Nat.strong_induction_on generalizing X Y with
  | ind m ih =>
    intro hx hy sx sy wx
    by_cases ex : ∃ j ≤ n, X j < Y j
    · obtain ⟨i,u,hi,hin,-,lt⟩ :=
        raise_valley ha hb hx hy (sx.trans sy.symm) ex
      rw [e] at lt
      exact ih _ lt (tick n i u X) Y rfl (tick_walk hx) hy
        ((tick_signs ha hx).trans sx) sy (step X hx sx wx i u hi hin)
    by_cases ey : ∃ j ≤ n, Y j < X j
    · obtain ⟨i,u,hi,hin,ne,lt⟩ :=
        raise_valley ha hb hy hx (sy.trans sx.symm) ey
      rw [gap_comm n (tick n i u Y) X, gap_comm n Y X, e] at lt
      have ht : Walk n a b (tick n i u Y) := tick_walk hy
      have st : signs R (tick n i u Y) = signs R P := (tick_signs ha hy).trans sy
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

end Deep
end

/- ===== 06. Poisson ===== -/

/-
A finite averaging argument. This replaces convergence of a coupled Markov
chain by an exact Poisson equation and a maximum principle. No eigenvalue,
asymptotic mixing or limiting probability claim is needed.
-/

noncomputable section
open Finset
open scoped Classical
namespace Deep.Sync

variable {A I : Type} {s : Finset A} {J : Finset I} {T : I → A → A}

def lap (J : Finset I) (T : I → A → A) (g : A → ℝ) (x : A) : ℝ :=
  ∑ i ∈ J, (g x - g (T i x))

structure Kernel (s : Finset A) (J : Finset I) (T : I → A → A) : Prop where
  stay : ∀ x ∈ s, ∀ i ∈ J, T i x ∈ s
  balanced : ∀ g : A → ℝ, ∑ x ∈ s, lap J T g x = 0
  connected : ∀ x ∈ s, ∀ y ∈ s, ∀ W : A → Prop, W x →
    (∀ z ∈ s, W z → ∀ i ∈ J, W (T i z)) → W y

def extend (s : Finset A) (g : ↥s → ℝ) (x : A) : ℝ :=
  if h : x ∈ s then g ⟨x,h⟩ else 0

@[simp] lemma extend_val (g : ↥s → ℝ) (x : ↥s) : extend s g x = g x := by
  simp [extend]

lemma extend_add (g h : ↥s → ℝ) (x : A) :
    extend s (g+h) x = extend s g x + extend s h x := by
  simp only [extend]
  split <;> simp

lemma extend_smul (c : ℝ) (g : ↥s → ℝ) (x : A) :
    extend s (c • g) x = c * extend s g x := by
  simp only [extend]
  split <;> simp

def augmented (s : Finset A) (J : Finset I) (T : I → A → A) :
    (↥s → ℝ) →ₗ[ℝ] (↥s → ℝ) where
  toFun g x := lap J T (extend s g) x + ∑ y ∈ s, extend s g y
  map_add' g h := by
    funext x
    simp only [lap, Pi.add_apply, extend_add, sum_sub_distrib, sum_add_distrib]
    ring
  map_smul' c g := by
    funext x
    simp only [lap, RingHom.id_apply, Pi.smul_apply, smul_eq_mul, extend_smul,
      sum_sub_distrib, ← mul_sum]
    ring

lemma harmonic_constant (h : Kernel s J T) (g : A → ℝ)
    (hg : ∀ x ∈ s, lap J T g x = 0) (hs : s.Nonempty) :
    ∃ c : ℝ, ∀ x ∈ s, g x = c := by
  obtain ⟨x,hx,hmax⟩ := exists_max_image s g hs
  refine ⟨g x, fun y hy => h.connected x hx y hy (fun z => g z = g x) rfl ?_⟩
  intro z hz he
  have hn : ∀ i ∈ J, 0 ≤ g z - g (T i z) := by
    intro i hi
    exact sub_nonneg.mpr ((hmax _ (h.stay z hz i hi)).trans he.ge)
  intro i hi
  have hf := (sum_eq_zero_iff_of_nonneg hn).mp (hg z hz) i hi
  exact (sub_eq_zero.mp hf).symm.trans he

lemma sum_constant (hs : s.Nonempty) {g : A → ℝ} {c : ℝ}
    (hg : ∀ x ∈ s, lap J T g x + (∑ y ∈ s, g y) = (s.card : ℝ) * c)
    (h : Kernel s J T) :
    ∑ y ∈ s, g y = (s.card : ℝ) * c := by
  have hh := sum_congr (s₁ := s) rfl hg
  rw [sum_add_distrib, h.balanced, zero_add, sum_const, sum_const, nsmul_eq_mul,
    nsmul_eq_mul] at hh
  exact mul_left_cancel₀ (show (s.card : ℝ) ≠ 0 by exact_mod_cast (card_pos.mpr hs).ne') hh

theorem augmented_injective (h : Kernel s J T) :
    Function.Injective (augmented s J T) := by
  suffices ker : ∀ g : ↥s → ℝ, augmented s J T g = 0 → g = 0 by
    intro f g hfg
    exact sub_eq_zero.mp (ker (f-g) (by rw [map_sub,hfg,sub_self]))
  intro g hg
  funext x
  have hs : s.Nonempty := ⟨x.1,x.2⟩
  have eq : ∀ z ∈ s, lap J T (extend s g) z + (∑ y ∈ s, extend s g y) = 0 := by
    intro z hz
    exact congrFun hg ⟨z,hz⟩
  have hsum : ∑ y ∈ s, extend s g y = 0 := by
    have r := sum_constant (T:=T) (J:=J) (g:=extend s g) (c:=0) hs
      (fun z hz => by simpa using eq z hz) h
    simpa using r
  obtain ⟨c,hc⟩ := harmonic_constant h (extend s g)
    (fun z hz => by simpa [hsum] using eq z hz) hs
  rw [sum_congr rfl hc, sum_const, nsmul_eq_mul] at hsum
  have hc0 : c = 0 := (mul_eq_zero.mp hsum).resolve_left (by exact_mod_cast (card_pos.mpr hs).ne')
  simpa [hc0] using hc x x.2

theorem poisson (h : Kernel s J T) (F : A → ℝ) :
    ∃ g : A → ℝ, ∀ x ∈ s, lap J T g x =
         (s.card:ℝ) * F x - ∑ z ∈ s, F z := by
  obtain ⟨v,hv⟩ := LinearMap.surjective_of_injective (augmented_injective h)
    (fun x => (s.card:ℝ) * F x)
  let g := extend s v
  have eq : ∀ z ∈ s, lap J T g z + (∑ y ∈ s, g y) = (s.card:ℝ) * F z :=
    fun z hz => congrFun hv ⟨z,hz⟩
  refine ⟨g, fun x hx => ?_⟩
  have hh := sum_congr (s₁ := s) rfl eq
  rw [sum_add_distrib,h.balanced,zero_add,sum_const,nsmul_eq_mul,← mul_sum] at hh
  have hc : 0 < (s.card:ℝ) := by exact_mod_cast card_pos.mpr (show s.Nonempty from ⟨x,hx⟩)
  have he := mul_left_cancel₀ hc.ne' hh
  exact eq_sub_of_add_eq (by rw [← he]; exact eq x hx)

end Deep.Sync
end

/- ===== 07. Kernel ===== -/

/-
The fibre kernel for synchronous path updates.
A transition and its reverse have exactly the same multiplicity.
-/

noncomputable section
open Finset
open scoped Classical
namespace Deep

def moves (n : ℕ) := (Ico 1 n) ×ˢ (univ : Finset Bool)

def step (n : ℕ) (j : ℕ × Bool) (P : Trace) : Trace :=
  tick n j.1 j.2 P

def fibre (n R : ℕ) (a : ℤ) (S : Block) :=
  (paths n a (2*(R:ℤ)-n)).filter (fun P => signs R P = S)

variable {n R : ℕ} {a : ℤ} {S : Block} {P : Trace} {j : ℕ × Bool}

@[simp] lemma mem_moves :
    j ∈ moves n ↔ 0 < j.1 ∧ j.1 < n := by
  simp [moves, Nat.succ_le_iff]

@[simp] lemma mem_fibre :
    P ∈ fibre n R a S ↔ Walk n a (2*(R:ℤ)-n) P ∧ signs R P = S := by
  simp [fibre]

lemma step_mem_fibre (ha : a % 2 = 0) (hp : P ∈ fibre n R a S) :
    step n j P ∈ fibre n R a S := by
  obtain ⟨hw,hs⟩ := mem_fibre.mp hp
  exact mem_fibre.mpr ⟨tick_walk hw,(tick_signs ha hw).trans hs⟩

namespace Heat

/-- Each genuine move is paired with the same tick at the new state
using the opposite coin. A holding move is its own partner. -/
def partner (n : ℕ) (z : Trace × (ℕ × Bool)) : Trace × (ℕ × Bool) :=
  if step n z.2 z.1 = z.1 then z else (step n z.2 z.1, (z.2.1, !z.2.2))

lemma partner_first (n : ℕ) (z : Trace × (ℕ × Bool)) :
    (partner n z).1 = step n z.2 z.1 := by
  unfold partner
  split
  · exact Eq.symm ‹_›
  · rfl

lemma partner_mem (ha : a % 2 = 0) {z : Trace × (ℕ × Bool)}
    (hz : z ∈ fibre n R a S ×ˢ moves n) :
    partner n z ∈ fibre n R a S ×ˢ moves n := by
  obtain ⟨hp,hj⟩ := mem_product.mp hz
  unfold partner
  split
  · exact hz
  · have hj' := mem_moves.mp hj
    exact mem_product.mpr ⟨step_mem_fibre ha hp, mem_moves.mpr hj'⟩

lemma partner_partner {z : Trace × (ℕ × Bool)}
    (hz : z ∈ fibre n R a S ×ˢ moves n) :
    partner n (partner n z) = z := by
  obtain ⟨P,i,u⟩ := z
  have hw := (mem_fibre.mp (mem_product.mp hz).1).1
  by_cases he : step n (i,u) P = P
  · simp [partner, he]
  have back : step n (i,!u) (step n (i,u) P) = P := tick_reverse hw he
  have hne : P ≠ step n (i,u) P := Ne.symm he
  simp [partner, he, hne, back]

lemma fibre_balanced (ha : a % 2 = 0) (S : Block) (g : Trace → ℝ) :
    ∑ P ∈ fibre n R a S, Sync.lap (moves n) (step n) g P = 0 := by
  unfold Sync.lap
  rw [← sum_product', sum_sub_distrib]
  apply sub_eq_zero.mpr
  symm
  refine sum_bij' (fun z _ => partner n z) (fun z _ => partner n z)
    (fun _ h => partner_mem ha h) (fun _ h => partner_mem ha h)
    (fun _ h => partner_partner h) (fun _ h => partner_partner h) ?_
  intro z _
  exact congrArg g (partner_first n z).symm

end Heat

theorem fibre_kernel (ha : a % 2 = 0) (S : Block) :
    Sync.Kernel (fibre n R a S) (moves n) (step n) := by
  refine ⟨fun _ h _ _ => step_mem_fibre ha h, Heat.fibre_balanced ha S, ?_⟩
  intro P hp Q hq W wp closed
  obtain ⟨pw,ps⟩ := mem_fibre.mp hp
  obtain ⟨qw,qs⟩ := mem_fibre.mp hq
  apply heat_closed ha rfl pw qw (ps.trans qs.symm) W wp
  intro X xw xs wx i u hi hin
  exact closed X (mem_fibre.mpr ⟨xw,xs.trans ps⟩) wx (i,u)
    (mem_moves.mpr ⟨hi,hin⟩)

end Deep
end

/- ===== 08. FibreOrder ===== -/

/-
Comparison of the two starting heights in a fixed fibre of signs.
The proof uses the finite Poisson equation on each fibre and a maximum
principle on ordered pairs of paths.
-/

noncomputable section
open Finset
open scoped Classical
namespace Deep

namespace Heat

variable {n R k : ℕ} {S : Block} {P Q : Trace}

lemma ordered_pair (hp : P ∈ fibre n R 0 S)
    (hq : Q ∈ fibre n R (2*(k:ℤ)) S) :
    ∃ X ∈ fibre n R 0 S, ∃ Y ∈ fibre n R (2*(k:ℤ)) S, X ≤ Y := by
  obtain ⟨pw,ps⟩ := mem_fibre.mp hp
  obtain ⟨qw,qs⟩ := mem_fibre.mp hq
  let X : Trace := fun i => min (P i) (Q i)
  let Y : Trace := fun i => max (P i) (Q i)
  have edges : ∀ i < n,
      (X (i+1) = X i + 1 ∨ X (i+1) = X i - 1) ∧
      (Y (i+1) = Y i + 1 ∨ Y (i+1) = Y i - 1) := by
    intro i hi
    have ep := pw.parity i hi.le
    have eq := qw.parity i hi.le
    have dp := pw.2.2.2 i hi
    have dq := qw.2.2.2 i hi
    dsimp only [X,Y]
    omega
  have xs : signs R X = S := by
    ext i
    have p : i ∈ signs R P ↔ i ∈ S := by rw [ps]
    have q : i ∈ signs R Q ↔ i ∈ S := by rw [qs]
    simp only [mem_signs, X] at p q ⊢
    rw [← p] at q ⊢
    omega
  have ys : signs R Y = S := by
    ext i
    have p : i ∈ signs R P ↔ i ∈ S := by rw [ps]
    have q : i ∈ signs R Q ↔ i ∈ S := by rw [qs]
    simp only [mem_signs, Y] at p q ⊢
    rw [← p] at q ⊢
    omega
  refine ⟨X, mem_fibre.mpr ⟨?_,xs⟩, Y, mem_fibre.mpr ⟨?_,ys⟩, ?_⟩
  · refine ⟨?_,?_,?_,fun i hi => (edges i hi).1⟩
    · dsimp only [X]
      rw [pw.1,qw.1]
      omega
    · simp [X,pw.2.1,qw.2.1]
    · intro i hi
      simp [X,pw.2.2.1 i hi,qw.2.2.1 i hi]
  · refine ⟨?_,?_,?_,fun i hi => (edges i hi).2⟩
    · dsimp only [Y]
      rw [pw.1,qw.1]
      omega
    · simp [Y,pw.2.1,qw.2.1]
    · intro i hi
      simp [Y,pw.2.2.1 i hi,qw.2.2.1 i hi]
  · intro i
    dsimp only [X,Y]
    omega

lemma sum_count (s : Finset Trace) (χ : Trace → Prop) :
    (∑ P ∈ s, if χ P then (1:ℝ) else 0) = count s χ := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  rfl

end Heat

/-- Uniform averages of increasing indicators in ordered fibres.  The
cross-multiplied statement includes empty fibres without division. -/
theorem fibre_order {n R k : ℕ} (S : Block) (χ : Trace → Prop)
    (hc : ∀ P Q, P ≤ Q → χ P → χ Q) :
    ((fibre n R (2*(k:ℤ)) S).card:ℝ) * count (fibre n R 0 S) χ ≤
    ((fibre n R 0 S).card:ℝ) * count (fibre n R (2*(k:ℤ)) S) χ := by
  let s := fibre n R 0 S
  let t := fibre n R (2*(k:ℤ)) S
  change (t.card : ℝ) * count s χ ≤ (s.card : ℝ) * count t χ
  by_cases hs : s.Nonempty
  case neg => simp [not_nonempty_iff_eq_empty.mp hs, count]
  by_cases ht : t.Nonempty
  case neg => simp [not_nonempty_iff_eq_empty.mp ht, count]
  let D := (s ×ˢ t).filter (fun z => z.1 ≤ z.2)
  have hd : D.Nonempty := by
    obtain ⟨P,hp⟩ := hs
    obtain ⟨Q,hq⟩ := ht
    obtain ⟨X,hx,Y,hy,hxy⟩ := Heat.ordered_pair hp hq
    exact ⟨(X,Y), mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,hxy⟩⟩
  let F : Trace → ℝ := fun X => if χ X then 1 else 0
  have ks : Sync.Kernel s (moves n) (step n) := fibre_kernel (by omega) S
  have kt : Sync.Kernel t (moves n) (step n) := fibre_kernel (by omega) S
  obtain ⟨g,hg⟩ := Sync.poisson ks F
  obtain ⟨h,hh⟩ := Sync.poisson kt F
  let U : Trace × Trace → ℝ := fun z => t.card*g z.1 - s.card*h z.2
  obtain ⟨⟨X,Y⟩,hm,hmax⟩ := exists_max_image D U hd
  obtain ⟨hpair,hxy⟩ := mem_filter.mp hm
  obtain ⟨hx,hy⟩ := mem_product.mp hpair
  have hL : 0 ≤ (t.card : ℝ)*Sync.lap (moves n) (step n) g X
                 - (s.card : ℝ)*Sync.lap (moves n) (step n) h Y := by
    unfold Sync.lap
    rw [mul_sum,mul_sum,← sum_sub_distrib]
    apply sum_nonneg
    intro j hj
    have le : step n j X ≤ step n j Y :=
      tick_mono (by omega) (by omega) (mem_fibre.mp hx).1 (mem_fibre.mp hy).1 hxy
    have valid : (step n j X,step n j Y) ∈ D :=
      mem_filter.mpr ⟨mem_product.mpr ⟨ks.stay _ hx j hj,kt.stay _ hy j hj⟩,le⟩
    have ub := hmax _ valid
    dsimp only [U] at ub
    linarith only [ub]
  have fm : F X ≤ F Y := by
    by_cases e : χ X
    · simp [F,e,hc X Y hxy e]
    · simp only [F, e, ↓reduceIte]
      split <;> norm_num
  have hf := mul_le_mul_of_nonneg_left fm
    (show (t.card : ℝ) * s.card ≥ 0 by positivity)
  have cs : ∑ P ∈ s, F P = count s χ := Heat.sum_count s χ
  have ct : ∑ P ∈ t, F P = count t χ := Heat.sum_count t χ
  rw [hg X hx, hh Y hy, cs, ct] at hL
  linarith only [hL,hf]

end Deep
end

/- ===== 09. Coupling ===== -/

/-
A deterministic finite coupling of the sign-pattern classes.
The Poisson potential selects one coherent sample for any real linear
objective. The highest-reward sample is at least as good as uniform
marginal averaging, even with signed coefficients.
-/

noncomputable section
open Finset
open scoped Classical
namespace Deep
namespace Sync

variable {n R : ℕ}

def zig (n R : ℕ) (S : Block) (i : ℕ) : ℤ :=
  if i ≤ n then
    if i ≤ 2*R then
      if i%2 = 0 then 0 else if i/2 ∈ S then 1 else -1
    else 2*(R:ℤ)-i
  else 0

lemma zig_walk (hn : 2*R ≤ n) (S : Block) :
    Walk n 0 (2*(R:ℤ)-n) (zig n R S) := by
  refine ⟨by simp [zig], ?_, ?_, ?_⟩
  · unfold zig
    split_ifs <;> omega
  · intro i hi
    simp [zig,not_le.mpr hi]
  · intro i hi
    simp only [zig, ite_eq_left hi.le, ite_eq_left (Nat.succ_le_of_lt hi)]
    split_ifs <;> omega

lemma zig_mem (hn : 2*R ≤ n) {S : Block} (hs : S ⊆ range R) :
    zig n R S ∈ fibre n R 0 S := by
  refine mem_fibre.mpr ⟨zig_walk hn S,?_⟩
  ext i
  rw [mem_signs]
  by_cases h : i < R
  · have ha : 2*i+1 ≤ 2*R := by omega
    have hc : (2*i+1)/2 = i := by omega
    by_cases hm : i ∈ S <;> norm_num [zig,ha,ha.trans hn,hc,h,hm]
  · have he : i ∉ S := fun hi => h (mem_range.mp (hs hi))
    simp [h,he]

lemma zig_le {S U : Block} (hs : S ⊆ U) : zig n R S ≤ zig n R U := by
  intro i
  unfold zig
  by_cases h : i/2 ∈ S
  · simp [h,hs h]
  · simp only [h, ite_false] 
    split_ifs <;> omega

lemma zig_opposite (S : Block) :
    zig n R S ≤ -zig n R (range R \ S) := by
  intro i
  simp only [Pi.neg_apply, zig, mem_sdiff, mem_range]
  by_cases hm : i/2 ∈ S <;> simp only [hm, not_true_eq_false, not_false_eq_true,and_true,and_false,ite_false,ite_true] <;> split_ifs <;> omega

lemma neg_walk {a b : ℤ} {P : Trace} (h : Walk n a b P) : Walk n (-a) (-b) (-P) := by
  refine ⟨by simp [h.1], by simp [h.2.1], ?_, ?_⟩
  · intro i hi
    simp [h.2.2.1 i hi]
  · intro i hi
    simp only [Pi.neg_apply]
    have step := h.2.2.2 i hi
    omega

def Good (n R : ℕ) (x : Block → Trace) : Prop :=
  (∀ S ⊆ range R, x S ∈ fibre n R 0 S) ∧
  (∀ S U : Block, S ⊆ U → U ⊆ range R → x S ≤ x U) ∧
  (∀ S ⊆ range R, x S ≤ -x (range R \ S))

lemma start (hn : 2*R ≤ n) : Good n R (zig n R) :=
  ⟨fun _ hs => zig_mem hn hs, fun _ _ h _ => zig_le h, fun S _ => zig_opposite S⟩

lemma update {x : Block → Trace} (hx : Good n R x) (j : ℕ × Bool) :
    Good n R (fun S => step n j (x S)) := by
  have walk : ∀ S ⊆ range R, Walk n 0 (2*(R:ℤ)-n) (x S) :=
    fun S hs => (mem_fibre.mp (hx.1 S hs)).1
  refine ⟨fun S hs => step_mem_fibre (by norm_num) (hx.1 S hs),?_,?_⟩
  · intro S U hsub hu
    exact tick_mono (by norm_num) (by norm_num)
      (walk S (Subset.trans hsub hu)) (walk U hu) (hx.2.1 S U hsub hu)
  · intro S hs
    have hw := walk (range R \ S) sdiff_subset
    unfold step
    rw [← tick_neg hw]
    exact tick_mono (by norm_num) (by norm_num)
      (walk S hs) (neg_walk hw) (hx.2.2 S hs)

lemma sample {x : Block → Trace} (hx : Good n R x)
    (χ : Trace → Prop) (hc : ∀ P Q, P ≤ Q → χ P → χ Q)
    (ho : ∀ P Q, Walk n 0 (2*(R:ℤ)-n) P → Walk n 0 (2*(R:ℤ)-n) Q →
      P ≤ -Q → χ P → ¬ χ Q) :
    MonInt R (fun S => χ (x S)) := by
  refine ⟨fun S U h hu => hc _ _ (hx.2.1 S U h hu),?_⟩
  intro S U hs hu hdis
  have huc : U ⊆ range R \ S :=
    fun i hi => mem_sdiff.mpr ⟨hu hi, fun h => disjoint_left.mp hdis h hi⟩
  have ht : x S ≤ -x U :=
    le_trans (hx.2.2 S hs) (fun i => neg_le_neg (hx.2.1 U (range R \ S) huc sdiff_subset i))
  exact ho _ _ (mem_fibre.mp (hx.1 S hs)).1 (mem_fibre.mp (hx.1 U hu)).1 ht

/-- Only the finitely many allowed arguments of a sample matter. -/
lemma choices (n R : ℕ) (g : Block → Trace → ℝ) (A : Fam)
    (ha : A ⊆ (range R).powerset) :
    ∃ V : Finset ℝ, ∀ x, Good n R x → ∑ S ∈ A, g S (x S) ∈ V := by
  induction A using Finset.induction_on with
  | empty => exact ⟨{0}, by simp⟩
  | @insert S A h ih =>
    obtain ⟨V,hV⟩ := ih (Subset.trans (subset_insert ..) ha)
    let U := fibre n R 0 S
    refine ⟨(U ×ˢ V).image (fun p => g S p.1 + p.2), fun x hx => ?_⟩
    rw [sum_insert h]
    exact mem_image.mpr ⟨(x S, ∑ D ∈ A, g D (x D)), mem_product.mpr
      ⟨hx.1 _ (mem_powerset.mp (ha (mem_insert_self ..))),hV x hx⟩,rfl⟩

lemma best_sample (hn : 2*R ≤ n) (g : Block → Trace → ℝ) :
    ∃ x, Good n R x ∧ ∀ y, Good n R y →
        ∑ S ∈ (range R).powerset, g S (y S) ≤
        ∑ S ∈ (range R).powerset, g S (x S) := by
  let Λ (x : Block → Trace) := ∑ S ∈ (range R).powerset, g S (x S)
  obtain ⟨V,hv⟩ := choices n R g (range R).powerset (Subset.refl _)
  let F := V.filter (fun v => ∃ x, Good n R x ∧ Λ x = v)
  have ok : ∀ y, Good n R y → Λ y ∈ F := by
    intro y hy
    exact mem_filter.mpr ⟨hv y hy,y,hy,rfl⟩
  obtain ⟨v,hv',hm⟩ := exists_max_image F id ⟨_,ok _ (start hn)⟩
  obtain ⟨x,hx,rfl⟩ := (mem_filter.mp hv').2
  exact ⟨x,hx,fun y hy => hm _ (ok y hy)⟩

lemma support (hn : 2*R ≤ n) (χ : Trace → Prop) (w : Block → ℝ) :
    ∃ x, Good n R x ∧
      (∑ S ∈ (range R).powerset, w S * count (fibre n R 0 S) χ) ≤
      ∑ S ∈ (range R).powerset, w S *
       ((fibre n R 0 S).card * (if χ (x S) then (1:ℝ) else 0)) := by
  let I := (range R).powerset
  let F (P : Trace) : ℝ := if χ P then 1 else 0
  have po : ∀ S : Block, ∃ g : Trace → ℝ, ∀ P ∈ fibre n R 0 S,
      lap (moves n) (step n) g P =
        (fibre n R 0 S).card * F P - count (fibre n R 0 S) χ := by
    intro S
    have h := poisson (fibre_kernel (n := n) (R := R) (a:=0) (by norm_num) S) F
    simpa only [F,count, sum_boole] using h
  choose g hg using po
  obtain ⟨x,hx,hbest⟩ := best_sample hn (fun S P => w S * g S P)
  refine ⟨x,hx,?_⟩
  have nonneg : 0 ≤ ∑ j ∈ moves n, ∑ S ∈ I,
      w S * (g S (x S) - g S (step n j (x S))) := by
    apply sum_nonneg
    intro j _
    simp only [mul_sub, sum_sub_distrib]
    exact sub_nonneg.mpr (hbest _ (update hx j))
  rw [sum_comm] at nonneg
  have eq : ∀ S ∈ I, (∑ j ∈ moves n, w S * (g S (x S) - g S (step n j (x S)))) =
      w S * ((fibre n R 0 S).card * F (x S)) - w S * count (fibre n R 0 S) χ := by
    intro S hs
    rw [← mul_sum, ← mul_sub]
    exact congrArg (fun y => w S * y) (hg S (x S) (hx.1 _ (mem_powerset.mp hs)))
  rw [sum_congr (s₁ := I) rfl eq, sum_sub_distrib] at nonneg
  exact sub_nonneg.mp nonneg

end Sync
end Deep
end

/- ===== 10. Bridge ===== -/

/-
The two injections for the finite intersecting shadow problem.
Sign index j refers to time 2*j+1. We retain the full path, using its
last zero to delimit the bridge part on which signs can be reversed.
-/

noncomputable section
open Finset
open scoped Classical
namespace Deep
namespace Bridge

/-- First visit to a given height. We use it only with a demonstrated visit. -/
def firstIndex (P : ℕ → Prop) : ℕ :=
  if e : ∃ t, P t then Nat.find e else 0

def firstHit (p : Trace) (h : ℤ) : ℕ := firstIndex (fun i => p i = h)

lemma firstIndex_spec (P : ℕ → Prop) {t : ℕ} (ht : P t) :
    P (firstIndex P) ∧ firstIndex P ≤ t := by
  have e : ∃ s, P s := ⟨t, ht⟩
  rw [firstIndex, dite_eq_left e]
  exact ⟨Nat.find_spec e, Nat.find_min' e ht⟩

lemma hit_first {p : Trace} {h : ℤ} {t : ℕ} (ht : p t = h) :
    p (firstHit p h) = h ∧ firstHit p h ≤ t := by
  exact firstIndex_spec (fun i => p i = h) ht

lemma first_eq {p : Trace} {h : ℤ} {t : ℕ} (ht : p t = h)
    (prior : ∀ s, s < t → p s ≠ h) : firstHit p h = t := by
  obtain ⟨he,hle⟩ := hit_first ht
  exact le_antisymm hle (le_of_not_gt (fun hs => prior _ hs he))

/-- The lastZero visit to zero before the fixed endpoint. -/
def lastZero (n : ℕ) (p : Trace) : ℕ := n - firstHit (fun i => p (n-i)) 0

lemma hit_last {p : Trace} {n t : ℕ} (ht : p t = 0) (htn : t ≤ n) :
    p (lastZero n p) = 0 ∧ t ≤ lastZero n p ∧ lastZero n p ≤ n := by
  have he : (fun i => p (n-i)) (n-t) = 0 := by
    simpa only [Nat.sub_sub_self htn] using ht
  obtain ⟨h0,h1⟩ := hit_first (p := fun i => p (n-i)) (t := n-t) he
  unfold lastZero
  exact ⟨h0, by omega, by omega⟩

/-- Reflect an initial segment about the height at which it ends. -/
def lowerHead (k : ℤ) (p : Trace) (t : ℕ) : ℤ :=
  if t ≤ firstHit p k then 2*k-p t else p t

lemma first_lower (p : Trace) (k : ℤ) (he : p (firstHit p k) = k) :
    firstHit (lowerHead k p) k = firstHit p k := by
  apply first_eq
  · simp only [lowerHead, le_refl, ite_true]
    omega
  · intro t ht h
    have eq : p t = k := by
      simp only [lowerHead, ite_eq_left ht.le] at h
      omega
    exact (not_le.mpr ht) (hit_first eq).2

lemma undo_lower (p : Trace) (k : ℤ) (he : p (firstHit p k) = k) :
    lowerHead k (lowerHead k p) = p := by
  funext t
  have h := first_lower p k he
  simp only [lowerHead, h]
  split <;> omega

/-- Negate between two zeros, leaving the rest fixed. -/
def negSeg (a b : ℕ) (p : Trace) (s : ℕ) : ℤ :=
  if a ≤ s ∧ s ≤ b then -p s else p s

lemma flip_zero (a b : ℕ) (p : Trace) (s : ℕ) :
    negSeg a b p s = 0 ↔ p s = 0 := by
  unfold negSeg
  split <;> simp

lemma first_flip (a b : ℕ) (p : Trace) :
    firstHit (negSeg a b p) 0 = firstHit p 0 := by
  have e : (fun i => negSeg a b p i = 0) = (fun i => p i = 0) := by
    funext i
    exact propext (flip_zero a b p i)
  exact congrArg firstIndex e

lemma last_flip (a b n : ℕ) (p : Trace) :
    lastZero n (negSeg a b p) = lastZero n p := by
  have e : (fun i => negSeg a b p (n-i) = 0) = (fun i => p (n-i) = 0) := by
    funext i
    exact propext (flip_zero a b p (n-i))
  exact congrArg (fun i => n-i) (congrArg firstIndex e)

lemma flip_twice (a b : ℕ) (p : Trace) :
    negSeg a b (negSeg a b p) = p := by
  funext s
  simp only [negSeg]
  split <;> simp

def reverseHead (n : ℕ) (p : Trace) := negSeg 0 (lastZero n p) p
def reverseMiddle (n : ℕ) (p : Trace) := negSeg (firstHit p 0) (lastZero n p) p

lemma undo_head (n : ℕ) (p : Trace) : reverseHead n (reverseHead n p) = p := by
  simp only [reverseHead, last_flip, flip_twice]

lemma undo_middle (n : ℕ) (p : Trace) :
    reverseMiddle n (reverseMiddle n p) = p := by
  simp only [reverseMiddle, first_flip, last_flip, flip_twice]

/-- Only the step condition is needed in the following path lemmas. -/
def Steps (n : ℕ) (p : Trace) : Prop :=
  ∀ t, t < n → p (t+1) = p t + 1 ∨ p (t+1) = p t - 1

variable {n R j k : ℕ} {p : Trace}

lemma crossing (hp : Steps n p) {a b : ℕ} {h : ℤ}
    (hab : a ≤ b) (hbn : b ≤ n) (ha : h ≤ p a) (hb : p b ≤ h) :
    ∃ t, a ≤ t ∧ t ≤ b ∧ p t = h := by
  induction b with
  | zero =>
    have e : a = 0 := by omega
    subst a
    exact ⟨0, le_rfl, le_rfl, by omega⟩
  | succ b ih =>
    by_cases e : p (b+1) = h
    · exact ⟨b+1, hab, le_rfl, e⟩
    have hstep := hp b (by omega)
    have ha' : a ≤ b := by
      by_contra h'
      have e' : a = b+1 := by omega
      rw [e'] at ha
      omega
    obtain ⟨t,h1,h2,h3⟩ := ih ha' (by omega) (by omega)
    exact ⟨t, h1, by omega, h3⟩

lemma positive_before (hp : Steps n p) {h : ℤ} (ha : h ≤ p 0)
    {t : ℕ} (ht : t < firstHit p h) (htn : t ≤ n) : h < p t := by
  by_contra! hc
  obtain ⟨s,_,hs,he⟩ := crossing hp (Nat.zero_le t) htn ha hc
  have := (hit_first he).2
  omega

lemma negative_after (hp : Steps n p) (hn : p n ≤ 0)
    {t : ℕ} (ht : lastZero n p < t) (htn : t ≤ n) : p t < 0 := by
  by_contra! hc
  obtain ⟨s,hs,hsn,he⟩ := crossing hp htn le_rfl hc hn
  have := (hit_last he hsn).2.1
  omega

lemma walk_lower (hp : Steps n p) {h : ℤ} (he : p (firstHit p h) = h) :
    Steps n (lowerHead h p) := by
  intro t ht
  have hs := hp t ht
  by_cases h1 : t+1 ≤ firstHit p h
  · simp only [lowerHead, ite_eq_left h1, ite_eq_left (show t ≤ firstHit p h by omega)]
    omega
  by_cases h2 : t ≤ firstHit p h
  · have h3 : t = firstHit p h := by omega
    have h4 : p t = h := by rw [h3, he]
    simp only [lowerHead, ite_eq_right h1, ite_eq_left h2]
    omega
  simp only [lowerHead, ite_eq_right h1, ite_eq_right h2]
  exact hs

lemma walk_flip (hp : Steps n p) {a b : ℕ} (ha : p a = 0) (hb : p b = 0) :
    Steps n (negSeg a b p) := by
  intro t ht
  have hs := hp t ht
  have ea : t+1 = a → p (t+1) = 0 := by
    intro e
    rw [e,ha]
  have eb : t = b → p t = 0 := by
    intro e
    rw [e,hb]
  simp only [negSeg]
  split <;> split <;> omega

lemma valid_neg {a b : ℕ} {x y : ℤ} (hp : Walk n x y p)
    (ha : p a = 0) (hb : p b = 0) (hbn : b ≤ n) :
    Walk n x y (negSeg a b p) := by
  refine ⟨?_, ?_, ?_, walk_flip hp.2.2.2 ha hb⟩
  · rw [←hp.1]
    simp only [negSeg]
    split
    · rename_i h
      have e : a = 0 := by omega
      rw [←e,ha, neg_zero]
    · rfl
  · rw [←hp.2.1]
    simp only [negSeg]
    split
    · rename_i h
      have e : b = n := by omega
      rw [←e,hb, neg_zero]
    · rfl
  · intro i hi
    exact (flip_zero a b p i).mpr (hp.2.2.1 i hi)

lemma lower_hit {y : ℤ} (hp : Walk n (2*(k:ℤ)) y p) (hy : y ≤ 0) :
    p (firstHit p k) = k ∧ firstHit p k ≤ n := by
  obtain ⟨t,_,ht,he⟩ := crossing hp.2.2.2 (Nat.zero_le n) le_rfl
    (show (k:ℤ) ≤ p 0 by rw [hp.1]; omega) (by rw [hp.2.1]; omega)
  exact ⟨(hit_first he).1, le_trans (hit_first he).2 ht⟩

lemma lower_eq {h : ℤ} (he : p (firstHit p h) = h)
    {t : ℕ} (ht : firstHit p h ≤ t) : lowerHead h p t = p t := by
  by_cases e : t = firstHit p h
  · subst t
    simp only [lowerHead, le_refl, ite_true]
    omega
  simp only [lowerHead, ite_eq_right (show ¬ t ≤ firstHit p h by omega)]

lemma valid_lower {y : ℤ} (hp : Walk n (2*(k:ℤ)) y p) (hy : y ≤ 0) :
    Walk n 0 y (lowerHead k p) := by
  obtain ⟨he,ht⟩ := lower_hit hp hy
  refine ⟨?_, ?_, ?_, walk_lower hp.2.2.2 he⟩
  · simp [lowerHead,hp.1]
  · rw [lower_eq he ht, hp.2.1]
  · intro i hi
    rw [lower_eq he (by omega), hp.2.2.1 i hi]

lemma lower_signs {y : ℤ} (hp : Walk n (2*(k:ℤ)) y p)
    (hn : 2*R ≤ n) (hy : y ≤ 0) : signs R (lowerHead k p) ⊆ signs R p := by
  intro i hi
  obtain ⟨hi,hs⟩ := mem_signs.mp hi
  refine mem_signs.mpr ⟨hi,?_⟩
  by_cases h1 : firstHit p (k:ℤ) ≤ 2*i+1
  · rwa [lower_eq (lower_hit hp hy).1 h1] at hs
  have := positive_before hp.2.2.2 (show (k:ℤ) ≤ p 0 by rw [hp.1]; omega)
    (lt_of_not_ge h1) (by omega)
  omega

lemma reverse_disjoint {x y : ℤ} (hp : Walk n x y p)
    (hn : 2*R ≤ n) (hy : y ≤ 0) :
    Disjoint (signs R p) (signs R (reverseHead n p)) := by
  apply Finset.disjoint_left.mpr
  intro i h1 h2
  obtain ⟨hi,hpos⟩ := mem_signs.mp h1
  have hs := (mem_signs.mp h2).2
  by_cases ht : 2*i+1 ≤ lastZero n p
  · simp only [reverseHead, negSeg, ite_eq_left (And.intro (Nat.zero_le _) ht)] at hs
    omega
  have := negative_after hp.2.2.2 (by rw [hp.2.1]; exact hy)
    (lt_of_not_ge ht) (by omega)
  omega

lemma lower_last {y : ℤ} (hp : Walk n (2*(k:ℤ)) y p) (hy : y ≤ 0)
    {t : ℕ} (he : p t = 0) (htn : t ≤ n) :
    lastZero n (lowerHead k p) = lastZero n p := by
  have h1 (u : ℕ) (hu : p u = 0) (hu' : u ≤ n) :
      firstHit p (k:ℤ) ≤ u := by
    obtain ⟨v,_,hv,ev⟩ := crossing hp.2.2.2 (Nat.zero_le u) hu'
      (show (k:ℤ) ≤ p 0 by rw [hp.1]; omega) (by rw [hu]; omega)
    exact le_trans (hit_first ev).2 hv
  obtain ⟨h0,h2,h3⟩ := hit_last he htn
  have h4 := h1 _ h0 h3
  have h5 : lowerHead k p (lastZero n p) = 0 := by
    rw [lower_eq (lower_hit hp hy).1 h4, h0]
  obtain ⟨h6,h7,h8⟩ := hit_last h5 h3
  rw [lower_eq (lower_hit hp hy).1 (le_trans h4 h7)] at h6
  exact le_antisymm (hit_last h6 h8).2.1 h7

lemma reverse_lower_signs {y : ℤ} (hp : Walk n (2*(k:ℤ)) y p)
    (hy : y ≤ 0) (hn : 2*R ≤ n) {t : ℕ}
    (he : p t = 0) (htn : t ≤ n) :
    signs R (reverseHead n (lowerHead k p)) ⊆ signs R (reverseMiddle n p) := by
  intro i hi
  obtain ⟨hi,hpos⟩ := mem_signs.mp hi
  refine mem_signs.mpr ⟨hi,?_⟩
  simp only [reverseHead, reverseMiddle, lower_last hp hy he htn] at hpos ⊢
  by_cases ht : 2*i+1 < firstHit p 0
  · rw [negSeg, ite_eq_right (show ¬ (firstHit p 0 ≤ 2*i+1 ∧ 2*i+1 ≤ lastZero n p) by omega)]
    exact positive_before hp.2.2.2 (by rw [hp.1]; omega) ht (by omega)
  obtain ⟨hfirst,hprior⟩ := hit_first he
  obtain ⟨v,_,hv,ev⟩ := crossing hp.2.2.2 (Nat.zero_le (firstHit p 0)) (by omega)
    (show (k:ℤ) ≤ p 0 by rw [hp.1]; omega) (by rw [hfirst]; omega)
  have h2 := (hit_first ev).2
  have h3 : firstHit p (k:ℤ) ≤ 2*i+1 := by omega
  simp only [negSeg, lower_eq (lower_hit hp hy).1 h3, Nat.zero_le,
    le_of_not_gt ht, true_and] at hpos ⊢
  exact hpos

/-- A single sign index is selected before splitting into bridge lengths.
The last index is also used when f is everywhere false. -/
def GoodIndex (R : ℕ) (f : Block → Prop) (j : ℕ) : Prop :=
  j < R ∧ ¬f (range j) ∧ (f (range (j+1)) ∨ j+1 = R)

variable {f : Block → Prop}

lemma choose_index (hR : 0 < R) (hf : MonInt R f) : ∃ j, GoodIndex R f j := by
  by_cases h : f (range R)
  · let i := firstIndex (fun t => f (range t))
    obtain ⟨hi,hiR⟩ : f (range i) ∧ i ≤ R :=
      firstIndex_spec (fun t => f (range t)) h
    have hi0 : i ≠ 0 := by
      intro e
      rw [e, range_zero] at hi
      exact hf.2 ∅ ∅ (by simp) (by simp) (by simp) hi hi
    refine ⟨i-1, by omega, ?_, Or.inl ?_⟩
    · intro bad
      have hh : i ≤ i-1 := (firstIndex_spec (fun t => f (range t)) bad).2
      omega
    · rwa [show i-1+1 = i by omega]
  · refine ⟨R-1, by omega, ?_, Or.inr (by omega)⟩
    intro bad
    exact h (hf.1 _ _ (range_mono (by omega)) (by simp) bad)

lemma not_accepted (hf : MonInt R f) {S U : Block} (hu : U ⊆ range R)
    (hs : S ⊆ U) (h : ¬f U) : ¬f S :=
  fun e => h (hf.1 S U hs hu e)

lemma zero_bounds {x y : ℤ} (hp : Walk n x y p) (hx : 0 ≤ x) (hy : y ≤ 0) :
    p (firstHit p 0) = 0 ∧ p (lastZero n p) = 0 ∧
    firstHit p 0 ≤ lastZero n p ∧ lastZero n p ≤ n := by
  obtain ⟨t,_,ht,he⟩ := crossing hp.2.2.2 (Nat.zero_le n) le_rfl
    (show 0 ≤ p 0 by rw [hp.1]; exact hx) (by rw [hp.2.1]; exact hy)
  obtain ⟨h₁,h₂⟩ := hit_first he
  obtain ⟨h₃,h₄,h₅⟩ := hit_last he ht
  exact ⟨h₁,h₃,le_trans h₂ h₄,h₅⟩

lemma late_zero {x y : ℤ} (hp : Walk n x y p) (hy : y ≤ 0)
    (hn : 2*R ≤ n) (hf : MonInt R f) (hj : GoodIndex R f j)
    (hacc : f (signs R p)) : 2*j+1 ≤ lastZero n p := by
  by_contra! he
  apply hj.2.1
  refine hf.1 _ _ ?_ (range_mono hj.1.le) hacc
  intro i hi
  obtain ⟨hi,hpos⟩ := mem_signs.mp hi
  rw [mem_range]
  by_contra! h'
  have := negative_after hp.2.2.2 (by rw [hp.2.1]; exact hy)
    (t := 2*i+1) (by omega) (by omega)
  omega

lemma early_zero {x y : ℤ} (hp : Walk n x y p) (hx : 0 ≤ x)
    (hn : 2*R ≤ n) (hf : MonInt R f) (hj : GoodIndex R f j)
    (hfull : f (range (j+1))) (hna : ¬f (signs R p)) :
    firstHit p 0 ≤ 2*j+1 := by
  by_contra! he
  apply hna
  refine hf.1 _ _ ?_ (signs_sub _ _) hfull
  intro i hi
  have hij := mem_range.mp hi
  have hjR := hj.1
  refine mem_signs.mpr ⟨by omega, ?_⟩
  exact positive_before hp.2.2.2 (by rw [hp.1]; exact hx) (by omega) (by omega)

lemma full_of_any (hf : MonInt R f) (hj : GoodIndex R f j)
    {q : Trace} (ha : f (signs R q)) : f (range (j+1)) := by
  rcases hj.2.2 with he|he
  · exact he
  rw [he]
  exact hf.1 _ _ (signs_sub _ _) (by simp) ha

/-- B enters the part of C whose reversed bridge is accepted. -/
lemma map_B {y : ℤ} (hp : Walk n 0 y p) (hy : y ≤ 0) (hn : 2*R ≤ n)
    (hf : MonInt R f) (hj : GoodIndex R f j) (hacc : f (signs R p))
    (hneg : ¬0 < p (2*j+1)) :
    Walk n 0 y (reverseHead n p) ∧ 0 < reverseHead n p (2*j+1) ∧
    ¬f (signs R (reverseHead n p)) ∧
    f (signs R (reverseHead n (reverseHead n p))) := by
  obtain ⟨_,h0,_,h1⟩ := zero_bounds hp le_rfl hy
  have h2 := late_zero hp hy hn hf hj hacc
  refine ⟨valid_neg hp hp.1 h0 h1,?_,?_,?_⟩
  · have hc := hp.parity (2*j+1) (le_trans h2 h1)
    simp only [reverseHead, negSeg, ite_eq_left (And.intro (Nat.zero_le _) h2)]
    omega
  · exact hf.2 _ _ (signs_sub _ _) (signs_sub _ _) (reverse_disjoint hp hn hy) hacc
  · rwa [undo_head]

/-- A enters D when reversing from the first to the last zero gives acceptance. -/
lemma map_AD {y : ℤ} (hp : Walk n (2*(k:ℤ)) y p) (hy : y ≤ 0)
    (hn : 2*R ≤ n) (hf : MonInt R f) (hj : GoodIndex R f j)
    (hpos : 0 < p (2*j+1)) (hna : ¬f (signs R p))
    (hacc : f (signs R (reverseMiddle n p))) :
    Walk n (2*(k:ℤ)) y (reverseMiddle n p) ∧
    ¬0 < reverseMiddle n p (2*j+1) := by
  obtain ⟨h0,h1,_,h2⟩ := zero_bounds hp (by omega) hy
  have ht := early_zero hp (by omega) hn hf hj (full_of_any hf hj hacc) hna
  have hjR := hj.1
  have hu : 2*j+1 ≤ lastZero n p := by
    by_contra! hl
    have := negative_after hp.2.2.2 (by rw [hp.2.1]; exact hy) hl (by omega)
    omega
  refine ⟨valid_neg hp h0 h1 h2,?_⟩
  simp only [reverseMiddle, negSeg, ite_eq_left (And.intro ht hu)]
  omega

/-- All remaining A enter the part of C whose reversed bridge is rejected. -/
lemma map_AC (hp : Walk n (2*(k:ℤ)) (2*(R:ℤ)-n) p)
    (hn : 2*R ≤ n) (hk : 1 ≤ k) (hf : MonInt R f) (hj : GoodIndex R f j)
    (hpos : 0 < p (2*j+1)) (hna : ¬f (signs R p))
    (hrej : ¬f (signs R (reverseMiddle n p))) :
    Walk n 0 (2*(R:ℤ)-n) (lowerHead k p) ∧ 0 < lowerHead k p (2*j+1) ∧
    ¬f (signs R (lowerHead k p)) ∧ ¬f (signs R (reverseHead n (lowerHead k p))) := by
  have hy : 2*(R:ℤ)-n ≤ 0 := by omega
  obtain ⟨h0,_,h2,h3⟩ := zero_bounds hp (by omega) hy
  have hjR := hj.1
  have hu : 2*j+1 ≤ n := by omega
  have ht : firstHit p (k:ℤ) ≤ 2*j+1 := by
    rcases hj.2.2 with hf'|hj'
    · have ht0 := early_zero hp (by omega) hn hf hj hf' hna
      obtain ⟨t,_,ht,he⟩ := crossing hp.2.2.2 (Nat.zero_le (firstHit p 0))
        (le_trans h2 h3) (show (k:ℤ) ≤ p 0 by rw [hp.1]; omega) (by rw [h0]; omega)
      exact le_trans (hit_first he).2 (le_trans ht ht0)
    · have hs := hp.finish _ hu
      obtain ⟨t,_,ht,he⟩ := crossing hp.2.2.2 (Nat.zero_le (2*j+1))
        hu (show (k:ℤ) ≤ p 0 by rw [hp.1]; omega) (by omega)
      exact le_trans (hit_first he).2 ht
  refine ⟨valid_lower hp hy,?_,?_,?_⟩
  · rwa [lower_eq (lower_hit hp hy).1 ht]
  · exact not_accepted hf (signs_sub _ _) (lower_signs hp hn hy) hna
  · exact not_accepted hf (signs_sub _ _)
      (reverse_lower_signs hp hy hn h0 (le_trans h2 h3)) hrej

lemma count_eq (X : Finset Trace) (P : Trace → Prop) [DecidablePred P] :
    count X P = ((X.filter P).card : ℝ) := by
  unfold count
  apply congrArg (fun S : Finset Trace => (S.card : ℝ))
  ext p
  simp

lemma count_diff (X : Finset Trace) (P Q : Trace → Prop)
    [DecidablePred P] [DecidablePred Q] :
    count X P - count X Q =
    ((X.filter (fun p => P p ∧ ¬ Q p)).card : ℝ) -
    ((X.filter (fun p => Q p ∧ ¬ P p)).card : ℝ) := by
  have hp := card_filter_add_card_filter_not (s := X.filter P) Q
  have hq := card_filter_add_card_filter_not (s := X.filter Q) P
  simp only [filter_filter] at hp hq
  have e : X.filter (fun p => Q p ∧ P p) = X.filter (fun p => P p ∧ Q p) := by
    ext p
    simp [and_comm]
  rw [e] at hq
  have hp' := congrArg (fun m : ℕ => (m:ℝ)) hp
  have hq' := congrArg (fun m : ℕ => (m:ℝ)) hq
  push_cast at hp' hq'
  rw [count_eq X P, count_eq X Q]
  linarith only [hp', hq']

/-- The combined cardinal comparison, retaining the same witness j at every depth. -/
lemma bound_at (hn : 2*R ≤ n) (hk : 1 ≤ k)
    (hf : MonInt R f) (hj : GoodIndex R f j) :
    count (paths n 0 (2*(R:ℤ)-n)) (fun P => f (signs R P)) -
    count (paths n (2*(k:ℤ)) (2*(R:ℤ)-n)) (fun P => f (signs R P)) ≤
    count (paths n 0 (2*(R:ℤ)-n)) (fun P => 0 < P (2*j+1)) -
    count (paths n (2*(k:ℤ)) (2*(R:ℤ)-n)) (fun P => 0 < P (2*j+1)) := by
  let y := 2*(R:ℤ)-n
  have hy : y ≤ 0 := by dsimp [y]; omega
  let X := paths n 0 y
  let Y := paths n (2*(k:ℤ)) y
  let acc := fun p : Trace => f (signs R p)
  let pos := fun p : Trace => 0 < p (2*j+1)
  let A := Y.filter (fun p => pos p ∧ ¬acc p)
  let B := X.filter (fun p => acc p ∧ ¬pos p)
  let C := X.filter (fun p => pos p ∧ ¬acc p)
  let D := Y.filter (fun p => acc p ∧ ¬pos p)
  let am := fun p => acc (reverseMiddle n p)
  let ch := fun p => acc (reverseHead n p)
  have hB : B.card ≤ (C.filter ch).card := by
    apply card_le_card_of_injOn (reverseHead n)
    · intro p hp
      obtain ⟨hp,hacc,hneg⟩ := mem_filter.mp hp
      have hw : Walk n 0 y p := mem_paths.mp hp
      obtain ⟨hw',hpos,hna,hrev⟩ := map_B hw hy hn hf hj hacc hneg
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_paths.mpr hw', hpos, hna⟩, hrev⟩
    · intro p _ q _ e
      simpa only [undo_head] using congrArg (reverseHead n) e
  have hAD : (A.filter am).card ≤ D.card := by
    apply card_le_card_of_injOn (reverseMiddle n)
    · intro p hp
      obtain ⟨hp,hacc⟩ := mem_filter.mp hp
      obtain ⟨hp,hpos,hna⟩ := mem_filter.mp hp
      have hw : Walk n (2*(k:ℤ)) y p := mem_paths.mp hp
      obtain ⟨hw',hneg⟩ := map_AD hw hy hn hf hj hpos hna hacc
      exact mem_filter.mpr ⟨mem_paths.mpr hw', hacc, hneg⟩
    · intro p _ q _ e
      simpa only [undo_middle] using congrArg (reverseMiddle n) e
  have hAC : (A.filter fun p => ¬am p).card ≤ (C.filter fun p => ¬ch p).card := by
    apply card_le_card_of_injOn (lowerHead (k:ℤ))
    · intro p hp
      obtain ⟨hp,hrej⟩ := mem_filter.mp hp
      obtain ⟨hp,hpos,hna⟩ := mem_filter.mp hp
      have hw : Walk n (2*(k:ℤ)) y p := mem_paths.mp hp
      obtain ⟨hw',hpos',hna',hrev⟩ := map_AC hw hn hk hf hj hpos hna hrej
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_paths.mpr hw', hpos', hna'⟩, hrev⟩
    · intro p hp q hq e
      have hw1 : Walk n (2*(k:ℤ)) y p :=
        mem_paths.mp (mem_filter.mp (mem_filter.mp hp).1).1
      have hw2 : Walk n (2*(k:ℤ)) y q :=
        mem_paths.mp (mem_filter.mp (mem_filter.mp hq).1).1
      have e' := congrArg (lowerHead (k:ℤ)) e
      rwa [undo_lower p k (lower_hit hw1 hy).1, undo_lower q k (lower_hit hw2 hy).1] at e'
  have hcard : A.card + B.card ≤ C.card + D.card := by
    have ha := card_filter_add_card_filter_not (s := A) am
    have hc := card_filter_add_card_filter_not (s := C) ch
    omega
  have hreal : (A.card:ℝ) + B.card ≤ C.card + D.card := by exact_mod_cast hcard
  have hX : count X pos - count X acc = (C.card:ℝ) - B.card := count_diff X pos acc
  have hY : count Y pos - count Y acc = (A.card:ℝ) - D.card := count_diff Y pos acc
  change count X acc - count Y acc ≤ count X pos - count Y pos
  linarith only [hreal,hX,hY]

end Bridge

theorem bridge_bound {n R k : ℕ} (hn : 2*R ≤ n) (hR : 0 < R)
    (hk : 1 ≤ k) (_hkR : k ≤ R) (f : Block → Prop) (hf : MonInt R f) :
    ∃ j < R,
    count (paths n 0 (2*(R:ℤ)-n)) (fun P => f (signs R P)) -
    count (paths n (2*(k:ℤ)) (2*(R:ℤ)-n)) (fun P => f (signs R P)) ≤
    count (paths n 0 (2*(R:ℤ)-n)) (fun P => 0 < P (2*j+1)) -
    count (paths n (2*(k:ℤ)) (2*(R:ℤ)-n)) (fun P => 0 < P (2*j+1)) := by
  obtain ⟨j,hj⟩ := Bridge.choose_index hR hf
  exact ⟨j,hj.1,Bridge.bound_at hn hk hf hj⟩

end Deep
end

/- ===== 11. Family ===== -/

/-
Finite intersecting shadows, at all depths and without an asymptotic hypothesis.
The all-parameter maximum is formalized in 'exact_shadow_maximum'.
The objective with several nonnegative weights is in 'weighted_dominance'.
-/

noncomputable section
open Finset
open scoped Classical
namespace Deep

namespace Score

variable {n R k : ℕ}

def payoff (n R k : ℕ) (χ : Trace → Prop) : ℝ :=
  count (paths n 0 (2*(R:ℤ)-n)) χ -
  count (paths n (2*(k:ℤ)) (2*(R:ℤ)-n)) χ

def ratio (n R k : ℕ) (S : Block) : ℝ :=
  1 - ((fibre n R (2*(k:ℤ)) S).card : ℝ) / (fibre n R 0 S).card

lemma decompose (n R : ℕ) (a : ℤ) (χ : Trace → Prop) :
    count (paths n a (2*(R:ℤ)-n)) χ =
    ∑ S ∈ (range R).powerset, count (fibre n R a S) χ := by
  have h : ∀ P ∈ paths n a (2*(R:ℤ)-n), signs R P ∈ (range R).powerset :=
    fun P _ => mem_powerset.mpr (signs_sub R P)
  simp only [← Heat.sum_count, fibre]
  exact (sum_fiberwise_of_maps_to h _).symm

lemma zero_pos (hn : 2*R ≤ n) {S : Block} (hs : S ∈ (range R).powerset) :
    0 < ((fibre n R 0 S).card : ℝ) := by
  have he : (fibre n R 0 S).Nonempty := ⟨_,Sync.zig_mem hn (mem_powerset.mp hs)⟩
  exact_mod_cast card_pos.mpr he

lemma majorize (hn : 2*R ≤ n) (k : ℕ) (χ : Trace → Prop)
    (hc : ∀ P Q, P ≤ Q → χ P → χ Q) :
    payoff n R k χ ≤
      ∑ S ∈ (range R).powerset, ratio n R k S * count (fibre n R 0 S) χ := by
  rw [payoff,decompose n R 0 χ,decompose n R _ χ,← sum_sub_distrib]
  apply sum_le_sum
  intro S hs
  rw [ratio, sub_mul,one_mul,div_mul_eq_mul_div]
  exact sub_le_sub_left ((div_le_iff₀ (zero_pos hn hs)).mpr (by
    rw [mul_comm (count _ _)]
    exact fibre_order S χ hc)) _

lemma signs_count (a : ℤ) (S : Block) (f : Block → Prop) :
    count (fibre n R a S) (fun P => f (signs R P)) =
      ((fibre n R a S).card:ℝ) * (if f S then 1 else 0) := by
  rw [← Heat.sum_count]
  calc
    _ = ∑ _P ∈ fibre n R a S, if f S then (1:ℝ) else 0 := by
      apply sum_congr rfl
      intro P hp
      simp only [(mem_fibre.mp hp).2]
    _ = _ := by rw [sum_const,nsmul_eq_mul]

lemma representation (hn : 2*R ≤ n) (k : ℕ) (f : Block → Prop) :
    payoff n R k (fun P => f (signs R P)) =
      ∑ S ∈ (range R).powerset, ratio n R k S *
        ((fibre n R 0 S).card * (if f S then (1:ℝ) else 0)) := by
  rw [payoff,decompose n R 0 _,decompose n R _ _,← sum_sub_distrib]
  apply sum_congr rfl
  intro S hs
  rw [signs_count,signs_count,ratio,sub_mul,one_mul,← mul_assoc,
    div_mul_cancel₀ _ (zero_pos hn hs).ne']

lemma rearrange (n R : ℕ) (K : Finset ℕ) (w : ℕ → ℝ) (g : Block → ℝ) :
    (∑ k ∈ K, w k * ∑ S ∈ (range R).powerset, ratio n R k S * g S) =
    ∑ S ∈ (range R).powerset, (∑ k ∈ K, w k * ratio n R k S) * g S := by
  simp only [mul_sum, sum_mul, mul_assoc]
  exact sum_comm

theorem coupled_bound (hn : 2*R ≤ n) (hR : 0 < R) (χ : Trace → Prop)
    (hc : ∀ P Q, P ≤ Q → χ P → χ Q)
    (ho : ∀ P Q, Walk n 0 (2*(R:ℤ)-n) P → Walk n 0 (2*(R:ℤ)-n) Q →
      P ≤ -Q → χ P → ¬ χ Q)
    (K : Finset ℕ) (w : ℕ → ℝ) (hk : ∀ k ∈ K, 1 ≤ k) (hw : ∀ k ∈ K, 0 ≤ w k) :
    ∃ j < R, (∑ k ∈ K, w k * payoff n R k χ) ≤
       ∑ k ∈ K, w k * payoff n R k (fun P => 0 < P (2*j+1)) := by
  let W (S : Block) := ∑ k ∈ K, w k * ratio n R k S
  obtain ⟨x,hx,hbound⟩ := Sync.support hn χ W
  let f (S : Block) := χ (x S)
  have hf : MonInt R f := Sync.sample hx χ hc ho
  obtain ⟨j,hj⟩ := Bridge.choose_index hR hf
  refine ⟨j,hj.1,?_⟩
  calc
    _ ≤ ∑ k ∈ K, w k * ∑ S ∈ (range R).powerset,
        ratio n R k S * count (fibre n R 0 S) χ :=
        sum_le_sum fun k h => mul_le_mul_of_nonneg_left (majorize hn k χ hc) (hw k h)
    _ ≤ ∑ k ∈ K, w k * payoff n R k (fun P => f (signs R P)) := by
        simp_rw [representation hn]
        rw [rearrange n R K w (fun S => count (fibre n R 0 S) χ),
            rearrange n R K w (fun S => ((fibre n R 0 S).card:ℝ) * (if f S then 1 else 0))]
        exact hbound
    _ ≤ _ := sum_le_sum fun k h =>
        mul_le_mul_of_nonneg_left (Bridge.bound_at hn (hk k h) hf hj) (hw k h)

end Score
end Deep

namespace Deep

/-- Depth beyond R is a convenient way to give a positive reward to size. -/
def gain (n R k : ℕ) (F : Fam) : ℝ :=
  (F.card:ℝ) - if k ≤ R then ((shad n (R-k) F).card:ℝ) else 0

namespace Score
variable {n R k j : ℕ} {F : Fam}

lemma vanished (hk : R < k) :
    paths n (2*(k:ℤ)) (2*(R:ℤ)-n) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro P hp
  have h := mem_paths.mp hp
  have hl := h.finish 0 (Nat.zero_le n)
  rw [h.1] at hl
  omega

lemma shifted_gain (hn : 2*R ≤ n) (hF : F ⊆ layer n R) (hs : Shifted n R F) (k : ℕ) :
    gain n R k F = payoff n R k (accepts n F) := by
  unfold gain payoff
  rw [(count_accepts hn (Nat.zero_le R) hF hs).1]
  split
  · exact congrArg _ (count_accepts hn ‹k ≤ R› hF hs).2.symm
  · rw [vanished (by omega : R < k)]
    simp [count]

lemma maj_gain (hn : 2*R ≤ n) (hj : j < R) (k : ℕ) :
    gain n R k (majority n R j) = payoff n R k (fun P => 0 < P (2*j+1)) := by
  unfold gain payoff
  rw [(count_majority hn hj (Nat.zero_le R)).1]
  split
  · exact congrArg _ (count_majority hn hj ‹k ≤ R›).2.symm
  · rw [vanished (by omega : R < k)]
    simp [count]

end Score

/-- Any finite nonnegative real linear combination of shadow gains is
    maximized by one of the R families defined by a strict majority in
    an odd initial segment. There is no lower bound on R other than R ≥ 1. -/
theorem weighted_dominance {n R : ℕ} (hn : 2*R ≤ n) (hR : 0 < R)
    (K : Finset ℕ) (w : ℕ → ℝ) (hk : ∀ k ∈ K, 1 ≤ k) (hw : ∀ k ∈ K, 0 ≤ w k)
    (F : Fam) (hF : F ⊆ layer n R) (hi : Inter F) :
    ∃ j < R, (∑ k ∈ K, w k * gain n R k F) ≤
       ∑ k ∈ K, w k * gain n R k (majority n R j) := by
  obtain ⟨G,hG,hcard,hint,hs,hsh⟩ := shift_family_all F hF hi
  obtain ⟨j,hj,hbound⟩ := Score.coupled_bound hn hR (accepts n G)
    (fun _ _ h => accepts_mono h)
    (fun _ _ hp hq h => accepts_opp hG hint hs hp hq h) K w hk hw
  refine ⟨j,hj,?_⟩
  calc
    _ ≤ ∑ k ∈ K, w k * gain n R k G := by
      refine sum_le_sum fun k h => mul_le_mul_of_nonneg_left ?_ (hw k h)
      unfold gain
      rw [hcard]
      apply sub_le_sub_left
      split
      · exact_mod_cast hsh (R-k)
      · exact le_rfl
    _ ≤ _ := by
      simp_rw [Score.shifted_gain hn hG hs,Score.maj_gain hn hj]
      exact hbound

def score (n R k : ℕ) (F : Fam) : ℤ :=
  (F.card:ℤ) - (shad n (R-k) F).card

/-- The single-depth assertion, with an integer difference of cardinalities. -/
theorem shadow_bound {n R k : ℕ} (hn : 2*R ≤ n) (hk : 1 ≤ k) (hkr : k ≤ R)
    (F : Fam) (hF : F ⊆ layer n R) (hi : Inter F) :
    ∃ j < R, score n R k F ≤ score n R k (majority n R j) := by
  obtain ⟨j,hj,h⟩ := weighted_dominance hn (by omega : 0 < R)
    {k} (fun _ => 1) (by simpa) (by simp) F hF hi
  simp only [gain,ite_eq_left hkr,sum_singleton,one_mul] at h
  refine ⟨j,hj,?_⟩
  unfold score
  exact_mod_cast h

/-- The maximum over all intersecting families and the maximum over an
    explicit finite list exist and are exactly the same integer. -/
theorem exact_shadow_maximum {n R k : ℕ} (hn : 2*R ≤ n)
    (hk : 1 ≤ k) (hkr : k ≤ R) :
    ∃ M : ℤ,
      IsGreatest {z : ℤ | ∃ F : Fam, F ⊆ layer n R ∧ Inter F ∧ z = score n R k F} M ∧
      IsGreatest {z : ℤ | ∃ j < R, z = score n R k (majority n R j)} M := by
  let val := fun j => score n R k (majority n R j)
  obtain ⟨j,hj,hm⟩ := exists_max_image (range R) val ⟨0,mem_range.mpr (by omega)⟩
  have hg := majority_good hn (mem_range.mp hj)
  refine ⟨val j,⟨⟨majority n R j,hg.1,hg.2.1,rfl⟩,?_⟩,
    ⟨⟨j,mem_range.mp hj,rfl⟩,?_⟩⟩
  · rintro _ ⟨F,hF,hi,rfl⟩
    obtain ⟨a,ha,h⟩ := shadow_bound hn hk hkr F hF hi
    exact h.trans (hm a (mem_range.mpr ha))
  · rintro _ ⟨a,ha,rfl⟩
    exact hm a (mem_range.mpr ha)

end Deep

#print axioms Deep.weighted_dominance
#print axioms Deep.shadow_bound
#print axioms Deep.exact_shadow_maximum
end

/- ===== 12. Votes ===== -/

/-
Explicit binomial sums for the majority families and all their shadows.
The block for index j has 2*j+1 elements in the zero-based convention.
-/

noncomputable section
open Finset
open scoped Classical
namespace Deep

namespace Maj

/-- Split a set at the block boundary. The side condition on q prevents
natural subtraction from turning a negative lower binomial index into zero. -/
theorem pref_card {n m b q : ℕ} (hm : m ≤ n) (hq : q ≤ b) :
    ((layer n b).filter (fun X => pref X m = q)).card =
      m.choose q * (n-m).choose (b-q) := by
  let L := range m
  let U := range n \ L
  let D := powersetCard q L ×ˢ powersetCard (b-q) U
  have sub : L ⊆ range n := range_mono hm
  have side : ∀ X ∈ D, ((X.1 ∪ X.2) ∩ L, (X.1 ∪ X.2) \ L) = X := by
    intro X hx
    obtain ⟨hl,hr⟩ := mem_product.mp hx
    have inc := (mem_powersetCard.mp hl).1
    have exc := (mem_powersetCard.mp hr).1
    apply Prod.ext
    · ext i
      change i ∈ (X.1 ∪ X.2) ∩ L ↔ i ∈ X.1
      constructor
      · intro hi
        obtain ⟨hi,h⟩ := mem_inter.mp hi
        exact (mem_union.mp hi).elim id (fun e => False.elim ((mem_sdiff.mp (exc e)).2 h))
      · intro hi
        exact mem_inter.mpr ⟨mem_union.mpr (.inl hi),inc hi⟩
    · ext i
      change i ∈ (X.1 ∪ X.2) \ L ↔ i ∈ X.2
      constructor
      · intro hi
        obtain ⟨hi,h⟩ := mem_sdiff.mp hi
        exact (mem_union.mp hi).elim (fun e => False.elim (h (inc e))) id
      · intro hi
        exact mem_sdiff.mpr ⟨mem_union.mpr (.inr hi),(mem_sdiff.mp (exc hi)).2⟩
  have cD : D.card = m.choose q * (n-m).choose (b-q) := by
    unfold D
    rw [card_product, card_powersetCard, card_powersetCard]
    simp only [U, card_sdiff_of_subset sub, L, card_range]
  rw [← cD]
  refine card_bij' (fun A _ => (A ∩ L, A \ L)) (fun X _ => X.1 ∪ X.2)
    ?_ ?_ ?_ side
  · intro A hA
    obtain ⟨hA,he⟩ := mem_filter.mp hA
    obtain ⟨hs,hc⟩ := mem_layer.mp hA
    change (A ∩ L).card = q at he
    refine mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right,he⟩,
      mem_powersetCard.mpr ⟨?_,?_⟩⟩
    · intro x hx
      obtain ⟨ha,hl⟩ := mem_sdiff.mp hx
      exact mem_sdiff.mpr ⟨hs ha,hl⟩
    · have add := card_inter_add_card_sdiff A L
      change (A \ L).card = b-q
      omega
  · intro X hx
    obtain ⟨hl,hr⟩ := mem_product.mp hx
    obtain ⟨sl,cl⟩ := mem_powersetCard.mp hl
    obtain ⟨sr,cr⟩ := mem_powersetCard.mp hr
    have hd : Disjoint X.1 X.2 := by
      refine disjoint_left.mpr ?_
      intro z hz hz'
      exact (mem_sdiff.mp (sr hz')).2 (sl hz)
    refine mem_filter.mpr ⟨mem_layer.mpr ⟨union_subset (sl.trans sub) ?_,?_⟩,?_⟩
    · intro z hz
      exact (mem_sdiff.mp (sr hz)).1
    · rw [card_union_of_disjoint hd, cl, cr]
      omega
    · have he : (X.1 ∪ X.2) ∩ L = X.1 := congrArg Prod.fst (side X hx)
      change ((X.1 ∪ X.2) ∩ L).card = q
      rw [he,cl]
  · intro A _
    ext z
    simp only [mem_union,mem_inter,mem_sdiff]
    tauto

/-- A tail sum of hypergeometric counts, in the zero-based notation
of majority and Maj.level. -/
def votes (n R k j : ℕ) : ℕ :=
  ∑ q ∈ Icc (j+1-k) (R-k), (2*j+1).choose q * (n-(2*j+1)).choose (R-k-q)

theorem level_card {n R k j : ℕ} (hn : 2*R ≤ n) (hj : j < R) :
    (level n R k j).card = votes n R k j := by
  let s := layer n (R-k)
  let t := Icc (j+1-k) (R-k)
  let g : Block → ℕ := fun A => pref A (2*j+1)
  have he : level n R k j = s.filter (fun A => g A ∈ t) := by
    ext A
    simp only [level,s,g,t,mem_filter,mem_Icc]
    have bound : pref A (2*j+1) ≤ A.card := card_le_card inter_subset_left
    apply and_congr_right
    intro hA
    have hc := (mem_layer.mp hA).2
    omega
  rw [he,← sum_card_fiberwise_eq_card_filter]
  refine sum_congr rfl ?_
  intro q hq
  exact pref_card (by omega) (mem_Icc.mp hq).2

end Maj

/-- Number of members of a block majority family. -/
theorem majority_card {n R j : ℕ} (hn : 2*R ≤ n) (hj : j < R) :
    (majority n R j).card =
      ∑ q ∈ Icc (j+1) R, (2*j+1).choose q * (n-(2*j+1)).choose (R-q) := by
  simpa [Maj.at_zero,Maj.votes] using Maj.level_card (k:=0) hn hj

/-- Number of members of its depth-k shadow. -/
theorem majority_shadow_card {n R k j : ℕ}
    (hn : 2*R ≤ n) (hj : j < R) (hk : k ≤ R) :
    (shad n (R-k) (majority n R j)).card =
      ∑ q ∈ Icc (j+1-k) (R-k), (2*j+1).choose q * (n-(2*j+1)).choose (R-k-q) := by
  rw [Maj.shadow_level hn hj hk]
  exact Maj.level_card hn hj

end Deep
end

/- ===== 13. Explicit ===== -/

noncomputable section
open Finset
namespace Deep

/-- Closed finite formula for the optimum.  Index j = 0,...,R-1 corresponds
to majority on a block of size 2*j+1. Both binomial sums are natural
numbers; their difference is taken in the integers. -/
def candidate (n R k j : ℕ) : ℤ :=
  ((∑ q ∈ Icc (j+1) R,
    (2*j+1).choose q * (n-(2*j+1)).choose (R-q) : ℕ) : ℤ)
  - ((∑ q ∈ Icc (j+1-k) (R-k),
    (2*j+1).choose q * (n-(2*j+1)).choose (R-k-q) : ℕ) : ℤ)

lemma score_majority {n R k j : ℕ} (hn : 2*R ≤ n) (hj : j < R) (hk : k ≤ R) :
    score n R k (majority n R j) = candidate n R k j := by
  unfold score candidate
  rw [majority_card hn hj,majority_shadow_card hn hj hk]

/-- Li and Wu's quantity g(n,r,k), with R = r+1.  Covers all n ≥ 2R and
the full depth range 1 ≤ k ≤ R. The two sets have the same greatest
integer: one ranges over all intersecting families and the other over
R values given solely by binomial sums. -/
theorem explicit_shadow_maximum {n R k : ℕ} (hn : 2*R ≤ n)
    (hk : 1 ≤ k) (hkr : k ≤ R) :
    ∃ M : ℤ,
      IsGreatest {z : ℤ | ∃ F : Fam, F ⊆ layer n R ∧ Inter F ∧ z = score n R k F} M ∧
      IsGreatest {z : ℤ | ∃ j < R, z = candidate n R k j} M := by
  obtain ⟨M,hF,⟨⟨j,hj,he⟩,hb⟩⟩ := exact_shadow_maximum hn hk hkr
  refine ⟨M,hF,⟨⟨j,hj,he.trans (score_majority hn hj hkr)⟩,?_⟩⟩
  rintro _ ⟨i,hi,rfl⟩
  exact hb ⟨i,hi,(score_majority hn hi hkr).symm⟩

end Deep

#print axioms Deep.explicit_shadow_maximum
end

/- ===== 14. StrictBridge ===== -/

/-
Strictness of the signed-bridge comparison. A bridge whose sole positive
odd sign is the chosen index cannot occur in either image when that
singleton is rejected. This is a separate supplement to Bridge.lean.
-/

noncomputable section
open Finset
open scoped Classical
namespace Deep
namespace StrictBridge
open Bridge

variable {n R k j : ℕ} {f : Block → Prop} {p : Trace}

/-- The bridge of length 2*j+2 with all even heights zero and only its
last odd height positive, followed by all remaining down steps first. -/
def witness (n R j : ℕ) (s : ℕ) : ℤ :=
  if n < s then 0
  else if s ≤ 2*j then -((s:ℤ) % 2)
  else if s = 2*j+1 then 1
  else if s ≤ n-R+j+1 then 2*(j:ℤ)+2-s
  else (s:ℤ)+2*R-2*n

lemma witness_walk (hn : 2*R ≤ n) (hj : j < R) :
    Walk n 0 (2*(R:ℤ)-n) (witness n R j) := by
  refine ⟨?_,?_,?_,?_⟩
  · simp [witness]
  · unfold witness
    split_ifs <;> omega
  · intro i hi
    simp only [witness,ite_eq_left hi]
  · intro i hi
    simp only [witness,ite_eq_right (show ¬ (n < i+1) by omega),
      ite_eq_right (show ¬ (n < i) by omega)]
    split_ifs <;> omega

lemma witness_peak (hn : 2*R ≤ n) (hj : j < R) :
    witness n R j (2*j+1) = 1 := by
  unfold witness
  split_ifs <;> omega

lemma witness_high (hn : 2*R ≤ n) {s : ℕ} (hs : 0 < witness n R j s) :
    s = 2*j+1 := by
  unfold witness at hs
  split_ifs at hs <;> omega

lemma witness_signs (hn : 2*R ≤ n) (hj : j < R) :
    signs R (witness n R j) = {j} := by
  ext i
  rw [mem_signs, mem_singleton]
  constructor
  · rintro ⟨_,h⟩
    have := witness_high hn h
    omega
  · rintro rfl
    exact ⟨hj,by rw [witness_peak hn hj]; omega⟩

lemma witness_last (hn : 2*R ≤ n) (hj : j < R) (hs : 2*R < n ∨ j+1 = R) :
    lastZero n (witness n R j) = 2*j+2 := by
  have e : witness n R j (2*j+2) = 0 := by
    unfold witness
    split_ifs <;> omega
  obtain ⟨he,h1,h2⟩ := hit_last e (show 2*j+2 ≤ n by omega)
  generalize lastZero n (witness n R j) = m at he h1 h2 ⊢
  unfold witness at he
  split_ifs at he <;> omega

lemma reversed_witness (hn : 2*R ≤ n) (hj : j < R)
    (hs : 2*R < n ∨ j+1 = R) :
    signs R (reverseHead n (witness n R j)) ⊆ range j := by
  intro i hi
  obtain ⟨_,hp⟩ := mem_signs.mp hi
  rw [mem_range]
  simp only [reverseHead, witness_last hn hj hs, negSeg] at hp
  split at hp
  · by_contra! h
    have e : i = j := by omega
    subst i
    rw [witness_peak hn hj] at hp
    omega
  · have := witness_high hn hp
    omega

lemma not_lower_image (hn : 2*R ≤ n) (hj : j < R) (hk : 1 ≤ k)
    (hf : MonInt R f) (he : 1 < k ∨ f (range (j+1)))
    (hp : Walk n (2*(k:ℤ)) (2*(R:ℤ)-n) p) (hna : ¬ f (signs R p)) :
    lowerHead (k:ℤ) p ≠ witness n R j := by
  intro eq
  obtain ⟨hh,ht⟩ := lower_hit hp (by omega)
  have hhit : witness n R j (firstHit p k) = k := by
    rw [←eq, lower_eq hh le_rfl,hh]
  have htime := witness_high hn (show 0 < witness n R j (firstHit p k) by omega)
  rw [htime,witness_peak hn hj] at hhit
  have hfull : f (range (j+1)) := he.resolve_left (by omega)
  apply hna
  refine hf.1 _ _ ?_ (signs_sub _ _) hfull
  intro i hi
  have hij := mem_range.mp hi
  refine mem_signs.mpr ⟨by omega,?_⟩
  by_cases e : i = j
  · subst i
    rw [htime] at hh
    omega
  have := positive_before hp.2.2.2 (show (k:ℤ) ≤ p 0 by rw [hp.1]; omega)
    (t := 2*i+1) (by omega) (by omega)
  omega

lemma strict_at (hn : 2*R ≤ n) (hk : 1 ≤ k)
    (hf : MonInt R f) (hj : GoodIndex R f j)
    (hs : 2*R < n ∨ j+1 = R) (he : 1 < k ∨ f (range (j+1)))
    (hsing : ¬ f {j}) :
    count (paths n 0 (2*(R:ℤ)-n)) (fun P => f (signs R P)) -
    count (paths n (2*(k:ℤ)) (2*(R:ℤ)-n)) (fun P => f (signs R P)) <
    count (paths n 0 (2*(R:ℤ)-n)) (fun P => 0 < P (2*j+1)) -
    count (paths n (2*(k:ℤ)) (2*(R:ℤ)-n)) (fun P => 0 < P (2*j+1)) := by
  let y := 2*(R:ℤ)-n
  have hy : y ≤ 0 := by dsimp [y]; omega
  let X := paths n 0 y
  let Y := paths n (2*(k:ℤ)) y
  let acc := fun p : Trace => f (signs R p)
  let pos := fun p : Trace => 0 < p (2*j+1)
  let A := Y.filter (fun p => pos p ∧ ¬acc p)
  let B := X.filter (fun p => acc p ∧ ¬pos p)
  let C := X.filter (fun p => pos p ∧ ¬acc p)
  let D := Y.filter (fun p => acc p ∧ ¬pos p)
  let am := fun p => acc (reverseMiddle n p)
  let ch := fun p => acc (reverseHead n p)
  have hB : B.card ≤ (C.filter ch).card := by
    apply card_le_card_of_injOn (reverseHead n)
    · intro p hp
      obtain ⟨hp,hacc,hneg⟩ := mem_filter.mp hp
      have hw : Walk n 0 y p := mem_paths.mp hp
      obtain ⟨hw',hpos,hna,hrev⟩ := map_B hw hy hn hf hj hacc hneg
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_paths.mpr hw', hpos, hna⟩, hrev⟩
    · intro p _ q _ e
      simpa only [undo_head] using congrArg (reverseHead n) e
  have hAD : (A.filter am).card ≤ D.card := by
    apply card_le_card_of_injOn (reverseMiddle n)
    · intro p hp
      obtain ⟨hp,hacc⟩ := mem_filter.mp hp
      obtain ⟨hp,hpos,hna⟩ := mem_filter.mp hp
      have hw : Walk n (2*(k:ℤ)) y p := mem_paths.mp hp
      obtain ⟨hw',hneg⟩ := map_AD hw hy hn hf hj hpos hna hacc
      exact mem_filter.mpr ⟨mem_paths.mpr hw', hacc, hneg⟩
    · intro p _ q _ e
      simpa only [undo_middle] using congrArg (reverseMiddle n) e
  let w := witness n R j
  have hwC : w ∈ C.filter fun p => ¬ch p := by
    have hpos : pos w := by
      change 0 < witness n R j (2*j+1)
      rw [witness_peak hn hj.1]
      omega
    have hna : ¬acc w := by
      change ¬ f (signs R (witness n R j))
      rwa [witness_signs hn hj.1]
    have hrev : ¬ch w :=
      not_accepted hf (range_mono hj.1.le) (reversed_witness hn hj.1 hs) hj.2.1
    exact mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_paths.mpr (witness_walk hn hj.1), hpos, hna⟩,hrev⟩
  have hAC : (A.filter fun p => ¬am p).card < (C.filter fun p => ¬ch p).card := by
    refine lt_of_le_of_lt ?_ (Finset.card_erase_lt_of_mem hwC)
    apply card_le_card_of_injOn (lowerHead (k:ℤ))
    · intro p hp
      obtain ⟨hp,hrej⟩ := mem_filter.mp hp
      obtain ⟨hp,hpos,hna⟩ := mem_filter.mp hp
      have hw : Walk n (2*(k:ℤ)) y p := mem_paths.mp hp
      obtain ⟨hw',hpos',hna',hrev⟩ := map_AC hw hn hk hf hj hpos hna hrej
      exact mem_erase.mpr ⟨not_lower_image hn hj.1 hk hf he hw hna,
        mem_filter.mpr ⟨mem_filter.mpr ⟨mem_paths.mpr hw', hpos', hna'⟩, hrev⟩⟩
    · intro p hp q hq e
      have hw1 : Walk n (2*(k:ℤ)) y p :=
        mem_paths.mp (mem_filter.mp (mem_filter.mp hp).1).1
      have hw2 : Walk n (2*(k:ℤ)) y q :=
        mem_paths.mp (mem_filter.mp (mem_filter.mp hq).1).1
      have e' := congrArg (lowerHead (k:ℤ)) e
      rwa [undo_lower p k (lower_hit hw1 hy).1, undo_lower q k (lower_hit hw2 hy).1] at e'
  have hcard : A.card + B.card < C.card + D.card := by
    have ha := card_filter_add_card_filter_not (s := A) am
    have hc := card_filter_add_card_filter_not (s := C) ch
    omega
  have hreal : (A.card:ℝ) + B.card < C.card + D.card := by exact_mod_cast hcard
  have hX : count X pos - count X acc = (C.card:ℝ) - B.card := count_diff X pos acc
  have hY : count Y pos - count Y acc = (A.card:ℝ) - D.card := count_diff Y pos acc
  change count X acc - count Y acc < count X pos - count Y pos
  linarith only [hreal,hX,hY]

lemma singleton_coordinate (hf : MonInt R f) (hj : j < R) (hs : f {j}) :
    ∀ S ⊆ range R, f S ↔ j ∈ S := by
  intro S hS
  constructor
  · intro h
    by_contra e
    have hd : Disjoint {j} S := by
      apply disjoint_left.mpr
      intro x hx
      rw [mem_singleton.mp hx]
      exact e
    exact hf.2 _ _ (by simpa using hj) hS hd hs h
  · intro h
    exact hf.1 _ _ (singleton_subset_iff.mpr h) hS hs

end StrictBridge

/-- In the finite Li--Wu range a sign function doing at least as
well as every coordinate must itself be a coordinate. -/
theorem bridge_optimal_coordinate {n R k : ℕ} (hn : 2*R < n) (hR : 0 < R)
    (hk : 2 ≤ k) (f : Block → Prop) (hf : MonInt R f)
    (hopt : ∀ j < R,
      count (paths n 0 (2*(R:ℤ)-n)) (fun P => 0 < P (2*j+1)) -
      count (paths n (2*(k:ℤ)) (2*(R:ℤ)-n)) (fun P => 0 < P (2*j+1)) ≤
      count (paths n 0 (2*(R:ℤ)-n)) (fun P => f (signs R P)) -
      count (paths n (2*(k:ℤ)) (2*(R:ℤ)-n)) (fun P => f (signs R P))) :
    ∃ j < R, ∀ S ⊆ range R, f S ↔ j ∈ S := by
  obtain ⟨j,hj⟩ := Bridge.choose_index hR hf
  have hs : f {j} := by
    by_contra h
    exact not_lt_of_ge (hopt j hj.1)
      (StrictBridge.strict_at hn.le (by omega) hf hj (Or.inl hn) (Or.inl (by omega)) h)
  exact ⟨j,hj.1,StrictBridge.singleton_coordinate hf hj.1 hs⟩

end Deep
end

/- ===== 15. Decreasing ===== -/

noncomputable section
open Finset
open scoped Classical
namespace Deep

open Bridge StrictBridge

/-- Earlier majority coordinates are strictly larger when n > 2R.
Flip the prefix through the last zero. The singleton-sign witness
at i cannot be in the image of a path whose j-th sign is positive. -/
theorem majority_decreasing {n R i j : ℕ} (hn : 2*R < n)
    (hij : i < j) (hj : j < R) :
    (majority n R j).card < (majority n R i).card := by
  have hi := hij.trans hj
  let y := 2*(R:ℤ)-n
  have hy : y ≤ 0 := by dsimp [y]; omega
  let X := paths n 0 y
  let I := fun p : Trace => 0 < p (2*i+1)
  let J := fun p : Trace => 0 < p (2*j+1)
  let B := X.filter fun p => J p ∧ ¬ I p
  let C := X.filter fun p => I p ∧ ¬ J p
  let w := witness n R i
  have hw : w ∈ C := by
    have hp : I w := by
      change 0 < witness n R i (2*i+1)
      rw [witness_peak hn.le hi]
      omega
    exact mem_filter.mpr ⟨mem_paths.mpr (witness_walk hn.le hi),hp,
      fun h => by have := witness_high hn.le h; omega⟩
  have hinj : B.card < C.card := by
    refine lt_of_le_of_lt ?_ (card_erase_lt_of_mem hw)
    apply card_le_card_of_injOn (reverseHead n)
    · intro p hp
      obtain ⟨hp,hpos,hneg⟩ := mem_filter.mp hp
      have h : Walk n 0 y p := mem_paths.mp hp
      change 0 < p (2*j+1) at hpos
      change ¬ 0 < p (2*i+1) at hneg
      obtain ⟨_,h0,_,h1⟩ := zero_bounds h le_rfl hy
      have ht : 2*j+1 ≤ lastZero n p := by
        by_contra! he
        have := negative_after h.2.2.2 (by rw [h.2.1]; exact hy) he (by omega)
        omega
      have hs : 2*i+1 ≤ lastZero n p := by omega
      have hne : reverseHead n p ≠ w := by
        intro e
        have hh : j ∈ signs R (reverseHead n w) := by
          rw [← e,undo_head]
          exact mem_signs.mpr ⟨hj,hpos⟩
        exact hij.not_ge (mem_range.mp (reversed_witness hn.le hi (.inl hn) hh)).le
      refine mem_erase.mpr ⟨hne,mem_filter.mpr
        ⟨mem_paths.mpr (valid_neg h h.1 h0 h1),?_,?_⟩⟩
      · have hc := h.parity (2*i+1) (hs.trans h1)
        simp only [I,reverseHead,negSeg,ite_eq_left (And.intro (Nat.zero_le _) hs)]
        omega
      · simp only [J,reverseHead,negSeg,ite_eq_left (And.intro (Nat.zero_le _) ht)]
        omega
    · intro p _ q _ e
      simpa only [undo_head] using congrArg (reverseHead n) e
  have hh : count X J < count X I := by
    apply sub_pos.mp
    rw [count_diff X I J]
    exact sub_pos.mpr (by exact_mod_cast hinj)
  rw [(count_majority hn.le hj (Nat.zero_le R)).1,
    (count_majority hn.le hi (Nat.zero_le R)).1] at hh
  exact_mod_cast hh

theorem optimal_index {n R j k : ℕ} (hn : 2*R < n) (hj : j < R)
    (hk : 1 ≤ k) (hkr : k ≤ R)
    (h : score n R k (majority n R 0) ≤ score n R k (majority n R j)) :
    j = 0 ∨ k ≤ j := by
  by_contra! he
  have hi := majority_decreasing hn (Nat.pos_of_ne_zero he.1) hj
  have hall (a : ℕ) (ha : a < R) (hak : a < k) :
      shad n (R-k) (majority n R a) = layer n (R-k) := by
    rw [Maj.shadow_level hn.le ha hkr]
    ext A
    rw [Maj.level,mem_filter]
    exact ⟨And.left,fun q => ⟨q,by omega⟩⟩
  unfold score at h
  rw [hall j hj he.2,hall 0 (by omega) hk] at h
  omega
end Deep
end

/- ===== 16. ShiftedEquality ===== -/

/-
Rigidity for shifted families in the finite Li--Wu range.

It suffices to use the supporting inequalities already established by
Sync.support. Perturb one fibre weight by plus or minus one, after scaling
the original objective by more than the size of that fibre. Since the
unperturbed payoffs are integral, this cannot select a suboptimal sample.
-/

noncomputable section
open Finset
open scoped Classical
namespace Deep
namespace ShiftedEquality
open Score

variable {n R k i j : ℕ} {P Q : Trace} {S : Block} {χ : Trace → Prop}
variable {x y : Block → Trace}

/-- A walk with just one positive odd-time sign is nonpositive at even times. -/
lemma one_even (hn : 2*R ≤ n) (hp : Walk n 0 (2*(R:ℤ)-n) P)
    (hs : signs R P = {j}) (u : ℕ) : P (2*u) ≤ 0 := by
  by_cases ht : 2*u ≤ n
  · by_contra! hpos
    have he := hp.finish _ ht
    have hpar := hp.parity _ ht
    cases u with
    | zero => simp [hp.1] at hpos
    | succ u =>
      have h1 := hp.2.2.2 (2*u+1) (by omega)
      have h2 := hp.2.2.2 (2*(u+1)) (by omega)
      rw [show 2*u+1+1 = 2*(u+1) by omega] at h1
      have hm : u ∈ signs R P := mem_signs.mpr ⟨by omega, by omega⟩
      have hm' : u+1 ∈ signs R P := mem_signs.mpr ⟨by omega, by omega⟩
      rw [hs,mem_singleton] at hm hm'
      omega
  rw [hp.2.2.1 _ (by omega)]

lemma one_opposite (hn : 2*R ≤ n) (hp : Walk n 0 (2*(R:ℤ)-n) P)
    (hq : Walk n 0 (2*(R:ℤ)-n) Q)
    (hs : signs R P = {i}) (hs' : signs R Q = {j}) (hne : i ≠ j) :
    P ≤ -Q := by
  intro t
  change P t ≤ -Q t
  by_cases ht : t ≤ n
  · obtain ⟨u,h|h⟩ : ∃ u : ℕ, t = 2*u ∨ t = 2*u+1 := ⟨t/2, by omega⟩
    · subst t
      have h1 := one_even hn hp hs u
      have h2 := one_even hn hq hs' u
      omega
    · subst t
      have h1 := one_even hn hp hs u
      have h2 := one_even hn hq hs' u
      have h3 := hp.2.2.2 (2*u) (by omega)
      have h4 := hq.2.2.2 (2*u) (by omega)
      have h5 := hp.parity _ ht
      have h6 := hq.parity _ ht
      have h7 := hp.finish _ ht
      by_contra! hc
      have hm : u ∈ signs R P := mem_signs.mpr ⟨by omega,by omega⟩
      have hm' : u ∈ signs R Q := mem_signs.mpr ⟨by omega,by omega⟩
      rw [hs,mem_singleton] at hm
      rw [hs',mem_singleton] at hm'
      omega
  simp [hp.2.2.1 _ (by omega : n < t),hq.2.2.1 _ (by omega : n < t)]

def Opposite (n R : ℕ) (χ : Trace → Prop) : Prop :=
  ∀ P Q, Walk n 0 (2*(R:ℤ)-n) P → Walk n 0 (2*(R:ℤ)-n) Q →
      P ≤ -Q → χ P → ¬ χ Q

def Coordinate (R : ℕ) (χ : Trace → Prop) (x : Block → Trace) (j : ℕ) : Prop :=
  ∀ S ⊆ range R, χ (x S) ↔ j ∈ S

lemma unique_coord (hn : 2*R ≤ n) (ho : Opposite n R χ)
    (hx : Sync.Good n R x) (hy : Sync.Good n R y) (hi : i < R) (hj : j < R)
    (hix : Coordinate R χ x i) (hjy : Coordinate R χ y j) : i = j := by
  have hi' : ({i} : Block) ⊆ range R := by simpa using hi
  have hj' : ({j} : Block) ⊆ range R := by simpa using hj
  obtain ⟨hp,hs⟩ := mem_fibre.mp (hx.1 {i} hi')
  obtain ⟨hq,hs'⟩ := mem_fibre.mp (hy.1 {j} hj')
  by_contra h
  exact ho _ _ hp hq (one_opposite hn hp hq hs hs' h)
    ((hix {i} hi').mpr (by simp)) ((hjy {j} hj').mpr (by simp))

lemma payoff_gap {φ : Trace → Prop}
    (h : payoff n R k χ < payoff n R k φ) : payoff n R k χ + 1 ≤ payoff n R k φ := by
  have aux (a b c d : ℕ) (h : (a:ℝ)-b < (c:ℝ)-d) :
      (a:ℝ)-b+1 ≤ (c:ℝ)-d := by
    have e : (a:ℝ)+d < (c:ℝ)+b := by linarith
    have e' : a+d < c+b := by exact_mod_cast e
    have h' : (a:ℝ)+d+1 ≤ (c:ℝ)+b := by
      exact_mod_cast (show a+d+1 ≤ c+b by omega)
    linarith
  unfold payoff count at *
  exact aux _ _ _ _ h

lemma bump (n R k : ℕ) (S : Block) (hs : S ⊆ range R)
    (M b : ℝ) (g : Block → ℝ) :
    (∑ U ∈ (range R).powerset,
      (M * ratio n R k U + (if U = S then b else 0)) * g U) =
    M * (∑ U ∈ (range R).powerset, ratio n R k U * g U) + b * g S := by
  simp only [add_mul, mul_assoc, sum_add_distrib, ← mul_sum, ite_mul, zero_mul]
  simp [hs]

def Optimal (n R k : ℕ) (χ : Trace → Prop) : Prop :=
  ∀ j < R, payoff n R k (fun P => 0 < P (2*j+1)) ≤ payoff n R k χ

/-- Expose a single fibre without changing optimality. The sign of b
chooses which inequality for the accepted count is requested. -/
lemma expose (hn : 2*R < n) (hR : 0 < R) (hk : 2 ≤ k)
    (hc : ∀ P Q, P ≤ Q → χ P → χ Q) (ho : Opposite n R χ)
    (hopt : Optimal n R k χ) (hS : S ⊆ range R) (b : ℝ) (hb : b = 1 ∨ b = -1) :
    ∃ x, Sync.Good n R x ∧ ∃ j < R, Coordinate R χ x j ∧
      b * count (fibre n R 0 S) χ ≤
        b * ((fibre n R 0 S).card * (if j ∈ S then (1:ℝ) else 0)) := by
  let N : ℝ := (fibre n R 0 S).card
  let M : ℝ := N+1
  let w := fun U => M * ratio n R k U + (if U = S then b else 0)
  obtain ⟨x,hx,hw⟩ := Sync.support hn.le χ w
  let f := fun U => χ (x U)
  let φ := fun P => f (signs R P)
  have hf : MonInt R f := Sync.sample hx χ hc ho
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hM : 0 ≤ M := by dsimp [M]; linarith
  have hcount : 0 ≤ count (fibre n R 0 S) χ := Nat.cast_nonneg _
  have hbound : count (fibre n R 0 S) χ ≤ N := by
    unfold count N
    exact_mod_cast card_le_card (filter_subset _ _)
  have hpert : M * payoff n R k χ + b * count (fibre n R 0 S) χ ≤
      M * payoff n R k φ + b * (N * (if f S then (1:ℝ) else 0)) := by
    dsimp only [w] at hw
    rw [bump n R k S hS M b (fun U => count (fibre n R 0 U) χ),
        bump n R k S hS M b (fun U =>
          (fibre n R 0 U).card * (if χ (x U) then (1:ℝ) else 0))] at hw
    dsimp only [φ]
    rw [representation hn.le k f]
    exact le_trans (add_le_add_left (mul_le_mul_of_nonneg_left
      (majorize hn.le k χ hc) hM) _) hw
  have hge : payoff n R k χ ≤ payoff n R k φ := by
    by_contra! e
    have hh := mul_le_mul_of_nonneg_left (payoff_gap e) hM
    rw [mul_add,mul_one] at hh
    have hsmall : b * (N * (if f S then (1:ℝ) else 0)) -
        b * count (fibre n R 0 S) χ ≤ N := by
      rcases hb with rfl | rfl <;> split <;> linarith only [hN,hcount,hbound]
    have hscale : M = N+1 := rfl
    linarith only [hh,hsmall,hpert,hscale]
  obtain ⟨j,hj,hj'⟩ := bridge_optimal_coordinate hn hR hk f hf
    (fun j hj => le_trans (hopt j hj) hge)
  have hle : payoff n R k φ ≤ payoff n R k χ := by
    obtain ⟨u,hu⟩ := Bridge.choose_index hR hf
    exact le_trans (Bridge.bound_at hn.le (by omega : 1 ≤ k) hf hu) (hopt u hu.1)
  refine ⟨x,hx,j,hj,hj',?_⟩
  rw [le_antisymm hge hle] at hpert
  have hbool : (if f S then (1:ℝ) else 0) = if j ∈ S then 1 else 0 := by
    simp only [hj' S hS]
  rw [hbool] at hpert
  exact le_of_add_le_add_left hpert

lemma path_coordinate (hn : 2*R < n) (hR : 0 < R) (hk : 2 ≤ k)
    (hc : ∀ P Q, P ≤ Q → χ P → χ Q) (ho : Opposite n R χ)
    (hopt : Optimal n R k χ) :
    ∃ j < R, ∀ P, Walk n 0 (2*(R:ℤ)-n) P → (χ P ↔ 0 < P (2*j+1)) := by
  obtain ⟨x,hx,j,hj,hxj,_⟩ :=
    expose hn hR hk hc ho hopt (empty_subset (range R)) 1 (Or.inl rfl)
  refine ⟨j,hj,?_⟩
  intro P hp
  let S := signs R P
  let U := fibre n R 0 S
  have pv : P ∈ U := mem_fibre.mpr ⟨hp,rfl⟩
  have hsign : j ∈ S ↔ 0 < P (2*j+1) := by simp [S,hj]
  rw [←hsign]
  constructor
  · intro h
    obtain ⟨y,hy,i,hi,hyi,hbias⟩ :=
      expose hn hR hk hc ho hopt (signs_sub R P) 1 (Or.inl rfl)
    have he := unique_coord hn.le ho hx hy hj hi hxj hyi
    subst i
    by_contra e
    have hcount : 0 < count U χ := by
      unfold count
      exact_mod_cast card_pos.mpr ⟨P,mem_filter.mpr ⟨pv,h⟩⟩
    change 1 * count U χ ≤ 1 * ((U.card:ℝ) * if j ∈ S then 1 else 0) at hbias
    rw [ite_eq_right e] at hbias
    linarith
  · intro h
    obtain ⟨y,hy,i,hi,hyi,hbias⟩ :=
      expose hn hR hk hc ho hopt (signs_sub R P) (-1) (Or.inr rfl)
    have he := unique_coord hn.le ho hx hy hj hi hxj hyi
    subst i
    by_contra e
    have hcount : count U χ < (U.card:ℝ) := by
      unfold count
      have hs : U.filter χ ⊂ U :=
        ⟨filter_subset _ _, fun hsub => e (mem_filter.mp (hsub pv)).2⟩
      exact_mod_cast card_lt_card hs
    change -1 * count U χ ≤ -1 * ((U.card:ℝ) * if j ∈ S then 1 else 0) at hbias
    rw [ite_eq_left h] at hbias
    linarith

end ShiftedEquality

/-- Equality for a shifted intersecting family throughout the finite
Li--Wu range. Optimality against the explicit list of majorities suffices. -/
theorem shifted_equality {n R k : ℕ} {F : Fam} (hn : 2*R < n)
    (hk : 2 ≤ k) (hkr : k ≤ R) (hF : F ⊆ layer n R) (hi : Inter F)
    (hs : Shifted n R F)
    (hopt : ∀ j < R, score n R k (majority n R j) ≤ score n R k F) :
    ∃ j < R, F = majority n R j := by
  have hm : ShiftedEquality.Optimal n R k (accepts n F) := by
    intro j hj
    rw [←Score.maj_gain hn.le hj,←Score.shifted_gain hn.le hF hs]
    unfold gain
    rw [ite_eq_left hkr,ite_eq_left hkr]
    have he := hopt j hj
    unfold score at he
    exact_mod_cast he
  obtain ⟨j,hj,hcoord⟩ := ShiftedEquality.path_coordinate hn (by omega) hk
    (fun _ _ h => accepts_mono h)
    (fun _ _ hp hq h => accepts_opp hF hi hs hp hq h) hm
  refine ⟨j,hj,?_⟩
  ext A
  by_cases ha : A ∈ layer n R
  · obtain ⟨ha',he⟩ := mem_layer.mp ha
    have hw := path_walk n 0 A
    have hend : path n 0 A n = 2*(R:ℤ)-n := by
      rw [path_end _ ha',he]
      omega
    rw [hend] at hw
    rw [Translate.accepts_original hs ha,hcoord _ hw,majority,mem_filter]
    simp only [ha,true_and,path,ite_eq_left (show 2*j+1 ≤ n by omega)]
    omega
  · have hna : A ∉ F := fun h => ha (hF h)
    simp only [majority,mem_filter,ha,hna,false_and]

end Deep
end

/- ===== 17. Undo ===== -/

/-
Reversing one shift when a charged shadow retains its size.
A majority block of size 2*j+1 uses the zero-based index j.
-/

noncomputable section
open Finset
open scoped Classical
namespace Deep

def blockMaj (n R j : ℕ) (K : Block) : Fam :=
  (layer n R).filter (fun X => j < (X ∩ K).card)

def IsBlockMaj (n R j : ℕ) (F : Fam) : Prop :=
  ∃ K ∈ layer n (2*j+1), F = blockMaj n R j K

lemma majority_isBlockMaj {n R j : ℕ} (hn : 2*R ≤ n) (hj : j<R) :
    IsBlockMaj n R j (majority n R j) :=
  ⟨range (2*j+1), mem_layer.mpr ⟨range_mono (by omega),card_range _⟩,rfl⟩

namespace Undo
open Shift

variable {n R j k a b x : ℕ} {F : Fam} {A A' B C D U U' K X Y : Block}

/-- The graph on m-subsets of a fixed ground set, with edges given by
one exchange, is connected. We use the form appropriate for propagating
a condition from one vertex to all others. -/
lemma propagate {m : ℕ} (P : Block → Prop) (hA : A ∈ powersetCard m C)
    (hB : B ∈ powersetCard m C) (pA : P A)
    (step : ∀ X ∈ powersetCard m C, ∀ Y ∈ powersetCard m C,
      (X ∪ Y).card ≤ m + 1 → P X → P Y) : P B := by
  generalize e : (A \ B).card = d
  induction d using Nat.strong_induction_on generalizing A with
  | ind d ih =>
    obtain ⟨sa,ca⟩ := mem_powersetCard.mp hA
    obtain ⟨sb,cb⟩ := mem_powersetCard.mp hB
    by_cases eq : A = B
    · exact eq ▸ pA
    obtain ⟨x,hx⟩ : (A \ B).Nonempty :=
      sdiff_nonempty.mpr (fun h => eq (eq_of_subset_of_card_le h (by omega)))
    obtain ⟨y,hy⟩ : (B \ A).Nonempty :=
      sdiff_nonempty.mpr (fun h => eq (eq_of_subset_of_card_le h (by omega)).symm)
    obtain ⟨hxA,hxB⟩ := mem_sdiff.mp hx
    obtain ⟨hyB,hyA⟩ := mem_sdiff.mp hy
    let Y := insert y (A.erase x)
    have hY : Y ∈ powersetCard m C := by
      refine mem_powersetCard.mpr ⟨insert_subset_iff.mpr
        ⟨sb hyB,(erase_subset x A).trans sa⟩,?_⟩
      have hh : y ∉ A.erase x := notMem_mono (erase_subset _ _) hyA
      unfold Y
      rw [card_insert_of_notMem hh,card_erase_add_one hxA,ca]
    have near : (A ∪ Y).card ≤ m+1 := by
      have h : A ∪ Y ⊆ insert y A :=
        union_subset (subset_insert _ _)
          (insert_subset_iff.mpr ⟨mem_insert_self ..,(erase_subset ..).trans (subset_insert ..)⟩)
      simpa only [card_insert_of_notMem hyA,ca] using card_le_card h
    have smaller : Y \ B ⊂ A \ B := by
      have sub : Y \ B ⊆ A \ B := by
        intro z hz
        obtain ⟨hz,hb⟩ := mem_sdiff.mp hz
        rcases mem_insert.mp hz with rfl | hz
        · exact False.elim (hb hyB)
        · exact mem_sdiff.mpr ⟨(mem_erase.mp hz).2,hb⟩
      refine (ssubset_iff_of_subset sub).mpr ⟨x,hx,?_⟩
      intro hx'
      rcases mem_insert.mp (mem_sdiff.mp hx').1 with e | h
      · exact hxB (e.symm ▸ hyB)
      · exact (mem_erase.mp h).1 rfl
    have lt := card_lt_card smaller
    rw [e] at lt
    exact ih _ lt hY (step _ hA _ hY near pA) rfl

lemma core_count (hx : x ∉ C) (X : Block) :
    (X ∩ insert x C).card = (X ∩ C).card + if x ∈ X then 1 else 0 := by
  by_cases h : x ∈ X
  · rw [inter_insert_of_mem h,card_insert_of_notMem (notMem_mono inter_subset_right hx),
      ite_eq_left h]
  · rw [inter_insert_of_notMem h, ite_eq_right h, add_zero]

lemma core_replace (ha : a ∉ C) (hb : b ∉ C) (X : Block) :
    replacePt a b X ∩ C = X ∩ C := by
  ext z
  simp only [mem_inter,mem_replace]
  constructor
  · rintro ⟨e | h,hz⟩
    · exact False.elim (ha (e ▸ hz))
    · exact ⟨h.2,hz⟩
  · rintro ⟨h,hz⟩
    exact ⟨.inr ⟨fun e => hb (e ▸ hz),h⟩,hz⟩

lemma moved_absent (hab : a ≠ b) (hm : Moves a b F X) :
    X ∉ shift a b F := by
  intro hx
  obtain ⟨Y,hy,h⟩ := mem_image.mp hx
  by_cases m : Moves a b F Y
  · rw [moving m] at h
    exact removed hab Y (h.symm ▸ hm.1)
  · rw [fixed m] at h
    exact m (h.symm ▸ hm)

/-- Any member actually moved crosses the majority threshold.
Consequently exactly the incoming label belongs to the majority block. -/
lemma moved_crosses (hab : a < b) (hf : F ⊆ layer n R)
    (hout : shift a b F = blockMaj n R j K)
    (hx : X ∈ F) (hm : Moves a b F X) : a ∈ K ∧ b ∉ K := by
  have ho : replacePt a b X ∈ blockMaj n R j K :=
    hout ▸ enters hx hm.2.1 hm.1
  have h : j < (replacePt a b X ∩ K).card := (mem_filter.mp ho).2
  have hnot : X ∉ blockMaj n R j K := hout ▸ moved_absent hab.ne hm
  have hle : (X ∩ K).card ≤ j := by
    by_contra! bad
    exact hnot (mem_filter.mpr ⟨hf hx,bad⟩)
  have ha : a ∈ K := by
    by_contra ha
    have sub : replacePt a b X ∩ K ⊆ X ∩ K := by
      intro z hz
      obtain ⟨hz,hk⟩ := mem_inter.mp hz
      rcases mem_replace.mp hz with rfl | ⟨_,hz⟩
      · exact False.elim (ha hk)
      · exact mem_inter.mpr ⟨hz,hk⟩
    exact h.not_ge ((card_le_card sub).trans hle)
  refine ⟨ha,?_⟩
  intro hb
  have e : replacePt a b X ∩ K = replacePt a b (X ∩ K) := by
    rw [replacePt, insert_inter_of_mem ha, erase_inter]
    rfl
  rw [e, replace_card (notMem_mono inter_subset_left hm.2.1) (mem_inter.mpr ⟨hm.1,hb⟩)] at h
  omega

lemma card_comparison (hab : a ≠ b) (han : a < n) (hbn : b < n) (ha : a ∉ C) (hb : b ∉ C) :
    (blockMaj n R j (insert a C)).card ≤ (blockMaj n R j (insert b C)).card := by
  rw [← size_shift a b (blockMaj n R j (insert b C))]
  apply card_le_card
  intro X hx
  obtain ⟨hl,hm⟩ := mem_filter.mp hx
  rw [core_count ha] at hm
  by_cases ax : a ∈ X
  · by_cases bx : b ∈ X
    · apply stays _ (fun h => h.2.1 ax)
      refine mem_filter.mpr ⟨hl,?_⟩
      rw [core_count hb,ite_eq_left bx]
      rwa [ite_eq_left ax] at hm
    · have hy : replacePt b a X ∈ blockMaj n R j (insert b C) := by
        refine mem_filter.mpr ⟨replace_layer hl bx ax hbn,?_⟩
        rw [core_count hb, core_replace hb ha, ite_eq_left (mem_new b a X)]
        rwa [ite_eq_left ax] at hm
      have h := enters hy (removed hab.symm X) (mem_new b a X)
      rwa [replace_back bx ax] at h
  · have hx' : X ∈ blockMaj n R j (insert b C) := by
      refine mem_filter.mpr ⟨hl,?_⟩
      rw [core_count hb]
      rw [ite_eq_right ax] at hm
      omega
    refine stays hx' ?_
    intro m
    apply m.2.2
    refine mem_filter.mpr ⟨replace_layer hl ax m.1 han,?_⟩
    rw [core_count hb,core_replace ha hb]
    rw [ite_eq_right ax] at hm
    omega

/-- After removing the two shifted labels, C is the rest of the core
and outside is the available set of tail labels. -/
def outside (n a b : ℕ) (C : Block) : Block :=
  (range n \ insert a C).erase b

structure Config (n R j k a b : ℕ) (F : Fam) (C : Block) : Prop where
  hn : 2*R ≤ n
  free : 2*R < n ∨ j+1 = R
  hj : j < R
  hk : 1 ≤ k
  hkr : k ≤ R
  hkJ : j = 0 ∨ k ≤ j
  hab : a < b
  hbn : b < n
  sub : F ⊆ layer n R
  meet : Inter F
  sh : (shad n (R-k) (shift a b F)).card = (shad n (R-k) F).card
  out : shift a b F = blockMaj n R j (insert a C)
  csub : C ⊆ range n
  size : C.card = 2*j
  ca : a ∉ C
  cb : b ∉ C

structure Packed (n a b : ℕ) (C A U : Block) : Prop where
  sub : A ∪ U ⊆ range n
  na : a ∉ A ∪ U
  nb : b ∉ A ∪ U
  core : (A ∪ U) ∩ C = A
  sum : (A ∪ U).card = A.card + U.card

namespace Config

variable (v : Config n R j k a b F C)
include v

lemma pack (hA : A ⊆ C) (hU : U ⊆ outside n a b C) : Packed n a b C A U := by
  have tail : ∀ z ∈ U, z ≠ b ∧ z ∈ range n ∧ z ≠ a ∧ z ∉ C := by
    intro z hz
    have h := hU hz
    simpa only [outside,mem_erase,mem_sdiff,mem_insert,not_or] using h
  refine ⟨union_subset (hA.trans v.csub) (fun z hz => (tail z hz).2.1),?_,?_,?_,?_⟩
  · intro ha
    rcases mem_union.mp ha with h | h
    · exact v.ca (hA h)
    · exact (tail _ h).2.2.1 rfl
  · intro hb
    rcases mem_union.mp hb with h | h
    · exact v.cb (hA h)
    · exact (tail _ h).1 rfl
  · ext z
    constructor
    · intro h
      obtain ⟨hc,hz⟩ := mem_inter.mp h
      exact (mem_union.mp hc).elim id (fun hu => False.elim ((tail z hu).2.2.2 hz))
    · intro h
      exact mem_inter.mpr ⟨mem_union.mpr (.inl h),hA h⟩
  · exact card_union_of_disjoint (disjoint_left.mpr
      (fun z hz hu => (tail z hu).2.2.2 (hA hz)))

lemma unpack (hx : X ∈ layer n R) (hl : x ∈ X) (hlc : x ∉ C)
    (eA : a ∈ X → a = x) (eB : b ∈ X → b = x) (cnt : (X ∩ C).card = j) :
    ∃ A ∈ powersetCard j C, ∃ U ∈ powersetCard (R-j-1) (outside n a b C),
      X = insert x (A ∪ U) := by
  obtain ⟨sx,cx⟩ := mem_layer.mp hx
  let A := X ∩ C
  let U := X.erase x \ C
  have hU : U ⊆ outside n a b C := by
    intro z hz
    obtain ⟨hz,hc⟩ := mem_sdiff.mp hz
    obtain ⟨hne,hz⟩ := mem_erase.mp hz
    have hb : z ≠ b := by
      intro e
      subst z
      exact hne (eB hz)
    have ha : z ≠ a := by
      intro e
      subst z
      exact hne (eA hz)
    exact mem_erase.mpr ⟨hb,mem_sdiff.mpr ⟨sx hz, by simp [ha,hc]⟩⟩
  have e : A ∪ U = X.erase x := by
    ext z
    simp only [A,U,mem_inter,mem_union,mem_sdiff,mem_erase]
    by_cases h : z = x
    · subst z
      simp [hlc]
    · tauto
  have card := (v.pack (show A ⊆ C from inter_subset_right) hU).sum
  rw [e, card_erase_of_mem hl, cx, show A.card = j from cnt] at card
  refine ⟨A,mem_powersetCard.mpr ⟨inter_subset_right,cnt⟩,
      U,mem_powersetCard.mpr ⟨hU,by omega⟩,?_⟩
  rw [e,insert_erase hl]

lemma tail_size :
    R-j-1 = 0 ∨ 2*(R-j-1)+1 ≤ (outside n a b C).card := by
  have hbr : b ∈ range n \ insert a C :=
    mem_sdiff.mpr ⟨mem_range.mpr v.hbn,by simp [v.hab.ne.symm,v.cb]⟩
  have sub : insert a C ⊆ range n :=
    insert_subset_iff.mpr ⟨mem_range.mpr (v.hab.trans v.hbn),v.csub⟩
  unfold outside
  rw [card_erase_of_mem hbr,card_sdiff_of_subset sub,card_range,card_insert_of_notMem v.ca,
    v.size]
  have hf := v.free
  omega

lemma choose_label (hA : A ∈ powersetCard j C)
    (hU : U ∈ powersetCard (R-j-1) (outside n a b C)) :
    insert a (A ∪ U) ∈ F ∨ insert b (A ∪ U) ∈ F := by
  obtain ⟨sa,ca⟩ := mem_powersetCard.mp hA
  obtain ⟨su,cu⟩ := mem_powersetCard.mp hU
  have p := v.pack sa su
  have ho : insert a (A ∪ U) ∈ shift a b F := by
    rw [v.out]
    refine mem_filter.mpr ⟨mem_layer.mpr
      ⟨insert_subset_iff.mpr ⟨mem_range.mpr (v.hab.trans v.hbn),p.sub⟩,?_⟩,?_⟩
    · rw [card_insert_of_notMem p.na,p.sum,ca,cu]
      have hj := v.hj
      omega
    · rw [core_count v.ca, insert_inter_of_notMem v.ca,p.core,ca,
          ite_eq_left (mem_insert_self ..)]
      omega
  obtain ⟨Z,hz,e⟩ := mem_image.mp ho
  by_cases hm : Moves a b F Z
  · rw [moving hm] at e
    have he := congrArg (replacePt b a) e
    rw [replace_back hm.2.1 hm.1,replacePt,erase_insert p.na] at he
    exact .inr (he ▸ hz)
  · rw [fixed hm] at e
    exact .inl (e ▸ hz)

lemma shifted_shadow :
    shift a b (shad n (R-k) F) = shad n (R-k) (blockMaj n R j (insert a C)) := by
  rw [← v.out]
  symm
  apply eq_of_subset_of_card_le (shadow_shift a b v.hab v.hbn)
  rw [size_shift,v.sh]

lemma opposite_core (hkj : k ≤ j)
    (hA : A ∈ powersetCard j C) (hA' : A' ∈ powersetCard j C)
    (hU : U ∈ powersetCard (R-j-1) (outside n a b C))
    (near : (A ∪ A').card ≤ j+1)
    (xb : insert b (A ∪ U) ∈ F) (ya : insert a (A' ∪ U) ∈ F) : False := by
  obtain ⟨sa,ca⟩ := mem_powersetCard.mp hA
  obtain ⟨_,ca'⟩ := mem_powersetCard.mp hA'
  obtain ⟨su,cu⟩ := mem_powersetCard.mp hU
  have hj := v.hj
  have hk := v.hk
  have room : j-k ≤ (A ∩ A').card := by
    have h := card_union_add_card_inter A A'
    omega
  obtain ⟨Z,hZ,cZ⟩ := exists_subset_card_eq room
  have sz := hZ.trans inter_subset_left
  have sz' := hZ.trans inter_subset_right
  have p := v.pack (sz.trans sa) su
  have hb : insert b (Z ∪ U) ∈ shad n (R-k) F := by
    refine mem_shad.mpr ⟨mem_layer.mpr ⟨insert_subset_iff.mpr
      ⟨mem_range.mpr v.hbn,p.sub⟩,?_⟩,_,xb,insert_subset_insert _ (union_subset_union sz (Subset.refl _))⟩
    · rw [card_insert_of_notMem p.nb,p.sum,cZ,cu]
      omega
  have ha : insert a (Z ∪ U) ∈ shad n (R-k) F := by
    refine mem_shad.mpr ⟨mem_layer.mpr ⟨insert_subset_iff.mpr
      ⟨mem_range.mpr (v.hab.trans v.hbn),p.sub⟩,?_⟩,_,ya,
      insert_subset_insert _ (union_subset_union sz' (Subset.refl _))⟩
    rw [card_insert_of_notMem p.na,p.sum,cZ,cu]
    omega
  have keep : insert b (Z ∪ U) ∈ shift a b (shad n (R-k) F) := by
    apply stays hb
    intro hm
    apply hm.2.2
    rwa [replacePt, erase_insert p.nb]
  rw [v.shifted_shadow] at keep
  obtain ⟨hx,Y,hy,sub⟩ := mem_shad.mp keep
  obtain ⟨hl,hj'⟩ := mem_filter.mp hy
  let X := insert b (Z ∪ U)
  let K := insert a C
  have inc : Y ∩ K ⊆ (X ∩ K) ∪ (Y \ X) := by
    intro z hz
    obtain ⟨hy',hk'⟩ := mem_inter.mp hz
    by_cases he : z ∈ X
    · exact mem_union.mpr (.inl (mem_inter.mpr ⟨he,hk'⟩))
    · exact mem_union.mpr (.inr (mem_sdiff.mpr ⟨hy',he⟩))
  have le := (card_le_card inc).trans (card_union_le _ _)
  have cX : (X ∩ K).card = j-k := by
    have h : a ∉ X := by simp [X,v.hab.ne,p.na]
    rw [show K = insert a C from rfl, inter_insert_of_notMem h]
    unfold X
    rw [insert_inter_of_notMem v.cb,p.core,cZ]
  rw [cX, card_sdiff_of_subset (show X ⊆ Y from sub), (mem_layer.mp hl).2,
    show X.card = R-k from (mem_layer.mp hx).2] at le
  change j < (Y ∩ K).card at hj'
  omega

omit v in
/-- Parts placed on opposite sides of the block are disjoint. -/
lemma crossed (hA : A ⊆ C) (hU : U ⊆ outside n a b C) :
    Disjoint A U := by
  refine disjoint_left.mpr ?_
  intro z ha hu
  have h := (mem_sdiff.mp (mem_erase.mp (hU hu)).2).2
  exact h (mem_insert.mpr (.inr (hA ha)))

lemma opposite_disjoint (hA : A ⊆ C) (hA' : A' ⊆ C)
    (hU : U ⊆ outside n a b C) (hU' : U' ⊆ outside n a b C)
    (dc : Disjoint A A') (du : Disjoint U U')
    (xb : insert b (A ∪ U) ∈ F) (ya : insert a (A' ∪ U') ∈ F) : False := by
  have dp : Disjoint (A ∪ U) (A' ∪ U') := by
    rw [disjoint_union_left, disjoint_union_right, disjoint_union_right]
    exact ⟨⟨dc,crossed hA hU'⟩,⟨(crossed hA' hU).symm,du⟩⟩
  apply v.meet _ xb _ ya
  refine disjoint_left.mpr ?_
  intro z hz hz'
  rcases mem_insert.mp hz with rfl | hz
  · rcases mem_insert.mp hz' with e | h
    · exact v.hab.ne.symm e
    · exact (v.pack hA' hU').nb h
  · rcases mem_insert.mp hz' with rfl | hz'
    · exact (v.pack hA hU).na hz
    · exact disjoint_left.mp dp hz hz'

/-- Neighbouring tails have a common disjoint tail unless there are
no tail elements at all. The complementary core then witnesses equality
of the two orientations by the intersection property. -/
lemma tail_change (hA : A ∈ powersetCard j C)
    (hU : U ∈ powersetCard (R-j-1) (outside n a b C))
    (hU' : U' ∈ powersetCard (R-j-1) (outside n a b C))
    (near : (U ∪ U').card ≤ R-j-1+1)
    (hx : insert a (A ∪ U) ∉ F) : insert a (A ∪ U') ∉ F := by
  obtain ⟨sa,ca⟩ := mem_powersetCard.mp hA
  have su := (mem_powersetCard.mp hU).1
  have su' := (mem_powersetCard.mp hU').1
  rcases v.tail_size with h | h
  · have z := card_eq_zero.mp ((mem_powersetCard.mp hU).2.trans h)
    have z' := card_eq_zero.mp ((mem_powersetCard.mp hU').2.trans h)
    rwa [z',← z]
  let D := outside n a b C
  have sub : U ∪ U' ⊆ D := union_subset su su'
  have room : R-j-1 ≤ (D \ (U ∪ U')).card := by
    rw [card_sdiff_of_subset sub]
    change 2*(R-j-1)+1 ≤ D.card at h
    omega
  obtain ⟨V,hV,cv⟩ := exists_subset_card_eq room
  have sv : V ⊆ D := fun _ h => (mem_sdiff.mp (hV h)).1
  have d1 : Disjoint U V := by
    apply disjoint_left.mpr
    intro x hu hv
    exact (mem_sdiff.mp (hV hv)).2 (mem_union.mpr (.inl hu))
  have d2 : Disjoint U' V := by
    apply disjoint_left.mpr
    intro x hu hv
    exact (mem_sdiff.mp (hV hv)).2 (mem_union.mpr (.inr hu))
  have sB : C \ A ⊆ C := fun _ h => (mem_sdiff.mp h).1
  have hB : C \ A ∈ powersetCard j C := by
    refine mem_powersetCard.mpr ⟨sB,?_⟩
    rw [card_sdiff_of_subset sa,v.size,ca]
    omega
  have dc : Disjoint A (C \ A) :=
    disjoint_left.mpr (fun _ ha hb => (mem_sdiff.mp hb).2 ha)
  have xb := (v.choose_label hA hU).resolve_left hx
  intro ya
  rcases v.choose_label hB (mem_powersetCard.mpr ⟨sv,cv⟩) with za | zb
  · exact v.opposite_disjoint sa sB su sv dc d1 xb za
  · exact v.opposite_disjoint sB sa sv su' dc.symm d2.symm zb ya

lemma core_change (hA : A ∈ powersetCard j C) (hA' : A' ∈ powersetCard j C)
    (hU : U ∈ powersetCard (R-j-1) (outside n a b C))
    (near : (A ∪ A').card ≤ j+1)
    (hx : insert a (A ∪ U) ∉ F) : insert a (A' ∪ U) ∉ F := by
  rcases v.hkJ with h | h
  · have z := card_eq_zero.mp ((mem_powersetCard.mp hA).2.trans h)
    have z' := card_eq_zero.mp ((mem_powersetCard.mp hA').2.trans h)
    rwa [z',← z]
  · exact fun hy => v.opposite_core h hA hA' hU near ((v.choose_label hA hU).resolve_left hx) hy

/-- A single moved set fixes the orientation throughout the product
of the two exchange graphs. -/
lemma uniform_label (hx : X ∈ F) (hm : Moves a b F X)
    (hA : A ∈ powersetCard j C)
    (hU : U ∈ powersetCard (R-j-1) (outside n a b C)) :
    insert a (A ∪ U) ∉ F := by
  have he : (X ∩ C).card = j := by
    have h₁ : replacePt a b X ∈ blockMaj n R j (insert a C) :=
      v.out ▸ enters hx hm.2.1 hm.1
    have h₂ := (mem_filter.mp h₁).2
    rw [core_count v.ca, core_replace v.ca v.cb, ite_eq_left (mem_new ..)] at h₂
    have h₃ : (X ∩ C).card ≤ j := by
      by_contra! bad
      apply moved_absent v.hab.ne hm
      rw [v.out]
      refine mem_filter.mpr ⟨v.sub hx,?_⟩
      rw [core_count v.ca]
      omega
    omega
  obtain ⟨A₀,hA₀,U₀,hU₀,eq⟩ :=
    v.unpack (v.sub hx) hm.1 v.cb (fun h => False.elim (hm.2.1 h)) (fun _ => rfl) he
  have p := v.pack (mem_powersetCard.mp hA₀).1 (mem_powersetCard.mp hU₀).1
  have start : insert a (A₀ ∪ U₀) ∉ F := by
    have h := hm.2.2
    rwa [eq,replacePt,erase_insert p.nb] at h
  have mid : insert a (A₀ ∪ U) ∉ F :=
    propagate (fun Z => insert a (A₀ ∪ Z) ∉ F) hU₀ hU start
      (fun _ h _ h' near h₀ => v.tail_change hA₀ h h' near h₀)
  exact propagate (fun Z => insert a (Z ∪ U) ∉ F) hA₀ hA mid
    (fun _ h _ h' near h₀ => v.core_change h h' hU near h₀)

lemma identify (hx : X ∈ F) (hm : Moves a b F X) :
    F = blockMaj n R j (insert b C) := by
  have le : (blockMaj n R j (insert b C)).card ≤ F.card := by
    have h := card_comparison (R:=R) (j:=j) v.hab.ne.symm v.hbn (v.hab.trans v.hbn) v.cb v.ca
    rw [← v.out, size_shift] at h
    exact h
  apply eq_of_subset_of_card_le _ le
  intro Y hy
  refine mem_filter.mpr ⟨v.sub hy,?_⟩
  rw [core_count v.cb]
  have h : move a b F Y ∈ blockMaj n R j (insert a C) := by
    rw [← v.out]
    exact mem_image.mpr ⟨Y,hy,rfl⟩
  have ct := (mem_filter.mp h).2
  rw [core_count v.ca] at ct
  by_cases m : Moves a b F Y
  · rw [moving m,core_replace v.ca v.cb,ite_eq_left (mem_new ..)] at ct
    rwa [ite_eq_left m.1]
  rw [fixed m] at ct
  by_contra! hlow
  have ha : a ∈ Y := by
    by_contra ha
    rw [ite_eq_right ha] at ct
    omega
  rw [ite_eq_left ha] at ct
  have hb : b ∉ Y := by
    intro hb
    rw [ite_eq_left hb] at hlow
    omega
  have he : (Y ∩ C).card = j := by omega
  obtain ⟨B,hB,U,hU,e⟩ := v.unpack (v.sub hy) ha v.ca
    (fun _ => rfl) (fun h => False.elim (hb h)) he
  exact v.uniform_label hx hm hB hU (e ▸ hy)

end Config
end Undo

/-- If a shift produces a majority family and the size of one
sufficiently shallow shadow is preserved, the original family is
a majority family on a block of the same size. -/
theorem undo_majority {n R j k a b : ℕ} {F : Fam}
    (hn : 2*R ≤ n) (hfree : 2*R < n ∨ j+1=R) (hj : j < R)
    (hk : 1 ≤ k) (hkr : k ≤ R) (hkJ : j=0 ∨ k≤j)
    (hab : a < b) (hbn : b < n) (hf : F ⊆ layer n R) (hi : Inter F)
    (hsh : (shad n (R-k) (Shift.shift a b F)).card = (shad n (R-k) F).card)
    (hout : IsBlockMaj n R j (Shift.shift a b F)) : IsBlockMaj n R j F := by
  by_cases moved : ∃ X ∈ F, Shift.Moves a b F X
  · obtain ⟨X,hx,hm⟩ := moved
    obtain ⟨K,hK,ho⟩ := hout
    obtain ⟨ha,hb⟩ := Undo.moved_crosses hab hf ho hx hm
    obtain ⟨sk,ck⟩ := mem_layer.mp hK
    let C := K.erase a
    have ca : a ∉ C := notMem_erase _ _
    have cb : b ∉ C := notMem_mono (erase_subset _ _) hb
    have sc : C ⊆ range n := (erase_subset _ _).trans sk
    have cc : C.card = 2*j := by
      unfold C
      rw [card_erase_of_mem ha,ck]
      omega
    have hcore : insert a C = K := insert_erase ha
    have v : Undo.Config n R j k a b F C :=
      ⟨hn,hfree,hj,hk,hkr,hkJ,hab,hbn,hf,hi,hsh,by rw [hcore,ho],sc,cc,ca,cb⟩
    refine ⟨insert b C,mem_layer.mpr
      ⟨insert_subset_iff.mpr ⟨mem_range.mpr hbn,sc⟩,?_⟩,v.identify hx hm⟩
    rw [card_insert_of_notMem cb,cc]
  · have eq : F = Shift.shift a b F := by
      refine eq_of_subset_of_card_le ?_ (Shift.size_shift a b F).le
      intro X hx
      exact Shift.stays hx (fun hm => moved ⟨X,hx,hm⟩)
    exact eq.symm ▸ hout

end Deep
end

/- ===== 18. Rigidity ===== -/

noncomputable section
open Finset
open scoped Classical
namespace Deep

/-- Equality cases for every nontrivial depth 2 ≤ k ≤ R and n > 2R,
without any initial shifting assumption. The final index still witnesses
a maximizer among the coordinate families, even in case of ties. -/
theorem all_extremizers {n R k : ℕ} {F : Fam} (hn : 2*R < n)
    (hk : 2 ≤ k) (hkr : k ≤ R) (hF : F ⊆ layer n R) (hi : Inter F)
    (hopt : ∀ j < R, score n R k (majority n R j) ≤ score n R k F) :
    ∃ j < R, IsBlockMaj n R j F ∧
      score n R k F = score n R k (majority n R j) := by
  let P := fun G : Fam =>
    G ⊆ layer n R ∧ Inter G ∧
    (∀ j < R, score n R k (majority n R j) ≤ score n R k G) ∧
    ¬ (∃ j < R, IsBlockMaj n R j G ∧
      score n R k G = score n R k (majority n R j))
  by_contra hex
  let T := (layer n R).powerset.filter P
  have ht : T.Nonempty :=
    ⟨F,mem_filter.mpr ⟨mem_powerset.mpr hF, hF, hi, hopt, hex⟩⟩
  obtain ⟨G,hG,hm⟩ := exists_min_image T Shift.totalWeight ht
  obtain ⟨hsub,hint,hbest,hbad⟩ := (mem_filter.mp hG).2
  have hk' : 1 ≤ k := by omega
  have hs : Shifted n R G := by
    apply Shift.prefix_closed hsub
    intro X hX a b hab hb ha
    by_contra hno
    have hbn : b < n := mem_range.mp ((mem_layer.mp (hsub hX)).1 hb)
    let H := Shift.shift a b G
    have hHL : H ⊆ layer n R := Shift.layer_shift hsub hab
    have hHI : Inter H := Shift.inter_shift a b hint
    have hc : H.card = G.card := Shift.size_shift a b G
    have hsh : (shad n (R-k) H).card ≤ (shad n (R-k) G).card :=
      Shift.shadow_card a b hab hbn
    obtain ⟨j,hj,hjsc⟩ := shadow_bound hn.le hk' hkr H hHL hHI
    have heq : score n R k H = score n R k G := by
      refine le_antisymm (hjsc.trans (hbest j hj)) ?_
      unfold score
      omega
    have hsame : (shad n (R-k) H).card = (shad n (R-k) G).card := by
      unfold score at heq
      omega
    have hnew : H ∈ T := by
      refine mem_filter.mpr ⟨mem_powerset.mpr hHL, hHL,hHI,?_,?_⟩
      · rw [heq]
        exact hbest
      · rintro ⟨i,his,hbM,hsi⟩
        have htie : score n R k G = score n R k (majority n R i) := heq.symm.trans hsi
        have hrel := optimal_index hn his hk' hkr
          ((hbest 0 (by omega)).trans_eq htie)
        exact hbad ⟨i,his,undo_majority hn.le (.inl hn) his hk' hkr hrel hab hbn
          hsub hint hsame hbM,htie⟩
    exact (Shift.less_weight hab hX ⟨hb,ha,hno⟩).not_ge (hm H hnew)
  obtain ⟨j,hj,heq⟩ := shifted_equality hn hk hkr hsub hint hs hbest
  exact hbad ⟨j,hj,heq.symm ▸ majority_isBlockMaj hn.le hj,congrArg _ heq⟩

end Deep
#print axioms Deep.all_extremizers
end

/- ===== 19. EdgeCases ===== -/

/-
Boundary equality for shifted intersecting families.
At depth one a direct reflection includes the least path in the clique.
When n = 2R a second reflection compares the candidate coordinates.
-/

noncomputable section
open Finset
open scoped Classical
namespace Deep
namespace Edge
open Bridge Score ShiftedEquality

variable {n R k i j : ℕ} {P Q : Trace} {χ : Trace → Prop} {F : Fam}

lemma shifted_opt (hn : 2*R ≤ n) (hk : k ≤ R)
    (hF : F ⊆ layer n R) (hs : Shifted n R F)
    (hopt : ∀ j < R, score n R k (majority n R j) ≤ score n R k F) :
    Optimal n R k (accepts n F) := by
  intro j hj
  rw [←maj_gain hn hj,←shifted_gain hn hF hs]
  unfold gain
  rw [ite_eq_left hk,ite_eq_left hk]
  have h := hopt j hj
  unfold score at h
  exact_mod_cast h

lemma shifted_of_sign (hn : 2*R ≤ n) (hj : j < R)
    (hF : F ⊆ layer n R) (hs : Shifted n R F)
    (hcoord : ∀ P, Walk n 0 (2*(R:ℤ)-n) P → (accepts n F P ↔ 0 < P (2*j+1))) :
    F = majority n R j := by
  ext A
  by_cases ha : A ∈ layer n R
  · obtain ⟨ha',he⟩ := mem_layer.mp ha
    have hw := path_walk n 0 A
    have hend : path n 0 A n = 2*(R:ℤ)-n := by
      rw [path_end _ ha',he]
      omega
    rw [hend] at hw
    rw [Translate.accepts_original hs ha,hcoord _ hw,majority,mem_filter]
    simp only [ha,true_and,path,ite_eq_left (show 2*j+1 ≤ n by omega)]
    omega
  · have hna : A ∉ F := fun h => ha (hF h)
    simp only [majority,mem_filter,ha,hna,false_and]

lemma path_inc {a b : ℤ} (hp : Walk n a b P) {s t : ℕ}
    (hs : s ≤ t) (ht : t ≤ n) : P t ≤ P s + t - s ∧ P s ≤ P t + t - s := by
  induction t with
  | zero =>
    have e : s = 0 := by omega
    subst s
    omega
  | succ t ih =>
    by_cases e : s = t+1
    · subst s
      omega
    have h := ih (by omega) (by omega)
    have hstep := hp.2.2.2 t (by omega)
    omega

/-- Maximal extension of height 2. It dominates every path with starting
height zero and the same endpoint. -/
def roof (n R : ℕ) (s : ℕ) : ℤ :=
  if s ≤ n then min (2+(s:ℤ)) (2*(R:ℤ)-s) else 0

lemma roof_walk (hn : 2*R ≤ n) (hR : 0 < R) :
    Walk n 2 (2*(R:ℤ)-n) (roof n R) := by
  refine ⟨?_,?_,?_,?_⟩
  · simp only [roof, Nat.zero_le, ite_true]
    omega
  · simp only [roof, le_refl, ite_true]
    omega
  · intro i hi
    simp only [roof,ite_eq_right (not_le.mpr hi)]
  · intro i hi
    simp only [roof,ite_eq_left hi.le,ite_eq_left (show i+1 ≤ n by omega)]
    omega

lemma roof_high (hp : Walk n 0 (2*(R:ℤ)-n) P) : P ≤ roof n R := by
  intro t
  change P t ≤ roof n R t
  by_cases ht : t ≤ n
  · have h1 := hp.finish t ht
    have h2 := (path_inc hp (Nat.zero_le t) ht).1
    rw [hp.1] at h2
    rw [roof,ite_eq_left ht]
    exact le_min (by omega) (by omega)
  rw [hp.2.2.1 t (by omega),roof,ite_eq_right ht]

lemma first_roof (hn : 2*R ≤ n) (hR : 0 < R) :
    firstHit (roof n R) 1 = 2*R-1 := by
  apply first_eq
  · rw [roof,ite_eq_left (show 2*R-1 ≤ n by omega)]
    omega
  · intro s hs
    rw [roof,ite_eq_left (show s ≤ n by omega)]
    omega

lemma lower_roof (hn : 2*R ≤ n) (hR : 0 < R) :
    Walk n 0 (2*(R:ℤ)-n) (lowerHead 1 (roof n R)) := by
  have hp : Walk n (2*((1:ℕ):ℤ)) (2*(R:ℤ)-n) (roof n R) := by
    simpa using roof_walk hn hR
  simpa using valid_lower hp (by omega)

lemma roof_le_iff (hn : 2*R ≤ n) (hR : 0 < R)
    (hp : Walk n 0 (2*(R:ℤ)-n) P) :
    (0 < P (2*R-1) → lowerHead 1 (roof n R) ≤ P) ∧
    (¬0 < P (2*R-1) → lowerHead 1 (roof n R) ≤ -P) := by
  have ht : 2*R-1 ≤ n := by omega
  have hpar := hp.parity _ ht
  have hodd : P (2*R-1) ≠ 0 := by omega
  constructor
  · intro hpos t
    by_cases htn : t ≤ n
    · have h0 := path_inc hp (Nat.zero_le t) htn
      rw [hp.1] at h0
      simp only [lowerHead, first_roof hn hR,roof,ite_eq_left htn]
      split
      · rename_i h
        have h1 := path_inc hp h ht
        omega
      · rename_i h
        have h1 := path_inc hp (show 2*R-1 ≤ t by omega) htn
        omega
    rw [(lower_roof hn hR).2.2.1 t (by omega),hp.2.2.1 t (by omega)]
  · intro hneg t
    change lowerHead 1 (roof n R) t ≤ -P t
    by_cases htn : t ≤ n
    · have h0 := path_inc hp (Nat.zero_le t) htn
      rw [hp.1] at h0
      have h2 := hp.finish t htn
      simp only [lowerHead, first_roof hn hR,roof,ite_eq_left htn]
      split
      · rename_i h
        have h1 := path_inc hp h ht
        omega
      · omega
    rw [(lower_roof hn hR).2.2.1 t (by omega),hp.2.2.1 t (by omega),neg_zero]

lemma reach_one {t : ℕ} (hp : Walk n 0 (2*(R:ℤ)-n) P)
    (ht : t ≤ n) (hpos : 0 < P t) :
    P (firstHit P 1) = 1 ∧ firstHit P 1 ≤ t := by
  have hneg := Sync.neg_walk hp
  obtain ⟨s,_,hs,h1⟩ := crossing hneg.2.2.2 (Nat.zero_le t) ht
    (show -1 ≤ (-P) 0 by simp [hp.1]) (by change -P t ≤ -1; omega)
  have e : P s = 1 := by change -P s = -1 at h1; omega
  exact ⟨(hit_first e).1,le_trans (hit_first e).2 hs⟩

lemma reflect_up (ho : Opposite n R χ) (hp : Walk n 0 (2*(R:ℤ)-n) P)
    (ha : χ P) :
    P (firstHit P 1) = 1 ∧ P ≤ lowerHead 1 P ∧
    Walk n 2 (2*(R:ℤ)-n) (lowerHead 1 P) := by
  have e : ∃ t ≤ n, 0 < P t := by
    by_contra! h
    apply ho P P hp hp _ ha ha
    intro t
    change P t ≤ -P t
    by_cases ht : t ≤ n
    · have := h t ht
      omega
    rw [hp.2.2.1 t (by omega),neg_zero]
  obtain ⟨t,ht,hpos⟩ := e
  obtain ⟨he,hs⟩ := reach_one hp ht hpos
  refine ⟨he,?_,?_,?_,?_, walk_lower hp.2.2.2 he⟩
  · intro s
    change P s ≤ lowerHead 1 P s
    by_cases hi : firstHit P 1 ≤ s
    · rw [lower_eq he hi]
    have hh : P s ≤ 0 := by
      by_contra! hc
      exact hi (reach_one hp (by omega) hc).2
    rw [lowerHead,ite_eq_left (show s ≤ firstHit P 1 by omega)]
    omega
  · simp [lowerHead,hp.1]
  · rw [lower_eq he (le_trans hs ht),hp.2.1]
  · intro i hi
    rw [lower_eq he (by omega),hp.2.2.1 i hi]

lemma one_accepts_minimum (hn : 2*R ≤ n) (hR : 0 < R)
    (hc : ∀ P Q, P ≤ Q → χ P → χ Q) (ho : Opposite n R χ)
    (hopt : Optimal n R 1 χ)
    (hex : ∃ P, Walk n 0 (2*(R:ℤ)-n) P ∧ χ P) :
    χ (lowerHead 1 (roof n R)) := by
  have hnonneg : 0 ≤ payoff n R 1 χ := by
    have hall : MonInt R (fun _ => False) := by
      exact ⟨fun _ _ _ _ => id,fun _ _ _ _ _ h => False.elim h⟩
    obtain ⟨i,hi,h⟩ := bridge_bound hn hR (le_refl 1) hR _ hall
    exact le_trans (by simpa [payoff,count] using h) (hopt i hi)
  obtain ⟨P,hp,ha⟩ := hex
  let X := (paths n 0 (2*(R:ℤ)-n)).filter χ
  let Y := (paths n 2 (2*(R:ℤ)-n)).filter χ
  have hw : roof n R ∈ Y :=
    mem_filter.mpr ⟨mem_paths.mpr (roof_walk hn hR),hc _ _ (roof_high hp) ha⟩
  by_contra hmiss
  have hlt : X.card < Y.card := by
    refine lt_of_le_of_lt ?_ (card_erase_lt_of_mem hw)
    apply card_le_card_of_injOn (lowerHead 1)
    · intro Q hq
      obtain ⟨hq,hχ⟩ := mem_filter.mp hq
      obtain ⟨he,hup,hwalk⟩ := reflect_up ho (mem_paths.mp hq) hχ
      refine mem_erase.mpr ⟨?_,mem_filter.mpr ⟨mem_paths.mpr hwalk,hc _ _ hup hχ⟩⟩
      intro e
      apply hmiss
      rwa [←e,undo_lower _ _ he]
    · intro Q hq S hs e
      obtain ⟨hq,hχ⟩ := mem_filter.mp hq
      obtain ⟨hs,hS⟩ := mem_filter.mp hs
      have e1 := (reflect_up ho (mem_paths.mp hq) hχ).1
      have e2 := (reflect_up ho (mem_paths.mp hs) hS).1
      have := congrArg (lowerHead 1) e
      rwa [undo_lower _ _ e1,undo_lower _ _ e2] at this
  have hlt' : payoff n R 1 χ < 0 := by
    unfold payoff
    simp only [Nat.cast_one,mul_one]
    exact sub_neg.mpr (Nat.cast_lt.mpr hlt)
  exact not_lt_of_ge hnonneg hlt'

end Edge

open Edge in
theorem shifted_one {n R : ℕ} {F : Fam} (hn : 2*R ≤ n)
    (hR : 0 < R) (hF : F ⊆ layer n R) (hi : Inter F) (hs : Shifted n R F)
    (hne : F.Nonempty)
    (hopt : ∀ j < R, score n R 1 (majority n R j) ≤ score n R 1 F) :
    F = majority n R (R-1) := by
  obtain ⟨A,ha⟩ := hne
  obtain ⟨ha',he⟩ := mem_layer.mp (hF ha)
  have hw := path_walk n 0 A
  have hend : path n 0 A n = 2*(R:ℤ)-n := by
    rw [path_end _ ha',he]
    omega
  rw [hend] at hw
  have hm := one_accepts_minimum hn hR (fun _ _ h => accepts_mono h)
    (fun _ _ hp hq h => accepts_opp hF hi hs hp hq h)
    (shifted_opt hn hR hF hs hopt) ⟨_,hw,A,ha,le_rfl⟩
  apply shifted_of_sign hn (by omega) hF hs
  intro P hp
  rw [show 2*(R-1)+1 = 2*R-1 by omega]
  obtain ⟨hpos,hneg⟩ := roof_le_iff hn hR hp
  constructor
  · intro h
    by_contra e
    exact accepts_opp hF hi hs (lower_roof hn hR) hp (hneg e) hm h
  · exact fun h => accepts_mono (hpos h) hm

namespace Edge
open Bridge Score ShiftedEquality

variable {n R k j : ℕ} {P : Trace} {f : Block → Prop} {χ : Trace → Prop}

/-- A bridge from 2k whose first visit to zero is at time 2R-2,
followed by one down step and one up step. -/
def spare (R k : ℕ) (s : ℕ) : ℤ :=
  if s < 2*R then min (2*(k:ℤ)+s) (2*(R:ℤ)-2-s) else 0

lemma spare_walk (hn : n = 2*R) (hk : 1 ≤ k) (hkr : k < R) :
    Walk n (2*(k:ℤ)) (2*(R:ℤ)-n) (spare R k) := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [spare,ite_eq_left (show 0 < 2*R by omega)]
    omega
  · rw [spare,ite_eq_right (show ¬ (n < 2*R) by omega)]
    omega
  · intro i hi
    rw [spare,ite_eq_right (show ¬ (i < 2*R) by omega)]
  · intro i hi
    simp only [spare,ite_eq_left (show i < 2*R by omega)]
    split_ifs <;> omega

lemma spare_pos (hk : 1 ≤ k) {s : ℕ} (hs : s+2 < 2*R) :
    0 < spare R k s := by
  rw [spare,ite_eq_left (show s < 2*R by omega)]
  omega

lemma balanced_strict (hn : n = 2*R) (hk : 1 ≤ k) (hkr : k < R)
    (hj : j < R-1) :
    payoff n R k (fun P => 0 < P (2*j+1)) <
    payoff n R k (fun P => 0 < P (2*(R-1)+1)) := by
  let u := 2*j+1
  let v := 2*(R-1)+1
  have hu : u+2 < 2*R := by dsimp [u]; omega
  have hv : v+1 = 2*R := by dsimp [v]; omega
  have hu' : u ≤ n := by omega
  have hv' : v ≤ n := by omega
  let y := 2*(R:ℤ)-n
  have hy : y = 0 := by dsimp [y]; omega
  let X := paths n 0 y
  let Y := paths n (2*(k:ℤ)) y
  let pre := fun p : Trace => 0 < p u
  let fin := fun p : Trace => 0 < p v
  let A := X.filter (fun p => pre p ∧ ¬fin p)
  let B := X.filter (fun p => fin p ∧ ¬pre p)
  let C := Y.filter (fun p => pre p ∧ ¬fin p)
  let D := Y.filter (fun p => fin p ∧ ¬pre p)
  have hAB : A.card ≤ B.card := by
    apply card_le_card_of_injOn (fun p : Trace => -p)
    · intro p hp
      obtain ⟨hp,hpos,hneg⟩ := mem_filter.mp hp
      have h : Walk n 0 y p := mem_paths.mp hp
      have h' : Walk n 0 y (-p) := by simpa [hy] using Sync.neg_walk h
      have hpar := h.parity v hv'
      change 0 < p u at hpos
      change ¬0 < p v at hneg
      refine mem_filter.mpr ⟨mem_paths.mpr h',?_,?_⟩
      · change 0 < -p v
        omega
      · change ¬0 < -p u
        omega
    · exact fun _ _ _ _ e => neg_injective e
  have hwC : spare R k ∈ C := by
    refine mem_filter.mpr ⟨mem_paths.mpr (spare_walk hn hk hkr),spare_pos hk hu,?_⟩
    change ¬0 < spare R k v
    rw [spare,ite_eq_left (show v < 2*R by omega)]
    omega
  have hDC : D.card < C.card := by
    refine lt_of_le_of_lt ?_ (card_erase_lt_of_mem hwC)
    apply card_le_card_of_injOn (reverseMiddle n)
    · intro p hp
      obtain ⟨hp,hpos,hneg⟩ := mem_filter.mp hp
      have h : Walk n (2*(k:ℤ)) y p := mem_paths.mp hp
      change 0 < p v at hpos
      change ¬0 < p u at hneg
      have hpar := h.parity u hu'
      have hu0 : p u < 0 := by dsimp [u] at hneg hpar ⊢; omega
      obtain ⟨t,_,ht,he⟩ := crossing h.2.2.2 (Nat.zero_le u) hu'
        (show 0 ≤ p 0 by rw [h.1]; omega) hu0.le
      obtain ⟨h0,ht0⟩ := hit_first he
      obtain ⟨hl,hln,hln'⟩ := hit_last (h.2.1.trans hy) le_rfl
      have hnew : Walk n (2*(k:ℤ)) y (reverseMiddle n p) :=
        valid_neg h h0 hl hln'
      refine mem_erase.mpr ⟨?_,mem_filter.mpr ⟨mem_paths.mpr hnew,?_,?_⟩⟩
      · intro e
        have hfirst : reverseMiddle n p (firstHit p 0) = 0 :=
          (flip_zero _ _ p _).mpr h0
        rw [e] at hfirst
        have hh := spare_pos (R := R) hk (show firstHit p 0 + 2 < 2*R by omega)
        omega
      · change 0 < reverseMiddle n p u
        simp only [reverseMiddle,negSeg,ite_eq_left (show
          firstHit p 0 ≤ u ∧ u ≤ lastZero n p by omega)]
        omega
      · change ¬0 < reverseMiddle n p v
        simp only [reverseMiddle,negSeg,ite_eq_left (show
          firstHit p 0 ≤ v ∧ v ≤ lastZero n p by omega)]
        omega
    · intro p _ q _ e
      simpa only [undo_middle] using congrArg (reverseMiddle n) e
  have hab' : (A.card:ℝ) ≤ B.card := by exact_mod_cast hAB
  have hdc' : (D.card:ℝ) < C.card := by exact_mod_cast hDC
  have hX : count X pre - count X fin = (A.card:ℝ) - B.card := count_diff X pre fin
  have hY : count Y pre - count Y fin = (C.card:ℝ) - D.card := count_diff Y pre fin
  change count X pre - count Y pre < count X fin - count Y fin
  linarith only [hab',hdc',hX,hY]

end Edge

/-- On a balanced ground set the last majority has strictly greater
signed score than every earlier coordinate at every depth below R. -/
theorem balanced_majority_strict {n R k j : ℕ} (hn : n = 2*R)
    (hk : 1 ≤ k) (hkr : k < R) (hj : j < R-1) :
    score n R k (majority n R j) < score n R k (majority n R (R-1)) := by
  have h := Edge.balanced_strict hn hk hkr hj
  rw [←Score.maj_gain (by omega : 2*R ≤ n) (show j < R by omega),
      ←Score.maj_gain (by omega : 2*R ≤ n) (show R-1 < R by omega)] at h
  unfold gain at h
  rw [ite_eq_left hkr.le,ite_eq_left hkr.le] at h
  unfold score
  exact_mod_cast h

namespace Edge
open Bridge Score ShiftedEquality
variable {n R k : ℕ} {f : Block → Prop} {χ : Trace → Prop} {S : Block}

lemma optimal_sign (hn : n = 2*R) (hk : 2 ≤ k) (hkr : k < R) (hf : MonInt R f)
    (hopt : Optimal n R k (fun P => f (signs R P))) :
    ∀ S ⊆ range R, f S ↔ R-1 ∈ S := by
  obtain ⟨j,hj⟩ := choose_index (by omega : 0 < R) hf
  have hle : payoff n R k (fun P => f (signs R P)) ≤
      payoff n R k (fun P => 0 < P (2*j+1)) :=
    bound_at hn.symm.le (by omega) hf hj
  have hjR := hj.1
  have he : j = R-1 := by
    by_contra hne
    exact not_lt_of_ge (le_trans (hopt (R-1) (by omega)) hle)
      (balanced_strict hn (by omega) hkr (by omega))
  have hs : f {j} := by
    by_contra h
    exact not_lt_of_ge (hopt j hjR)
      (StrictBridge.strict_at hn.symm.le (by omega) hf hj (Or.inr (by omega))
        (Or.inl (by omega)) h)
  rw [←he]
  exact StrictBridge.singleton_coordinate hf hjR hs

lemma edge_expose (hn : n = 2*R) (hk : 2 ≤ k) (hkr : k < R)
    (hc : ∀ P Q, P ≤ Q → χ P → χ Q) (ho : Opposite n R χ)
    (hopt : Optimal n R k χ) (hS : S ⊆ range R) (b : ℝ) (hb : b = 1 ∨ b = -1) :
      b * count (fibre n R 0 S) χ ≤
        b * ((fibre n R 0 S).card * (if R-1 ∈ S then (1:ℝ) else 0)) := by
  let N : ℝ := (fibre n R 0 S).card
  let M : ℝ := N+1
  let w := fun U => M * ratio n R k U + (if U = S then b else 0)
  obtain ⟨x,hx,hw⟩ := Sync.support hn.symm.le χ w
  let f := fun U => χ (x U)
  let φ := fun P => f (signs R P)
  have hf : MonInt R f := Sync.sample hx χ hc ho
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hM : 0 ≤ M := by dsimp [M]; linarith
  have hcount : 0 ≤ count (fibre n R 0 S) χ := Nat.cast_nonneg _
  have hbound : count (fibre n R 0 S) χ ≤ N := by
    unfold count N
    exact_mod_cast card_le_card (filter_subset _ _)
  have hpert : M * payoff n R k χ + b * count (fibre n R 0 S) χ ≤
      M * payoff n R k φ + b * (N * (if f S then (1:ℝ) else 0)) := by
    dsimp only [w] at hw
    rw [bump n R k S hS M b (fun U => count (fibre n R 0 U) χ),
        bump n R k S hS M b (fun U =>
          (fibre n R 0 U).card * (if χ (x U) then (1:ℝ) else 0))] at hw
    dsimp only [φ]
    rw [representation hn.symm.le k f]
    exact le_trans (add_le_add_left (mul_le_mul_of_nonneg_left
      (majorize hn.symm.le k χ hc) hM) _) hw
  have hge : payoff n R k χ ≤ payoff n R k φ := by
    by_contra! e
    have hh := mul_le_mul_of_nonneg_left (payoff_gap e) hM
    rw [mul_add,mul_one] at hh
    have hsmall : b * (N * (if f S then (1:ℝ) else 0)) -
        b * count (fibre n R 0 S) χ ≤ N := by
      rcases hb with rfl | rfl <;> split <;> linarith only [hN,hcount,hbound]
    have hscale : M = N+1 := rfl
    linarith only [hh,hsmall,hpert,hscale]
  have hj' := optimal_sign hn hk hkr hf (fun j hj => le_trans (hopt j hj) hge)
  have hle : payoff n R k φ ≤ payoff n R k χ := by
    obtain ⟨u,hu⟩ := Bridge.choose_index (by omega : 0 < R) hf
    exact le_trans (Bridge.bound_at hn.symm.le (by omega : 1 ≤ k) hf hu) (hopt u hu.1)
  rw [le_antisymm hge hle] at hpert
  have hbool : (if f S then (1:ℝ) else 0) = if R-1 ∈ S then 1 else 0 := by
    simp only [hj' S hS]
  rw [hbool] at hpert
  exact le_of_add_le_add_left hpert

lemma edge_path (hn : n = 2*R) (hk : 2 ≤ k) (hkr : k < R)
    (hc : ∀ P Q, P ≤ Q → χ P → χ Q) (ho : Opposite n R χ)
    (hopt : Optimal n R k χ) :
    ∀ P, Walk n 0 (2*(R:ℤ)-n) P → (χ P ↔ 0 < P (2*(R-1)+1)) := by
  intro P hp
  let S := signs R P
  let U := fibre n R 0 S
  have pv : P ∈ U := mem_fibre.mpr ⟨hp,rfl⟩
  have hsign : R-1 ∈ S ↔ 0 < P (2*(R-1)+1) := by
    simp [S,show R-1 < R by omega]
  rw [←hsign]
  constructor
  · intro h
    have hbias := edge_expose hn hk hkr hc ho hopt (signs_sub R P) 1 (Or.inl rfl)
    by_contra e
    have hcount : 0 < count U χ := by
      unfold count
      exact_mod_cast card_pos.mpr ⟨P,mem_filter.mpr ⟨pv,h⟩⟩
    change 1 * count U χ ≤ 1 * ((U.card:ℝ) * if R-1 ∈ S then 1 else 0) at hbias
    rw [ite_eq_right e] at hbias
    linarith
  · intro h
    have hbias := edge_expose hn hk hkr hc ho hopt (signs_sub R P) (-1) (Or.inr rfl)
    by_contra e
    have hcount : count U χ < (U.card:ℝ) := by
      unfold count
      have hs : U.filter χ ⊂ U :=
        ⟨filter_subset _ _, fun hsub => e (mem_filter.mp (hsub pv)).2⟩
      exact_mod_cast card_lt_card hs
    change -1 * count U χ ≤ -1 * ((U.card:ℝ) * if R-1 ∈ S then 1 else 0) at hbias
    rw [ite_eq_left h] at hbias
    linarith

end Edge

open Edge in
theorem shifted_balanced {n R k : ℕ} {F : Fam} (hn : n = 2*R)
    (hk : 1 ≤ k) (hkr : k < R) (hF : F ⊆ layer n R)
    (hi : Inter F) (hs : Shifted n R F) (hne : F.Nonempty)
    (hopt : ∀ j < R, score n R k (majority n R j) ≤ score n R k F) :
    F = majority n R (R-1) := by
  by_cases e : k = 1
  · subst k
    exact shifted_one hn.symm.le (by omega) hF hi hs hne hopt
  apply shifted_of_sign hn.symm.le (by omega) hF hs
  exact edge_path hn (by omega) hkr (fun _ _ h => accepts_mono h)
    (fun _ _ hp hq h => accepts_opp hF hi hs hp hq h) (shifted_opt hn.symm.le hkr.le hF hs hopt)

end Deep
end

/- ===== 20. WeightedEquality ===== -/

/-
Nonnegative real combinations of arbitrary-depth gains.
The equality case uses a finite gap between attainable real payoffs,
so no rationality assumption on the coefficients is needed.
-/

noncomputable section
open Finset
open scoped Classical
namespace Deep
namespace Weighted
open Bridge Score ShiftedEquality

variable {n R k i j : ℕ} {S : Block} {F : Fam} {χ : Trace → Prop}
variable {K : Finset ℕ} {w : ℕ → ℝ}

def objective (n R : ℕ) (K : Finset ℕ) (w : ℕ → ℝ) (χ : Trace → Prop) : ℝ :=
  ∑ k ∈ K, w k * payoff n R k χ

def Opt (n R : ℕ) (K : Finset ℕ) (w : ℕ → ℝ) (χ : Trace → Prop) : Prop :=
  ∀ j < R, objective n R K w (fun P => 0 < P (2*j+1)) ≤ objective n R K w χ

def combined (n R : ℕ) (K : Finset ℕ) (w : ℕ → ℝ) (S : Block) : ℝ :=
  ∑ k ∈ K, w k * ratio n R k S

lemma balanced_weak (hn : n = 2*R)
    (hj : j < R-1) :
    payoff n R k (fun P => 0 < P (2*j+1)) ≤
    payoff n R k (fun P => 0 < P (2*(R-1)+1)) := by
  let u := 2*j+1
  let v := 2*(R-1)+1
  have hu : u+2 < 2*R := by dsimp [u]; omega
  have hv : v+1 = 2*R := by dsimp [v]; omega
  have hu' : u ≤ n := by omega
  have hv' : v ≤ n := by omega
  let y := 2*(R:ℤ)-n
  have hy : y = 0 := by dsimp [y]; omega
  let X := paths n 0 y
  let Y := paths n (2*(k:ℤ)) y
  let pre := fun p : Trace => 0 < p u
  let fin := fun p : Trace => 0 < p v
  let A := X.filter (fun p => pre p ∧ ¬fin p)
  let B := X.filter (fun p => fin p ∧ ¬pre p)
  let C := Y.filter (fun p => pre p ∧ ¬fin p)
  let D := Y.filter (fun p => fin p ∧ ¬pre p)
  have hAB : A.card ≤ B.card := by
    apply card_le_card_of_injOn (fun p : Trace => -p)
    · intro p hp
      obtain ⟨hp,hpos,hneg⟩ := mem_filter.mp hp
      have h : Walk n 0 y p := mem_paths.mp hp
      have h' : Walk n 0 y (-p) := by simpa [hy] using Sync.neg_walk h
      have hpar := h.parity v hv'
      change 0 < p u at hpos
      change ¬0 < p v at hneg
      refine mem_filter.mpr ⟨mem_paths.mpr h',?_,?_⟩
      · change 0 < -p v
        omega
      · change ¬0 < -p u
        omega
    · exact fun _ _ _ _ e => neg_injective e
  have hDC : D.card ≤ C.card := by
    apply card_le_card_of_injOn (reverseMiddle n)
    · intro p hp
      obtain ⟨hp,hpos,hneg⟩ := mem_filter.mp hp
      have h : Walk n (2*(k:ℤ)) y p := mem_paths.mp hp
      change 0 < p v at hpos
      change ¬0 < p u at hneg
      have hpar := h.parity u hu'
      have hu0 : p u < 0 := by dsimp [u] at hneg hpar ⊢; omega
      obtain ⟨t,_,ht,he⟩ := crossing h.2.2.2 (Nat.zero_le u) hu'
        (show 0 ≤ p 0 by rw [h.1]; omega) hu0.le
      obtain ⟨h0,ht0⟩ := hit_first he
      obtain ⟨hl,hln,hln'⟩ := hit_last (h.2.1.trans hy) le_rfl
      have hnew : Walk n (2*(k:ℤ)) y (reverseMiddle n p) :=
        valid_neg h h0 hl hln'
      refine mem_filter.mpr ⟨mem_paths.mpr hnew,?_,?_⟩
      · change 0 < reverseMiddle n p u
        simp only [reverseMiddle,negSeg,ite_eq_left (show
          firstHit p 0 ≤ u ∧ u ≤ lastZero n p by omega)]
        omega
      · change ¬0 < reverseMiddle n p v
        simp only [reverseMiddle,negSeg,ite_eq_left (show
          firstHit p 0 ≤ v ∧ v ≤ lastZero n p by omega)]
        omega
    · intro p _ q _ e
      simpa only [undo_middle] using congrArg (reverseMiddle n) e
  have hab' : (A.card:ℝ) ≤ B.card := by exact_mod_cast hAB
  have hdc' : (D.card:ℝ) ≤ C.card := by exact_mod_cast hDC
  have hX : count X pre - count X fin = (A.card:ℝ) - B.card := count_diff X pre fin
  have hY : count Y pre - count Y fin = (C.card:ℝ) - D.card := count_diff Y pre fin
  change count X pre - count Y pre ≤ count X fin - count Y fin
  linarith only [hab',hdc',hX,hY]

lemma balanced_lt (hn : n = 2*R) (hj : j < R-1)
    (hk : ∀ k ∈ K, 1 ≤ k) (hw : ∀ k ∈ K, 0 ≤ w k)
    (hpos : ∃ k ∈ K, k < R ∧ 0 < w k) :
    objective n R K w (fun P => 0 < P (2*j+1)) <
    objective n R K w (fun P => 0 < P (2*(R-1)+1)) := by
  obtain ⟨k,he,hkr,hp⟩ := hpos
  refine sum_lt_sum (fun u h => mul_le_mul_of_nonneg_left
    (balanced_weak hn hj) (hw u h)) ?_
  exact ⟨k,he,mul_lt_mul_of_pos_left (Edge.balanced_strict hn (hk k he) hkr hj) hp⟩

lemma sign_bound {f : Block → Prop} (hn : 2*R ≤ n)
    (hf : MonInt R f) (hj : GoodIndex R f j)
    (hk : ∀ k ∈ K, 1 ≤ k) (hw : ∀ k ∈ K, 0 ≤ w k) :
    objective n R K w (fun P => f (signs R P)) ≤
    objective n R K w (fun P => 0 < P (2*j+1)) :=
  sum_le_sum fun u hu =>
    mul_le_mul_of_nonneg_left (bound_at hn (hk u hu) hf hj) (hw u hu)

lemma sign_optimal {f : Block → Prop} (hn : 2*R ≤ n) (hR : 0 < R)
    (hk : ∀ k ∈ K, 1 ≤ k) (hw : ∀ k ∈ K, 0 ≤ w k)
    (hdeep : ∃ k ∈ K, 2 ≤ k ∧ 0 < w k)
    (hcase : 2*R < n ∨ ∃ k ∈ K, k < R ∧ 0 < w k)
    (hf : MonInt R f) (hopt : Opt n R K w (fun P => f (signs R P))) :
    ∃ j < R, (2*R < n ∨ j+1 = R) ∧ (∀ U ⊆ range R, f U ↔ j ∈ U) := by
  obtain ⟨j,hj⟩ := choose_index hR hf
  have hjR := hj.1
  have hs : 2*R < n ∨ j+1 = R := by
    by_contra! h
    have hb : n = 2*R := by omega
    have hlt := balanced_lt hb (show j < R-1 by omega) hk hw (hcase.resolve_left (not_lt_of_ge h.1))
    exact not_lt_of_ge (le_trans (hopt (R-1) (by omega)) (sign_bound hn hf hj hk hw)) hlt
  have hsing : f {j} := by
    by_contra he
    apply not_lt_of_ge (hopt j hjR)
    refine sum_lt_sum (fun u hu => mul_le_mul_of_nonneg_left
      (bound_at hn (hk u hu) hf hj) (hw u hu)) ?_
    obtain ⟨k,hk',hk2,hpos⟩ := hdeep
    exact ⟨k,hk',mul_lt_mul_of_pos_left
      (StrictBridge.strict_at hn (hk k hk') hf hj hs (Or.inl hk2) he) hpos⟩
  exact ⟨j,hjR,hs,StrictBridge.singleton_coordinate hf hjR hsing⟩

lemma repr_signs (hn : 2*R ≤ n) (f : Block → Prop) (K : Finset ℕ) (w : ℕ → ℝ) :
    objective n R K w (fun P => f (signs R P)) =
      ∑ U ∈ (range R).powerset, combined n R K w U *
        ((fibre n R 0 U).card * (if f U then (1:ℝ) else 0)) := by
  unfold objective
  simp_rw [representation hn]
  exact rearrange n R K w (fun U => (fibre n R 0 U).card * (if f U then (1:ℝ) else 0))

lemma combined_majorize (hn : 2*R ≤ n) (hc : ∀ P Q, P ≤ Q → χ P → χ Q)
    (hw : ∀ k ∈ K, 0 ≤ w k) :
    objective n R K w χ ≤
      ∑ U ∈ (range R).powerset, combined n R K w U * count (fibre n R 0 U) χ := by
  unfold combined
  rw [←rearrange n R K w (fun U => count (fibre n R 0 U) χ)]
  exact sum_le_sum fun k h => mul_le_mul_of_nonneg_left (majorize hn k χ hc) (hw k h)

/-- A finite strict gap from a fixed target to every smaller value. -/
lemma finite_gap (V : Finset ℝ) (z : ℝ) :
    ∃ δ > 0, ∀ y ∈ V, y < z → y+δ ≤ z := by
  by_cases h : (V.filter (fun v => v < z)).Nonempty
  · obtain ⟨m,hm,htop⟩ := exists_max_image _ id h
    refine ⟨z-m,sub_pos.mpr (mem_filter.mp hm).2,?_⟩
    intro y hy hlt
    have hle : y ≤ m := htop _ (mem_filter.mpr ⟨hy,hlt⟩)
    linarith
  · exact ⟨1,one_pos,fun y hy hlt => False.elim (h ⟨y,mem_filter.mpr ⟨hy,hlt⟩⟩)⟩

lemma sample_gap (hn : 2*R ≤ n) (K : Finset ℕ) (w : ℕ → ℝ) (χ : Trace → Prop) :
    ∃ δ > 0, ∀ x, Sync.Good n R x →
      objective n R K w (fun P => χ (x (signs R P))) < objective n R K w χ →
      objective n R K w (fun P => χ (x (signs R P))) + δ ≤ objective n R K w χ := by
  obtain ⟨V,hV⟩ := Sync.choices n R (fun U p => combined n R K w U *
    ((fibre n R 0 U).card * (if χ p then (1:ℝ) else 0))) _ (Subset.refl _)
  obtain ⟨δ,hδ,hgap⟩ := finite_gap V (objective n R K w χ)
  refine ⟨δ,hδ,?_⟩
  intro x hx hlt
  apply hgap _ _ hlt
  rw [repr_signs hn (fun U => χ (x U)) K w]
  exact hV x hx

lemma perturb (n R : ℕ) (K : Finset ℕ) (w : ℕ → ℝ) (S : Block) (hs : S ⊆ range R)
    (M δ b : ℝ) (g : Block → ℝ) :
    (∑ U ∈ (range R).powerset,
      (M * combined n R K w U + (if U = S then δ*b else 0)) * g U) =
    M * (∑ U ∈ (range R).powerset, combined n R K w U * g U) + δ * (b * g S) := by
  simp only [add_mul, mul_assoc, sum_add_distrib, ← mul_sum, ite_mul, zero_mul]
  simp [hs]

lemma expose_one (hn : 2*R ≤ n) (hR : 0 < R)
    (hk : ∀ k ∈ K, 1 ≤ k) (hw : ∀ k ∈ K, 0 ≤ w k)
    (hdeep : ∃ k ∈ K, 2 ≤ k ∧ 0 < w k)
    (hcase : 2*R < n ∨ ∃ k ∈ K, k < R ∧ 0 < w k)
    (hc : ∀ P Q, P ≤ Q → χ P → χ Q) (ho : Opposite n R χ)
    (hopt : Opt n R K w χ) (hS : S ⊆ range R) (b : ℝ) (hb : b = 1 ∨ b = -1) :
    ∃ x, Sync.Good n R x ∧ ∃ j < R, (2*R < n ∨ j+1 = R) ∧ Coordinate R χ x j ∧
      b * count (fibre n R 0 S) χ ≤
        b * ((fibre n R 0 S).card * (if j ∈ S then (1:ℝ) else 0)) := by
  obtain ⟨δ,hδ,hgap⟩ := sample_gap hn K w χ
  let N : ℝ := (fibre n R 0 S).card
  let M : ℝ := N+1
  let W := fun U => M * combined n R K w U + (if U = S then δ*b else 0)
  obtain ⟨x,hx,hW⟩ := Sync.support hn χ W
  let f := fun U => χ (x U)
  let φ := fun P => f (signs R P)
  have hf : MonInt R f := Sync.sample hx χ hc ho
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hM : 0 ≤ M := by dsimp [M]; linarith
  have hcount : 0 ≤ count (fibre n R 0 S) χ := Nat.cast_nonneg _
  have hbound : count (fibre n R 0 S) χ ≤ N := by
    unfold count N
    exact_mod_cast card_le_card (filter_subset _ _)
  have hpert : M * objective n R K w χ + δ * (b * count (fibre n R 0 S) χ) ≤
      M * objective n R K w φ + δ * (b * (N * (if f S then (1:ℝ) else 0))) := by
    dsimp only [W] at hW
    rw [perturb n R K w S hS M δ b (fun U => count (fibre n R 0 U) χ),
        perturb n R K w S hS M δ b (fun U =>
          (fibre n R 0 U).card * (if χ (x U) then (1:ℝ) else 0))] at hW
    dsimp only [φ]
    rw [repr_signs hn f K w]
    exact le_trans (add_le_add_left (mul_le_mul_of_nonneg_left
      (combined_majorize hn hc hw) hM) _) hW
  have hge : objective n R K w χ ≤ objective n R K w φ := by
    by_contra! e
    have hsmall : b * (N * (if f S then (1:ℝ) else 0)) -
        b * count (fibre n R 0 S) χ ≤ N := by
      rcases hb with rfl | rfl <;> split <;> linarith only [hN,hcount,hbound]
    have hh := mul_le_mul_of_nonneg_left (hgap x hx e) hM
    have hd := mul_le_mul_of_nonneg_left hsmall hδ.le
    rw [mul_add] at hh
    rw [mul_sub] at hd
    have hscale : δ*N < M*δ := by dsimp [M]; linarith only [hδ]
    change M * objective n R K w φ + M * δ ≤ M * objective n R K w χ at hh
    linarith only [hh,hd,hpert,hscale]
  obtain ⟨j,hj,hs,hj'⟩ := sign_optimal hn hR hk hw hdeep hcase hf
    (fun j hj => le_trans (hopt j hj) hge)
  have hle : objective n R K w φ ≤ objective n R K w χ := by
    obtain ⟨u,hu⟩ := Bridge.choose_index hR hf
    exact le_trans (sign_bound hn hf hu hk hw) (hopt u hu.1)
  refine ⟨x,hx,j,hj,hs,hj',?_⟩
  rw [le_antisymm hge hle] at hpert
  have hbool : (if f S then (1:ℝ) else 0) = if j ∈ S then 1 else 0 := by
    simp only [hj' S hS]
  rw [hbool] at hpert
  exact le_of_mul_le_mul_left (le_of_add_le_add_left hpert) hδ

lemma path_optimal (hn : 2*R ≤ n) (hR : 0 < R)
    (hk : ∀ k ∈ K, 1 ≤ k) (hw : ∀ k ∈ K, 0 ≤ w k)
    (hdeep : ∃ k ∈ K, 2 ≤ k ∧ 0 < w k)
    (hcase : 2*R < n ∨ ∃ k ∈ K, k < R ∧ 0 < w k)
    (hc : ∀ P Q, P ≤ Q → χ P → χ Q) (ho : Opposite n R χ)
    (hopt : Opt n R K w χ) :
    ∃ j < R, (2*R < n ∨ j+1 = R) ∧
      ∀ P, Walk n 0 (2*(R:ℤ)-n) P → (χ P ↔ 0 < P (2*j+1)) := by
  obtain ⟨x,hx,j,hj,hcase',hxj,_⟩ :=
    expose_one hn hR hk hw hdeep hcase hc ho hopt (empty_subset (range R)) 1 (Or.inl rfl)
  refine ⟨j,hj,hcase',?_⟩
  intro P hp
  let S := signs R P
  let U := fibre n R 0 S
  have pv : P ∈ U := mem_fibre.mpr ⟨hp,rfl⟩
  have hsign : j ∈ S ↔ 0 < P (2*j+1) := by simp [S,hj]
  rw [←hsign]
  constructor
  · intro h
    obtain ⟨y,hy,i,hi,_,hyi,hbias⟩ :=
      expose_one hn hR hk hw hdeep hcase hc ho hopt (signs_sub R P) 1 (Or.inl rfl)
    have he := unique_coord hn ho hx hy hj hi hxj hyi
    subst i
    by_contra e
    have hcount : 0 < count U χ := by
      unfold count
      exact_mod_cast card_pos.mpr ⟨P,mem_filter.mpr ⟨pv,h⟩⟩
    change 1 * count U χ ≤ 1 * ((U.card:ℝ) * if j ∈ S then 1 else 0) at hbias
    rw [ite_eq_right e] at hbias
    linarith
  · intro h
    obtain ⟨y,hy,i,hi,_,hyi,hbias⟩ :=
      expose_one hn hR hk hw hdeep hcase hc ho hopt (signs_sub R P) (-1) (Or.inr rfl)
    have he := unique_coord hn ho hx hy hj hi hxj hyi
    subst i
    by_contra e
    have hcount : count U χ < (U.card:ℝ) := by
      unfold count
      have hs : U.filter χ ⊂ U :=
        ⟨filter_subset _ _, fun hsub => e (mem_filter.mp (hsub pv)).2⟩
      exact_mod_cast card_lt_card hs
    change -1 * count U χ ≤ -1 * ((U.card:ℝ) * if j ∈ S then 1 else 0) at hbias
    rw [ite_eq_left h] at hbias
    linarith


/-- If the only nonzero coefficients are at depth one, the real
objective is a positive multiple of the depth-one score. -/
lemma reduce_one (K : Finset ℕ) (w : ℕ → ℝ)
    (hk : ∀ k ∈ K, 1 ≤ k) (hw : ∀ k ∈ K, 0 ≤ w k)
    (hwpos : ∃ k ∈ K, 0 < w k) (hdeep : ¬∃ k ∈ K, 2 ≤ k ∧ 0 < w k) :
    0 < w 1 ∧ ∀ G : Fam, (∑ k ∈ K, w k * gain n R k G) = w 1 * gain n R 1 G := by
  obtain ⟨k,hk',hw'⟩ := hwpos
  have he : k = 1 := by
    have h1 := hk k hk'
    by_contra h
    exact hdeep ⟨k,hk',by omega,hw'⟩
  subst k
  refine ⟨hw',?_⟩
  intro G
  apply sum_eq_single_of_mem 1 hk'
  intro k hmem hne
  have h0 : w k = 0 := by
    refine le_antisymm ?_ (hw k hmem)
    by_contra! hpos
    have h1 := hk k hmem
    exact hdeep ⟨k,hmem,by omega,hpos⟩
  rw [h0,zero_mul]

end Weighted

/-- The balanced endpoint is the unique maximizing majority whenever
some positive coefficient has depth strictly below R. -/
theorem weighted_balanced_strict {n R j : ℕ} (hn : n = 2*R) (hj : j < R-1)
    (K : Finset ℕ) (w : ℕ → ℝ)
    (hk : ∀ k ∈ K, 1 ≤ k) (hw : ∀ k ∈ K, 0 ≤ w k)
    (hpos : ∃ k ∈ K, k < R ∧ 0 < w k) :
    (∑ k ∈ K, w k * gain n R k (majority n R j)) <
    ∑ k ∈ K, w k * gain n R k (majority n R (R-1)) := by
  simp_rw [Score.maj_gain hn.symm.le (show j < R by omega),
           Score.maj_gain hn.symm.le (show R-1 < R by omega)]
  exact Weighted.balanced_lt hn hj hk hw hpos

/-- The complete shifted equality statement, with arbitrary finite
nonnegative real coefficients and at least one positive weight. -/
theorem weighted_shifted_equality {n R : ℕ} {F : Fam}
    (hn : 2*R ≤ n) (hR : 0 < R) (K : Finset ℕ) (w : ℕ → ℝ)
    (hk : ∀ k ∈ K, 1 ≤ k) (hw : ∀ k ∈ K, 0 ≤ w k)
    (hwpos : ∃ k ∈ K, 0 < w k)
    (hcase : 2*R < n ∨ ∃ k ∈ K, k < R ∧ 0 < w k)
    (hF : F ⊆ layer n R) (hi : Inter F) (hs : Shifted n R F) (hne : F.Nonempty)
    (hopt : ∀ j < R, (∑ k ∈ K, w k * gain n R k (majority n R j)) ≤
       ∑ k ∈ K, w k * gain n R k F) :
    ∃ j < R, (2*R < n ∨ j+1 = R) ∧ F = majority n R j := by
  by_cases hdeep : ∃ k ∈ K, 2 ≤ k ∧ 0 < w k
  · have hh : Weighted.Opt n R K w (accepts n F) := by
      intro j hj
      have h := hopt j hj
      simp_rw [Score.maj_gain hn hj,Score.shifted_gain hn hF hs] at h
      exact h
    obtain ⟨j,hj,hcase',hp⟩ := Weighted.path_optimal hn hR hk hw hdeep hcase
      (fun _ _ h => accepts_mono h)
      (fun _ _ hp hq h => accepts_opp hF hi hs hp hq h) hh
    exact ⟨j,hj,hcase',Edge.shifted_of_sign hn hj hF hs hp⟩
  obtain ⟨hw1,he⟩ := Weighted.reduce_one (n := n) (R := R) K w hk hw hwpos hdeep
  refine ⟨R-1,by omega,Or.inr (by omega),shifted_one hn hR hF hi hs hne ?_⟩
  intro j hj
  have h := hopt j hj
  rw [he,he] at h
  have hh := le_of_mul_le_mul_left h hw1
  unfold gain at hh
  simp only [ite_eq_left (show 1 ≤ R by omega)] at hh
  unfold score
  exact_mod_cast hh

end Deep
end

/- ===== 21. Price ===== -/

/-
Arbitrary nonnegative prices on the lower shadows.
-/

noncomputable section
open Finset
open scoped Classical
namespace Deep

def price (n R : ℕ) (K : Finset ℕ) (w : ℕ → ℝ) (a : ℝ) (F : Fam) : ℝ :=
  a * F.card - ∑ k ∈ K, w k * (shad n (R-k) F).card

end Deep
end

/- ===== 22. Prefix ===== -/

noncomputable section
open Finset
open scoped Classical
namespace Deep.Free

/-- Relative number of bridges of length 2h from 2k vs from 0. -/
def rel (h k : ℕ) : ℝ :=
  ((paths (2*h) (2*(k:ℤ)) 0).card : ℝ) / (paths (2*h) 0 0).card

lemma rel_nonneg (h k : ℕ) : 0 ≤ rel h k := by
  unfold rel
  positivity

lemma paths_layer (n m : ℕ) (a b : ℤ) (he : a+2*(m:ℤ)-n=b) :
    paths n a b = (layer n m).image (path n a) := by
  ext P
  rw [mem_paths,mem_image]
  constructor
  · intro hp
    obtain ⟨A,hs,rfl⟩ := hp.repr
    have h := hp.2.1
    rw [path_end _ hs] at h
    exact ⟨A,mem_layer.mpr ⟨hs,by omega⟩,rfl⟩
  · rintro ⟨A,hA,rfl⟩
    have hw := path_walk n a A
    obtain ⟨hs,ha⟩ := mem_layer.mp hA
    rwa [path_end _ hs,ha,he] at hw

lemma card_paths (n m : ℕ) (a b : ℤ) (he : a+2*(m:ℤ)-n=b) :
    (paths n a b).card = n.choose m := by
  rw [paths_layer n m a b he,card_image_of_injOn]
  · simp [layer]
  · intro P hp Q hq h
    exact Maj.path_injective (mem_layer.mp hp).1 (mem_layer.mp hq).1 h

lemma count_paths (n m : ℕ) (a b : ℤ) (he : a+2*(m:ℤ)-n=b)
    (χ : Trace → Prop) :
    count (paths n a b) χ =
    ∑ A ∈ layer n m, if χ (path n a A) then (1:ℝ) else 0 := by
  rw [← Heat.sum_count, paths_layer n m a b he, sum_image]
  intro P hp Q hq h
  exact Maj.path_injective (mem_layer.mp hp).1 (mem_layer.mp hq).1 h

lemma impossible {h k : ℕ} (hk : h < k) : paths (2*h) (2*(k:ℤ)) 0 = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro P hp
  have p := mem_paths.mp hp
  have a := p.finish 0 (by omega)
  rw [p.1] at a
  omega

lemma rel_eq {h k : ℕ} (hk : k ≤ h) :
    rel h k = ((2*h).choose (h-k) : ℝ) / (2*h).choose h := by
  rw [rel,card_paths _ (h-k) _ _ (by omega),card_paths _ h _ _ (by omega)]

lemma rel_zero {h k : ℕ} (hk : h < k) : rel h k = 0 := by
  simp [rel,impossible hk]

lemma rel_mul (h k : ℕ) :
    rel h k * (paths (2*h) 0 0).card = (paths (2*h) (2*(k:ℤ)) 0).card := by
  have hpos : 0 < (paths (2*h) 0 0).card := by
    rw [card_paths _ h _ _ (by omega)]
    exact Nat.choose_pos (by omega)
  exact div_mul_cancel₀ _ (by exact_mod_cast hpos.ne')

lemma grow (n m : ℕ) :
    (n+2).choose (m+1) * (m+1) * (n+1-m) =
    (n+2) * (n+1) * n.choose m := by
  rw [← Nat.add_one_mul_choose_eq, mul_assoc, ← Nat.choose_mul_succ_eq]
  ring

lemma rel_step (h k : ℕ) : rel h k ≤ rel (h+1) k := by
  by_cases hk : k ≤ h
  case neg => rw [rel_zero (by omega : h < k)]; exact rel_nonneg _ _
  have e1 := grow (2*h) (h-k)
  have e2 := grow (2*h) h
  rw [show 2*h+1-(h-k) = h+1+k by omega] at e1
  rw [show 2*h+1-h = h+1 by omega] at e2
  rw [rel_eq hk,rel_eq (show k ≤ h+1 by omega),
    show 2*(h+1) = 2*h+2 by omega,show h+1-k=h-k+1 by omega]
  have a := Nat.choose_pos (show h ≤ 2*h by omega)
  have b := Nat.choose_pos (show h+1 ≤ 2*h+2 by omega)
  rw [div_le_div_iff₀ (by exact_mod_cast a) (by exact_mod_cast b)]
  norm_cast
  apply le_of_mul_le_mul_right _ (show 0 < (2*h+2)*(2*h+1) by positivity)
  have mono : (h-k+1)*(h+1+k) ≤ (h+1)*(h+1) := by
    have : h-k+1+k = h+1 := by omega
    nlinarith
  calc
    _ = ((2*h+2)*(2*h+1)*(2*h).choose (h-k)) * (2*h+2).choose (h+1) := by ring
    _ = (2*h+2).choose (h-k+1) * (2*h+2).choose (h+1) *
        ((h-k+1)*(h+1+k)) := by rw [←e1]; ring
    _ ≤ (2*h+2).choose (h-k+1) * (2*h+2).choose (h+1) *
        ((h+1)*(h+1)) := Nat.mul_le_mul_left _ mono
    _ = (2*h+2).choose (h-k+1) * ((2*h+2)*(2*h+1)*(2*h).choose h) := by
      rw [←e2]; ring
    _ = _ := by ring

lemma rel_mono {h j : ℕ} (hhj : h ≤ j) (k : ℕ) : rel h k ≤ rel j k := by
  induction hhj with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (rel_step _ k)


lemma supersets {n a b : ℕ} {B : Block} (hb : B ∈ layer n b) (hle : b ≤ a) :
    ((layer n a).filter (fun A => B ⊆ A)).card = (n-b).choose (a-b) := by
  obtain ⟨hs,hc⟩ := mem_layer.mp hb
  have r : (powersetCard (a-b) (range n \ B)).card = (n-b).choose (a-b) := by
    rw [card_powersetCard,card_sdiff_of_subset hs,card_range,hc]
  rw [←r]
  refine card_bij' (fun A _ => A \ B) (fun C _ => C ∪ B) ?_ ?_ ?_ ?_
  · intro A ha
    obtain ⟨hl,hi⟩ := mem_filter.mp ha
    obtain ⟨ht,hm⟩ := mem_layer.mp hl
    exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff ht (Subset.refl _),
      by rw [card_sdiff_of_subset hi,hc,hm]⟩
  · intro C hC
    obtain ⟨ht,hm⟩ := mem_powersetCard.mp hC
    have hd : Disjoint C B :=
      disjoint_left.mpr fun z h => (mem_sdiff.mp (ht h)).2
    refine mem_filter.mpr ⟨mem_layer.mpr ⟨union_subset (ht.trans sdiff_subset) hs,?_⟩,
      subset_union_right⟩
    rw [card_union_of_disjoint hd,hc,hm]
    omega
  · intro A ha
    exact sdiff_union_of_subset (mem_filter.mp ha).2
  · intro C hC
    ext x
    obtain ⟨ht,_⟩ := mem_powersetCard.mp hC
    simp only [mem_sdiff,mem_union]
    exact ⟨fun h => h.1.resolve_right h.2,
      fun h => ⟨.inl h,(mem_sdiff.mp (ht h)).2⟩⟩

lemma subsets {n a b : ℕ} {A : Block} (ha : A ∈ layer n a) :
    ((layer n b).filter (fun B => B ⊆ A)).card = a.choose b := by
  obtain ⟨hs,hc⟩ := mem_layer.mp ha
  have e : (layer n b).filter (fun B => B ⊆ A) = powersetCard b A := by
    ext B
    rw [mem_filter,mem_layer,mem_powersetCard]
    exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨h.1.trans hs,h.2⟩,h.1⟩⟩
  rw [e,card_powersetCard,hc]

lemma layer_monotone {n a b : ℕ} (hab : b ≤ a)
    (X Y : Block → ℝ)
    (hm : ∀ A ∈ layer n a, ∀ B ∈ layer n b, B ⊆ A → X A ≤ Y B) :
    (n.choose b : ℝ) * (∑ A ∈ layer n a, X A) ≤
      (n.choose a : ℝ) * ∑ B ∈ layer n b, Y B := by
  have comp :
      (a.choose b : ℝ) * (∑ A ∈ layer n a, X A) ≤
      ((n-b).choose (a-b) : ℝ) * (∑ B ∈ layer n b, Y B) := by
    calc
      _ = ∑ A ∈ layer n a, ∑ B ∈ layer n b, if B ⊆ A then X A else 0 := by
        rw [mul_sum]
        apply sum_congr rfl
        intro A hA
        rw [←sum_filter,sum_const,nsmul_eq_mul,subsets hA]
      _ ≤ ∑ A ∈ layer n a, ∑ B ∈ layer n b, if B ⊆ A then Y B else 0 := by
        apply sum_le_sum
        intro A hA
        apply sum_le_sum
        intro B hB
        split
        · exact hm A hA B hB ‹B ⊆ A›
        · exact le_rfl
      _ = _ := by
        rw [sum_comm,mul_sum]
        apply sum_congr rfl
        intro B hB
        rw [←sum_filter,sum_const,nsmul_eq_mul,supersets hB hab]
  have pos : (0:ℝ) < a.choose b := by exact_mod_cast Nat.choose_pos hab
  have eq : (n.choose a:ℝ) * a.choose b =
      n.choose b * ((n-b).choose (a-b) : ℝ) := by exact_mod_cast Nat.choose_mul hab
  apply le_of_mul_le_mul_left _ pos
  have step := mul_le_mul_of_nonneg_left comp (show (0:ℝ) ≤ n.choose b by positivity)
  rw [←mul_assoc,←mul_assoc,←eq] at step
  rw [←mul_assoc,←mul_assoc,mul_comm (a.choose b:ℝ),mul_comm (a.choose b:ℝ)]
  exact step

/-- The upper path is obtained by changing k of the up-steps to down-steps,
and starting at height 2k. Count compatible pairs in the two ways. -/
lemma prefix_order (h k : ℕ) (χ : Trace → Prop)
    (hc : ∀ P Q, P ≤ Q → χ P → χ Q) :
    rel h k * count (paths (2*h) 0 0) χ ≤ count (paths (2*h) (2*(k:ℤ)) 0) χ := by
  by_cases hk : k ≤ h
  case neg =>
    rw [rel_zero (by omega : h < k),zero_mul]
    unfold count
    positivity
  rw [rel_eq hk, count_paths _ h _ _ (by omega),count_paths _ (h-k) _ _ (by omega),
    div_mul_eq_mul_div,div_le_iff₀ (by exact_mod_cast Nat.choose_pos (by omega : h ≤ 2*h))]
  rw [mul_comm _ ((2*h).choose h : ℝ)]
  apply layer_monotone (by omega : h-k ≤ h)
  intro A ha B hb he
  have hle : path (2*h) 0 A ≤ path (2*h) (2*(k:ℤ)) B := by
    intro i
    have hcount := Maj.small_prefix i he
    have a := (mem_layer.mp ha).2
    have b := (mem_layer.mp hb).2
    simp only [path]
    split_ifs <;> omega
  split
  · rw [ite_eq_left (hc _ _ hle (by assumption))]
  · split <;> norm_num

lemma prefix_reverse (h k : ℕ) (χ : Trace → Prop)
    (hc : ∀ P Q, P ≤ Q → χ Q → χ P) :
    count (paths (2*h) (2*(k:ℤ)) 0) χ ≤ rel h k * count (paths (2*h) 0 0) χ := by
  have hp := prefix_order h k (fun P => ¬χ P)
    (fun P Q hle hP hQ => hP (hc P Q hle hQ))
  have comp (E : Finset Trace) :
      count E (fun P => ¬ χ P) = (E.card:ℝ) - count E χ := by
    have hh := congrArg (fun z : ℕ => (z:ℝ)) (card_filter_add_card_filter_not (s := E) χ)
    push_cast at hh
    rw [Bridge.count_eq E χ,Bridge.count_eq E (fun P => ¬χ P)]
    exact eq_sub_of_add_eq' hh
  rw [comp,comp,mul_sub,rel_mul] at hp
  exact (sub_le_sub_iff_left _).mp hp

end Deep.Free
end

/- ===== 23. Relative ===== -/

noncomputable section
open Finset
open scoped Classical
namespace Deep.Free

variable {n R j k q : ℕ}

/-- Compare ratios of consecutive entries of Pascal's triangle
in a fixed row. This form is valid even outside the row. -/
lemma bin_step (x : ℝ) (hx : 0 ≤ x) (h : k ≤ q)
    (ih : x * n.choose q ≤ (n.choose (q-k) : ℝ)) :
    x * n.choose (q+1) ≤ (n.choose (q+1-k) : ℝ) := by
  have eq (m : ℕ) : (n.choose (m+1) : ℝ) * (↑(m+1:ℕ) : ℝ) =
      (n.choose m : ℝ) * (↑(n-m : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq n m
  rw [show q+1-k=q-k+1 by omega]
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < ↑(q-k+1:ℕ) by positivity)
  rw [eq]
  calc
    _ ≤ x * n.choose (q+1) * (↑(q+1:ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast (show q-k+1 ≤ q+1 by omega))
            (by positivity)
    _ = x * n.choose q * (↑(n-q:ℕ) : ℝ) := by rw [mul_assoc,eq,←mul_assoc]
    _ ≤ _ := mul_le_mul ih (by exact_mod_cast (show n-q ≤ n-(q-k) by omega))
        (by positivity) (by positivity)

lemma bin_first (hk : 1 ≤ k) (hj : k ≤ j) :
    rel j k * (2*j+1).choose (j+1) < ((2*j+1).choose (j+1-k) : ℝ) := by
  rw [rel_eq hj, div_mul_eq_mul_div, div_lt_iff₀ (by
    exact_mod_cast Nat.choose_pos (by omega : j ≤ 2*j))]
  norm_cast
  have a := Nat.add_one_mul_choose_eq (2*j) (j-k)
  have b := Nat.add_one_mul_choose_eq (2*j) j
  have pa := Nat.choose_pos (by omega : j-k+1 ≤ 2*j+1)
  have pb := Nat.choose_pos (by omega : j ≤ 2*j)
  rw [show j+1-k=j-k+1 by omega]
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ j+1 by omega)
  calc
    _ = (2*j).choose (j-k) * ((2*j+1) * (2*j).choose j) := by rw [b]; ring
    _ = (2*j+1).choose (j-k+1) * (2*j).choose j * (j-k+1) := by
      rw [mul_right_comm _ _ (j-k+1),←a]
      ring
    _ < _ := Nat.mul_lt_mul_of_pos_left (by omega) (Nat.mul_pos pa pb)

lemma bin_dom (hk : 1 ≤ k) (hj : k ≤ j) (hq : j+1 ≤ q) :
    rel j k * (2*j+1).choose q ≤ ((2*j+1).choose (q-k) : ℝ) := by
  induction hq with
  | refl => exact (bin_first hk hj).le
  | step h ih => exact bin_step (k:=k) _ (rel_nonneg j k) (le_trans (by omega : k ≤ j+1) h) ih

lemma majority_nonempty (hn : 2*R ≤ n) (hj : j < R) :
    (majority n R j).Nonempty := by
  refine ⟨range R,mem_filter.mpr ⟨mem_layer.mpr ⟨range_mono (by omega),card_range R⟩,?_⟩⟩
  unfold pref
  rw [range_inter_range,card_range]
  omega

lemma shadow_nonempty {F : Fam} (hF : F ⊆ layer n R) (hne : F.Nonempty) (k : ℕ) :
    (shad n (R-k) F).Nonempty := by
  obtain ⟨A,hA⟩ := hne
  obtain ⟨hs,hc⟩ := mem_layer.mp (hF hA)
  obtain ⟨B,hb,he⟩ := exists_subset_card_eq (by omega : R-k ≤ A.card)
  exact ⟨B,mem_shad.mpr ⟨mem_layer.mpr ⟨hb.trans hs,he⟩,A,hA,hb⟩⟩

/-- The shadow to size ratio for the coordinate family is strictly
larger than that for any bridge ending strictly before the test. -/
theorem rel_strict (hn : 2*R ≤ n) (hj : j < R) (hk : 1 ≤ k) (hkr : k ≤ R) :
    rel j k * (majority n R j).card <
      ((shad n (R-k) (majority n R j)).card:ℝ) := by
  by_cases he : k ≤ j
  case neg =>
    rw [rel_zero (by omega : j < k),zero_mul]
    exact_mod_cast card_pos.mpr (shadow_nonempty (majority_good hn hj).1
      (majority_nonempty hn hj) k)
  have hh : (shad n (R-k) (majority n R j)).card =
       ∑ q ∈ Icc (j+1) R, (2*j+1).choose (q-k) * (n-(2*j+1)).choose (R-q) := by
    rw [majority_shadow_card hn hj hkr]
    symm
    refine sum_bij' (fun q _ => q-k) (fun q _ => q+k) ?_ ?_ ?_ ?_ ?_
    · intro q hq
      rw [mem_Icc] at hq ⊢
      omega
    · intro q hq
      rw [mem_Icc] at hq ⊢
      omega
    · intro q hq
      rw [mem_Icc] at hq
      omega
    · intro q _
      omega
    · intro q hq
      rw [mem_Icc] at hq
      rw [show R-k-(q-k)=R-q by omega]
  rw [hh,majority_card hn hj]
  push_cast
  rw [mul_sum]
  apply sum_lt_sum
  · intro q hq
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (bin_dom hk he (mem_Icc.mp hq).1) (by positivity)
  · refine ⟨j+1,mem_Icc.mpr ⟨le_rfl,hj⟩,?_⟩
    rw [←mul_assoc]
    exact mul_lt_mul_of_pos_right (bin_first hk he)
      (by exact_mod_cast Nat.choose_pos (show R-(j+1) ≤ n-(2*j+1) by omega))

end Deep.Free
end

/- ===== 24. Deficit ===== -/

/-
Relative losses for arbitrary nonnegative shadow prices.
A deviation from a chosen majority has a zero before the chosen odd time.
We group by the last such zero, then by the full suffix after that zero.
-/

noncomputable section
open Finset
open scoped Classical
namespace Deep
namespace Deficit
open Bridge

variable {n R j h k t : ℕ} {a b x : ℤ} {p q : Trace} {f : Block → Prop}

def cut (j : ℕ) (p : Trace) : ℕ := lastZero (2*j) p / 2

lemma cut_le (j : ℕ) (p : Trace) : cut j p ≤ j := by
  unfold cut lastZero
  omega

lemma cut_hit (hp : Walk n (2*(k:ℤ)) b p) (hj : 2*j+1 ≤ n)
    (he : ∃ u ≤ 2*j+1, p u = 0) : p (2*cut j p) = 0 := by
  obtain ⟨u,hu,e⟩ := he
  have hu' : u ≤ 2*j := by
    by_cases h : u ≤ 2*j
    · exact h
    have h1 : u = 2*j+1 := by omega
    have h2 : u ≤ n := by omega
    have hp' := hp.parity u h2
    omega
  obtain ⟨hl,_,hlt⟩ := hit_last e hu'
  have hp' := hp.parity _ (le_trans hlt (by omega))
  unfold cut
  rwa [show 2*(lastZero (2*j) p / 2) = lastZero (2*j) p by omega]

lemma cut_stable (hcut : cut j q = h) (hq : q (2*h) = 0)
    (htail : ∀ u, 2*h ≤ u → p u = q u) : cut j p = h := by
  have hle : h ≤ j := hcut ▸ cut_le j q
  obtain ⟨he,h1,h2⟩ := hit_last (show p (2*h) = 0 by rw [htail _ le_rfl,hq])
    (show 2*h ≤ 2*j by omega)
  rw [htail _ h1] at he
  have h3 := (hit_last he h2).2.1
  unfold cut at hcut ⊢
  omega

/-- At a deviation from the majority a prefix ending at zero can be
replaced by any bridge of the same length. -/
def paste (t : ℕ) (p q : Trace) : Trace := fun s => if s < t then p s else q s
def headSeg (t : ℕ) (p : Trace) : Trace := fun s => if s ≤ t then p s else 0
def tailSeg (t : ℕ) (p : Trace) : Trace := fun s => if s < t then 0 else p s

lemma paste_left (hp : p t = 0) (hq : q t = 0) {s : ℕ} (hs : s ≤ t) :
    paste t p q s = p s := by
  by_cases h : s = t
  · subst s
    simp [paste,hp,hq]
  simp [paste, show s < t by omega]

lemma paste_right (p q : Trace) {s : ℕ} (hs : t ≤ s) : paste t p q s = q s := by
  exact ite_eq_right (not_lt_of_ge hs)

lemma paste_walk (hp : Walk t a 0 p) (hq : Walk n x b q)
    (ht : t ≤ n) (he : q t = 0) : Walk n a b (paste t p q) := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [paste_left hp.2.1 he (Nat.zero_le t),hp.1]
  · rw [paste_right _ _ ht,hq.2.1]
  · intro s hs
    rw [paste_right _ _ (by omega : t ≤ s),hq.2.2.1 s hs]
  · intro s hs
    by_cases h : s < t
    · rw [paste_left hp.2.1 he (by omega : s+1 ≤ t),paste_left hp.2.1 he h.le]
      exact hp.2.2.2 s h
    rw [paste_right _ _ (by omega : t ≤ s+1),paste_right _ _ (by omega : t ≤ s)]
    exact hq.2.2.2 s hs

lemma head_walk (hp : Walk n a b p) (ht : t ≤ n) (he : p t = 0) :
    Walk t a 0 (headSeg t p) := by
  refine ⟨?_,?_,?_,?_⟩
  · simp [headSeg,hp.1]
  · simp [headSeg,he]
  · intro i hi
    simp [headSeg,not_le.mpr hi]
  · intro i hi
    simp only [headSeg,ite_eq_left hi.le,ite_eq_left (show i+1 ≤ t by omega)]
    exact hp.2.2.2 i (by omega)

lemma tail_same {p q : Trace} (he : tailSeg t p = tailSeg t q) {s : ℕ} (hs : t ≤ s) :
    p s = q s := by
  simpa only [tailSeg,ite_eq_right (not_lt_of_ge hs)] using congrFun he s

lemma tail_paste (t : ℕ) (p q : Trace) : tailSeg t (paste t p q) = tailSeg t q := by
  funext s
  simp only [tailSeg,paste]
  split <;> rfl

def packet (n j h : ℕ) (a b : ℤ) (E : Trace → Prop) : Finset Trace :=
  ((paths n a b).filter E).filter (fun p => cut j p = h)

lemma in_packet {E : Trace → Prop} :
    p ∈ packet n j h a b E ↔ Walk n a b p ∧ E p ∧ cut j p = h := by
  simp only [packet,mem_filter,mem_paths,and_assoc]

/-- Fibrewise equality by cutting off and reattaching the prefix. -/
lemma suffix_count (E : Trace → Prop) (a : ℤ)
    (ht : 2*h ≤ n) (hq : Walk n x b q)
    (hcut : cut j q = h) (hzero : q (2*h) = 0) :
    (((packet n j h a b E).filter
      (fun p => tailSeg (2*h) p = tailSeg (2*h) q)).card : ℝ) =
    count (paths (2*h) a 0) (fun p => E (paste (2*h) p q)) := by
  unfold count
  apply congrArg (fun z : ℕ => (z:ℝ))
  symm
  apply card_bij (fun p _ => paste (2*h) p q)
  · intro p hp
    obtain ⟨hw,he⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨in_packet.mpr ⟨paste_walk (mem_paths.mp hw) hq ht hzero,he,?_⟩,
      tail_paste _ _ _⟩
    exact cut_stable hcut hzero (fun _ h => paste_right p q h)
  · intro p hp p' hp' e
    have hw := mem_paths.mp (mem_filter.mp hp).1
    have hw' := mem_paths.mp (mem_filter.mp hp').1
    funext s
    by_cases hs : s ≤ 2*h
    · have ee := congrFun e s
      rwa [paste_left hw.2.1 hzero hs,paste_left hw'.2.1 hzero hs] at ee
    rw [hw.2.2.1 s (by omega),hw'.2.2.1 s (by omega)]
  · intro p hp
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    obtain ⟨hw,hE,_⟩ := in_packet.mp hp
    have hs : p (2*h) = 0 := (tail_same he le_rfl).trans hzero
    have hr : paste (2*h) (headSeg (2*h) p) q = p := by
      funext t
      by_cases hh : t < 2*h
      · simp only [paste,headSeg,ite_eq_left hh,ite_eq_left hh.le]
      rw [paste_right _ _ (by omega : 2*h ≤ t)]
      exact (tail_same he (by omega)).symm
    exact ⟨headSeg (2*h) p,mem_filter.mpr
      ⟨mem_paths.mpr (head_walk hw ht hs),hr.symm ▸ hE⟩,hr⟩

lemma sum_keys {α β : Type} (s : Finset α) (u : Finset β) (key : α → β)
    [DecidableEq β] (hm : ∀ p ∈ s, key p ∈ u) :
    (∑ z ∈ u, ((s.filter (fun p => key p = z)).card:ℝ)) = (s.card:ℝ) := by
  simpa only [sum_const,nsmul_eq_mul,mul_one] using
    (Finset.sum_fiberwise_of_maps_to hm (fun _ => (1:ℝ)))

lemma sum_packets (n j : ℕ) (a b : ℤ) (E : Trace → Prop) :
    (∑ h ∈ range (j+1), ((packet n j h a b E).card:ℝ)) =
     count (paths n a b) E := by
  exact sum_keys _ _ (cut j) (fun p _ => mem_range.mpr (Nat.lt_succ_of_le (cut_le j p)))

/-- The two kinds of deviation from a chosen coordinate. -/
def over (R j : ℕ) (f : Block → Prop) (p : Trace) :=
  0 < p (2*j+1) ∧ ¬ f (signs R p)
def under (R j : ℕ) (f : Block → Prop) (p : Trace) :=
  f (signs R p) ∧ ¬ 0 < p (2*j+1)

lemma has_cut (hn : 2*R ≤ n) (hf : MonInt R f) (hj : GoodIndex R f j)
    (hfull : f (range (j+1))) (hp : Walk n (2*(k:ℤ)) (2*(R:ℤ)-n) p)
    (hd : over R j f p ∨ under R j f p) : p (2*cut j p) = 0 := by
  have hjR := hj.1
  have hu : 2*j+1 ≤ n := by omega
  refine cut_hit hp hu ?_
  rcases hd with ⟨_,hna⟩|⟨_,hneg⟩
  · have h1 := early_zero hp (by omega) hn hf hj hfull hna
    have h2 := (zero_bounds hp (by omega) (by omega)).1
    exact ⟨_,h1,h2⟩
  · obtain ⟨s,_,hs,e⟩ := crossing hp.2.2.2 (Nat.zero_le (2*j+1)) hu
      (show 0 ≤ p 0 by rw [hp.1]; omega) (not_lt.mp hneg)
    exact ⟨s,hs,e⟩

lemma monotone_signs (R : ℕ) (hle : p ≤ q) : signs R p ⊆ signs R q := by
  intro i hi
  obtain ⟨h1,h2⟩ := mem_signs.mp hi
  exact mem_signs.mpr ⟨h1, lt_of_lt_of_le h2 (hle _)⟩

lemma paste_mono (t : ℕ) (z : Trace) (hle : p ≤ q) :
    paste t p z ≤ paste t q z := by
  intro i
  simp only [paste]
  split
  · exact hle i
  · exact le_rfl

lemma over_down (hf : MonInt R f) (hh : h ≤ j) (z : Trace) (p q : Trace)
    (hle : p ≤ q) (ha : over R j f (paste (2*h) q z)) :
    over R j f (paste (2*h) p z) := by
  obtain ⟨hpos,hno⟩ := ha
  refine ⟨?_,not_accepted hf (signs_sub _ _)
    (monotone_signs R (paste_mono (2*h) z hle)) hno⟩
  rw [paste_right _ _ (show 2*h ≤ 2*j+1 by omega)] at hpos ⊢
  exact hpos

lemma under_up (hf : MonInt R f) (hh : h ≤ j) (z : Trace) (p q : Trace)
    (hle : p ≤ q) (ha : under R j f (paste (2*h) p z)) :
    under R j f (paste (2*h) q z) := by
  obtain ⟨hyes,hneg⟩ := ha
  refine ⟨hf.1 _ _ (monotone_signs R (paste_mono (2*h) z hle))
    (signs_sub _ _) hyes,?_⟩
  rw [paste_right _ _ (show 2*h ≤ 2*j+1 by omega)] at hneg ⊢
  exact hneg

lemma packet_zero (hn : 2*R ≤ n) (hf : MonInt R f) (hj : GoodIndex R f j)
    (hfull : f (range (j+1))) {E : Trace → Prop}
    (hE : ∀ p, E p → over R j f p ∨ under R j f p)
    (hp : p ∈ packet n j h (2*(k:ℤ)) (2*(R:ℤ)-n) E) : p (2*h) = 0 := by
  obtain ⟨hw,he,hcut⟩ := in_packet.mp hp
  have hh := has_cut hn hf hj hfull hw (hE _ he)
  rwa [hcut] at hh

/-- Combine equal-suffix inequalities. The factor s reverses the
comparison when s = -1. No sign assumption on s is needed here. -/
lemma packet_compare (hn : 2*R ≤ n) (hf : MonInt R f) (hj : GoodIndex R f j)
    (hfull : f (range (j+1))) (hh : h ≤ j)
    (E : Trace → Prop) (hE : ∀ p, E p → over R j f p ∨ under R j f p)
    (s r : ℝ)
    (hprefix : ∀ z : Trace,
      s * count (paths (2*h) (2*(k:ℤ)) 0) (fun p => E (paste (2*h) p z)) ≤
      s * (r * count (paths (2*h) 0 0) (fun p => E (paste (2*h) p z)))) :
    s * (packet n j h (2*(k:ℤ)) (2*(R:ℤ)-n) E).card ≤
    s * (r * (packet n j h 0 (2*(R:ℤ)-n) E).card) := by
  let b := 2*(R:ℤ)-n
  let X := packet n j h 0 b E
  let Y := packet n j h (2*(k:ℤ)) b E
  let key := tailSeg (2*h)
  let Z := (X ∪ Y).image key
  have hX : ∀ p ∈ X, key p ∈ Z :=
    fun p hp => mem_image.mpr ⟨p,mem_union_left _ hp,rfl⟩
  have hY : ∀ p ∈ Y, key p ∈ Z :=
    fun p hp => mem_image.mpr ⟨p,mem_union_right _ hp,rfl⟩
  have hjR := hj.1
  have ht : 2*h ≤ n := by omega
  change s * (Y.card:ℝ) ≤ s * (r * (X.card:ℝ))
  rw [←sum_keys Y Z key hY,←sum_keys X Z key hX,mul_sum,mul_sum,mul_sum]
  apply sum_le_sum
  intro z hz
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hz
  have hrep : ∃ a, Walk n a b q ∧ cut j q = h ∧ q (2*h) = 0 := by
    rcases mem_union.mp hq with hx | hy
    · obtain ⟨hw,_,hcut⟩ := in_packet.mp hx
      refine ⟨0,hw,hcut,packet_zero (k := 0) hn hf hj hfull hE ?_⟩
      simpa only [Nat.cast_zero,mul_zero] using hx
    · obtain ⟨hw,_,hcut⟩ := in_packet.mp hy
      exact ⟨_,hw,hcut,packet_zero hn hf hj hfull hE hy⟩
  obtain ⟨a,hw,hcut,hzero⟩ := hrep
  have ex := suffix_count E 0 ht hw hcut hzero
  have ey := suffix_count E (2*(k:ℤ)) ht hw hcut hzero
  dsimp only [key,X,Y]
  rw [ex,ey]
  exact hprefix q

def loss (n R j h k : ℕ) (f : Block → Prop) : ℝ :=
  ((packet n j h (2*(k:ℤ)) (2*(R:ℤ)-n) (over R j f)).card : ℝ) -
    (packet n j h (2*(k:ℤ)) (2*(R:ℤ)-n) (under R j f)).card

lemma initial_loss_nonneg (hn : 2*R ≤ n) (hf : MonInt R f) (hj : GoodIndex R f j)
    (h : ℕ) : 0 ≤ loss n R j h 0 f := by
  unfold loss
  simp only [Nat.cast_zero,mul_zero]
  apply sub_nonneg.mpr
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (reverseHead n)
  · intro p hp
    obtain ⟨hw,hacc,hcut⟩ := in_packet.mp hp
    have hh : under R j f p := hacc
    obtain ⟨hw',hpos,hna,_⟩ := map_B hw (by omega) hn hf hj hh.1 hh.2
    refine in_packet.mpr ⟨hw',⟨hpos,hna⟩,?_⟩
    simpa only [cut,reverseHead,last_flip] using hcut
  · intro p _ q _ e
    simpa only [undo_head] using congrArg (reverseHead n) e

lemma loss_sum (n R j k : ℕ) (f : Block → Prop) :
    (∑ h ∈ range (j+1), loss n R j h k f) =
    count (paths n (2*(k:ℤ)) (2*(R:ℤ)-n)) (fun p => 0 < p (2*j+1)) -
    count (paths n (2*(k:ℤ)) (2*(R:ℤ)-n)) (fun p => f (signs R p)) := by
  rw [count_diff]
  unfold loss
  rw [sum_sub_distrib,sum_packets,sum_packets]
  unfold over under
  rw [count_eq,count_eq]

lemma loss_bound (hn : 2*R ≤ n) (hf : MonInt R f) (hj : GoodIndex R f j)
    (hfull : f (range (j+1))) (hh : h ≤ j) (k : ℕ) :
    loss n R j h k f ≤ Free.rel j k * loss n R j h 0 f := by
  have hD := packet_compare (k := k) hn hf hj hfull hh (over R j f)
    (fun _ h => Or.inl h) 1 (Free.rel h k) (fun z => by
      simp only [one_mul]
      exact Free.prefix_reverse h k _ (over_down hf hh z))
  have hB := packet_compare (k := k) hn hf hj hfull hh (under R j f)
    (fun _ h => Or.inr h) (-1) (Free.rel h k) (fun z => by
      simp only [neg_one_mul,neg_le_neg_iff]
      exact Free.prefix_order h k _ (under_up hf hh z))
  simp only [one_mul] at hD
  simp only [neg_one_mul,neg_le_neg_iff] at hB
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Free.rel_mono hh k)
    (initial_loss_nonneg hn hf hj h))
  simp only [loss,Nat.cast_zero,mul_zero,mul_sub]
  exact sub_le_sub hD hB

end Deficit

open Deficit in
/-- Unsigned size is at most the coordinate size. At any depth the
loss in shadow size is at most the unsigned loss times the prefix ratio. -/
theorem deficit_bound {n R k j : ℕ} {f : Block → Prop}
    (hn : 2*R ≤ n) (hf : MonInt R f) (hj : Bridge.GoodIndex R f j)
    (hfull : f (range (j+1))) :
    0 ≤ count (paths n 0 (2*(R:ℤ)-n)) (fun p => 0 < p (2*j+1)) -
      count (paths n 0 (2*(R:ℤ)-n)) (fun p => f (signs R p)) ∧
    count (paths n (2*(k:ℤ)) (2*(R:ℤ)-n)) (fun p => 0 < p (2*j+1)) -
      count (paths n (2*(k:ℤ)) (2*(R:ℤ)-n)) (fun p => f (signs R p)) ≤
    Free.rel j k * (count (paths n 0 (2*(R:ℤ)-n)) (fun p => 0 < p (2*j+1)) -
      count (paths n 0 (2*(R:ℤ)-n)) (fun p => f (signs R p))) := by
  have h0 := loss_sum n R j 0 f
  simp only [Nat.cast_zero,mul_zero] at h0
  rw [←h0,←loss_sum n R j k f,mul_sum]
  exact ⟨sum_nonneg (fun h _ => initial_loss_nonneg hn hf hj h),
    sum_le_sum (fun h hh => loss_bound hn hf hj hfull
      (Nat.le_of_lt_succ (mem_range.mp hh)) k)⟩

end Deep
end

/- ===== 25. SignPrice ===== -/

noncomputable section
open Finset
open scoped Classical
namespace Deep.Free
open Bridge ShiftedEquality
variable {n R j k : ℕ} {a : ℝ} {K : Finset ℕ} {w : ℕ → ℝ}
variable {f : Block → Prop} {χ : Trace → Prop}

def top (n R : ℕ) (f : Block → Prop) : ℝ :=
  count (paths n 0 (2*(R:ℤ)-n)) (fun p => f (signs R p))

def lower (n R k : ℕ) (f : Block → Prop) : ℝ :=
  count (paths n (2*(k:ℤ)) (2*(R:ℤ)-n)) (fun p => f (signs R p))

def value (n R : ℕ) (K : Finset ℕ) (w : ℕ → ℝ) (a : ℝ) (f : Block → Prop) : ℝ :=
  a * top n R f - ∑ k ∈ K, w k * lower n R k f

lemma deficits (hn : 2*R ≤ n) (hf : MonInt R f) (hj : GoodIndex R f j)
    (hfull : f (range (j+1))) (hk : k ≤ R) :
    0 ≤ (majority n R j).card - top n R f ∧
    ((shad n (R-k) (majority n R j)).card:ℝ) - lower n R k f ≤
      rel j k * ((majority n R j).card - top n R f) := by
  have h := deficit_bound (k:=k) hn hf hj hfull
  rw [(count_majority hn hj.1 hk).1,(count_majority hn hj.1 hk).2] at h
  exact h

lemma sign_positive (hn : 2*R ≤ n) (ha : 0 < a)
    (hk : ∀ k ∈ K, 1 ≤ k ∧ k ≤ R) (hw : ∀ k ∈ K, 0 ≤ w k)
    (hf : MonInt R f) (hj : GoodIndex R f j) (hfull : f (range (j+1)))
    (hpos : 0 ≤ value n R K w a f) :
    value n R K w a f ≤ price n R K w a (majority n R j) ∧
    (price n R K w a (majority n R j) ≤ value n R K w a f →
     top n R f = (majority n R j).card) := by
  let D := ∑ k ∈ K, w k * rel j k
  let N := ((majority n R j).card:ℝ)
  let L := ∑ k ∈ K, w k * ((shad n (R-k) (majority n R j)).card:ℝ)
  have htop : 0 ≤ N - top n R f := (deficits hn hf hj hfull (Nat.zero_le R)).1
  have hbound : L - (∑ k ∈ K, w k * lower n R k f) ≤ D * (N - top n R f) := by
    unfold L D
    rw [←sum_sub_distrib,sum_mul]
    apply sum_le_sum
    intro k hx
    rw [←mul_sub,mul_assoc]
    exact mul_le_mul_of_nonneg_left (deficits hn hf hj hfull (hk k hx).2).2 (hw k hx)
  have hslope : D < a := by
    by_contra! he
    have hh : ∃ k ∈ K, 0 < w k := by
      by_contra! h
      have heq : D = 0 := sum_eq_zero fun k hx => by
        rw [le_antisymm (h k hx) (hw k hx),zero_mul]
      exact ha.not_ge (he.trans_eq heq)
    have hlt : D * N < L := by
      unfold D L
      rw [sum_mul]
      have red : ∀ k ∈ K, rel j k * N < ((shad n (R-k) (majority n R j)).card:ℝ) :=
        fun k h => rel_strict hn hj.1 (hk k h).1 (hk k h).2
      apply sum_lt_sum
      · intro k hx
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (red k hx).le (hw k hx)
      · obtain ⟨k,hx,hp⟩ := hh
        refine ⟨k,hx,?_⟩
        rw [mul_assoc]
        exact mul_lt_mul_of_pos_left (red k hx) hp
    have hnon : 0 ≤ top n R f := by unfold top count; positivity
    have hmul := mul_le_mul_of_nonneg_right he hnon
    unfold value at hpos
    rw [mul_sub] at hbound
    linarith only [hbound,hmul,hlt,hpos]
  change a * top n R f - _ ≤ a*N - L ∧ (a*N - L ≤ a*top n R f - _ → top n R f = N)
  constructor
  · have hm := mul_le_mul_of_nonneg_right hslope.le htop
    rw [mul_sub,mul_sub] at hm
    rw [mul_sub] at hbound
    linarith only [hbound,hm]
  · intro h
    by_contra he
    have hp := lt_of_le_of_ne htop (fun e => he (sub_eq_zero.mp e.symm).symm)
    have hm := mul_lt_mul_of_pos_right hslope hp
    rw [mul_sub,mul_sub] at hm
    rw [mul_sub] at hbound
    linarith only [hbound,hm,h]

lemma balanced_count (hn : n = 2*R) (hj : j < R) :
    (majority n R j).card * 2 = (paths n 0 (2*(R:ℤ)-n)).card := by
  let X := paths n 0 (2*(R:ℤ)-n)
  let P := fun p : Trace => 0 < p (2*j+1)
  have hy : 2*(R:ℤ)-n=0 := by omega
  have flip (p : Trace) (hp : p ∈ X) : -p ∈ X ∧ p (2*j+1) ≠ 0 := by
    have h : Walk n 0 (2*(R:ℤ)-n) p := mem_paths.mp hp
    have ht := h.parity (2*j+1) (by omega)
    refine ⟨mem_paths.mpr ?_,by omega⟩
    simpa [hy] using Sync.neg_walk h
  have eq : (X.filter P).card = (X.filter (fun p => ¬ P p)).card := by
    refine card_bij' (fun p _ => -p) (fun p _ => -p) ?_ ?_
      (fun p _ => neg_neg p) (fun p _ => neg_neg p)
    · intro p hp
      obtain ⟨hx,hp⟩ := mem_filter.mp hp
      refine mem_filter.mpr ⟨(flip p hx).1,?_⟩
      change ¬ 0 < -p (2*j+1)
      change 0 < p (2*j+1) at hp
      omega
    · intro p hp
      obtain ⟨hx,hp⟩ := mem_filter.mp hp
      obtain ⟨hm,hne⟩ := flip p hx
      refine mem_filter.mpr ⟨hm,?_⟩
      change ¬ 0 < p (2*j+1) at hp
      change 0 < -p (2*j+1)
      omega
  have hv : count X P = ((majority n R j).card:ℝ) :=
    (count_majority hn.symm.le hj (Nat.zero_le R)).1
  rw [Bridge.count_eq X P] at hv
  have hc : (X.filter P).card = (majority n R j).card := by exact_mod_cast hv
  have ha := card_filter_add_card_filter_not (s:=X) P
  rw [←eq,hc,←Nat.mul_two] at ha
  exact ha

lemma price_gain (hk : ∀ k ∈ K, 1 ≤ k ∧ k ≤ R) (F : Fam) (n : ℕ) (a : ℝ)
    (w : ℕ → ℝ) :
    price n R K w a F = (a - ∑ k ∈ K, w k) * F.card + ∑ k ∈ K, w k * gain n R k F := by
  unfold price
  have h : (∑ k ∈ K, w k * gain n R k F) =
      (∑ k ∈ K, w k) * F.card - (∑ k ∈ K, w k * (shad n (R-k) F).card) := by
    rw [sum_mul,←sum_sub_distrib]
    exact sum_congr rfl fun k h => by rw [gain,ite_eq_left (hk k h).2,mul_sub]
  rw [h]
  ring

lemma balanced_price (hn : n = 2*R) (hj : j < R-1)
    (hk : ∀ k ∈ K, 1 ≤ k ∧ k ≤ R) (hw : ∀ k ∈ K, 0 ≤ w k)
    (hpos : ∃ k ∈ K, k < R ∧ 0 < w k) (a : ℝ) :
    price n R K w a (majority n R j) < price n R K w a (majority n R (R-1)) := by
  have h := weighted_balanced_strict hn hj K w (fun k hx => (hk k hx).1) hw hpos
  have hc : (majority n R j).card = (majority n R (R-1)).card := by
    have he := (balanced_count hn (by omega : j < R)).trans
      (balanced_count hn (by omega : R-1 < R)).symm
    omega
  rw [price_gain hk,price_gain hk,hc]
  exact add_lt_add_right h _

lemma size_strict (hn : 2*R ≤ n) (hf : MonInt R f) (hj : GoodIndex R f j)
    (hs : 2*R < n ∨ j+1 = R) (hsing : ¬f {j}) :
    top n R f < (majority n R j).card := by
  have h := StrictBridge.strict_at hn (k:=R+2) (by omega) hf hj hs (.inl (by omega)) hsing
  rw [Score.vanished (by omega : R < R+2),(count_majority hn hj.1 (Nat.zero_le R)).1] at h
  simpa [top,count] using h

end Deep.Free
end

/- ===== 26. FixedSupport ===== -/

/-
Rigidity for weighted sign objectives, including a tie with the empty family.

At equality in the finite averaging lemma, a maximizing configuration
of Poisson potentials remains maximizing under every synchronous step.
Connectivity exposes each path in its own fibre. A path with one positive
sign lies below every path with the full sign set. Thus one coordinate
sample rules out all zero samples for an increasing predicate.
-/

noncomputable section
open Finset
open scoped Classical
namespace Deep
open ShiftedEquality

namespace FixedSupport
open Sync
variable {n R j : ℕ} {P Q : Trace}

/-- A singleton sign and the full sign set force pointwise order.
No synchronized choice is needed for this comparison. -/
lemma one_le_full (hn : 2*R ≤ n) (hp : Walk n 0 (2*(R:ℤ)-n) P)
    (hq : Walk n 0 (2*(R:ℤ)-n) Q)
    (hs : signs R P = {j}) (ht : signs R Q = range R) :
    P ≤ Q := by
  have hj : j < R := mem_range.mp (signs_sub R P (show j ∈ signs R P by simp [hs]))
  have hpos : ∀ i < R, 0 < Q (2*i+1) := by
    intro i hi
    exact (mem_signs.mp (show i ∈ signs R Q by simp [ht,hi])).2
  intro t
  change P t ≤ Q t
  by_cases htn : t ≤ n
  · by_cases htr : t < 2*R
    · obtain ⟨u,h|h⟩ : ∃ u : ℕ, t = 2*u ∨ t = 2*u+1 := ⟨t/2,by omega⟩
      · subst t
        have h₁ := one_even hn hp hs u
        have h₂ := hpos u (by omega)
        have h₃ := hq.2.2.2 (2*u) (by omega)
        omega
      · subst t
        have h₁ := one_even hn hp hs u
        have h₂ := hpos u (by omega)
        have h₃ := hp.2.2.2 (2*u) (by omega)
        omega
    · let v := 2*(R-1)+1
      have hv : v = 2*R-1 := by dsimp [v]; omega
      have hlast : 0 < Q v := hpos (R-1) (by omega)
      have hbound : ∀ s : ℕ, v ≤ s → s ≤ n → 2*(R:ℤ) - s ≤ Q s := by
        intro s hs hn'
        induction s, hs using Nat.le_induction with
        | base => omega
        | succ i hi ih =>
          have h₁ := hq.2.2.2 i hn'
          have h₂ := ih (by omega)
          omega
      have h₁ := hp.finish _ htn
      have h₂ := hbound _ (by omega : v ≤ t) htn
      omega
  simp [hp.2.2.1 _ (by omega : n < t), hq.2.2.1 _ (by omega : n < t)]

def total (n R : ℕ) (χ : Trace → Prop) (W : Block → ℝ) (x : Block → Trace) : ℝ :=
  ∑ S ∈ (range R).powerset, W S *
    ((fibre n R 0 S).card * (if χ (x S) then (1:ℝ) else 0))

/-- At equality every individual path belongs to a maximizing good sample. -/
lemma expose (hn : 2*R ≤ n) (χ : Trace → Prop) (W : Block → ℝ) (M : ℝ)
    (hmean : M ≤ ∑ S ∈ (range R).powerset, W S * count (fibre n R 0 S) χ)
    (hbest : ∀ x, Good n R x → total n R χ W x ≤ M)
    (hq : Walk n 0 (2*(R:ℤ)-n) Q) :
    ∃ x, Good n R x ∧ M ≤ total n R χ W x ∧ x (signs R Q) = Q := by
  let I := (range R).powerset
  let F (P : Trace) : ℝ := if χ P then 1 else 0
  have po : ∀ S : Block, ∃ g : Trace → ℝ, ∀ P ∈ fibre n R 0 S,
      lap (moves n) (step n) g P =
        (fibre n R 0 S).card * F P - count (fibre n R 0 S) χ := by
    intro S
    have h := poisson (fibre_kernel (n := n) (R := R) (a := 0) (by norm_num) S) F
    simpa only [F,count,sum_boole] using h
  choose g hg using po
  let Λ (x : Block → Trace) := ∑ S ∈ I, W S * g S (x S)
  let next (x : Block → Trace) (i : ℕ × Bool) := fun S => step n i (x S)
  obtain ⟨x,hx,hmax⟩ := best_sample hn (fun S P => W S * g S P)
  have htop : ∀ y, Good n R y → Λ y ≤ Λ x := hmax
  have closed : ∀ y, Good n R y → Λ y = Λ x →
      M ≤ total n R χ W y ∧ ∀ i ∈ moves n, Λ (next y i) = Λ x := by
    intro y hy he
    have hnn : ∀ i ∈ moves n, 0 ≤ Λ y - Λ (next y i) :=
      fun i _ => sub_nonneg.mpr ((htop _ (update hy i)).trans he.ge)
    have idlap : (∑ i ∈ moves n, (Λ y - Λ (next y i))) =
        total n R χ W y - ∑ S ∈ I, W S * count (fibre n R 0 S) χ := by
      dsimp only [Λ,next,total,I]
      simp_rw [← sum_sub_distrib]
      rw [sum_comm]
      refine sum_congr rfl fun S hs => ?_
      simp_rw [← mul_sub, ← mul_sum]
      exact congrArg (fun z => W S * z) (hg S (y S) (hy.1 S (mem_powerset.mp hs)))
    have hnonneg := sum_nonneg hnn
    have hle := sub_nonneg.mp (idlap ▸ hnonneg :
      0 ≤ total n R χ W y - ∑ S ∈ I, W S * count (fibre n R 0 S) χ)
    refine ⟨le_trans hmean hle,?_⟩
    have hz := idlap.trans (sub_eq_zero.mpr (le_antisymm ((hbest y hy).trans hmean) hle))
    intro i hi
    exact (sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg hnn).mp hz i hi)).symm.trans he
  let S := signs R Q
  have hs := signs_sub R Q
  have hy : ∃ y, Good n R y ∧ Λ y = Λ x ∧ y S = Q := by
    apply (fibre_kernel (a := 0) (n := n) (R := R) (by norm_num) S).connected
      (x S) (hx.1 S hs) Q (mem_fibre.mpr ⟨hq,rfl⟩)
      (fun P => ∃ y, Good n R y ∧ Λ y = Λ x ∧ y S = P) ⟨x,hx,rfl,rfl⟩
    intro P _ h i hi
    obtain ⟨y,hy,he,rfl⟩ := h
    exact ⟨next y i,update hy i,(closed y hy he).2 i hi,rfl⟩
  obtain ⟨y,hy,he,hq'⟩ := hy
  exact ⟨y,hy,(closed y hy he).1,hq'⟩

end FixedSupport

/-- If the optimal coherent samples are coordinates or identically zero
and the uniform bound is tight, a nonempty increasing predicate satisfying
opposition is a single coordinate throughout the zero-start path space. -/
theorem fixed_support {n R : ℕ} (hn : 2*R ≤ n) (χ : Trace → Prop)
    (W : Block → ℝ) (M : ℝ) (C : ℕ → Prop)
    (hc : ∀ P Q, P ≤ Q → χ P → χ Q) (ho : Opposite n R χ)
    (hne : ∃ P, Walk n 0 (2*(R:ℤ)-n) P ∧ χ P)
    (hmean : M ≤ ∑ S ∈ (range R).powerset, W S * count (fibre n R 0 S) χ)
    (hbest : ∀ x, Sync.Good n R x →
      (∑ S ∈ (range R).powerset, W S *
        ((fibre n R 0 S).card * (if χ (x S) then (1:ℝ) else 0))) ≤ M)
    (hclass : ∀ x, Sync.Good n R x →
      M ≤ (∑ S ∈ (range R).powerset, W S *
        ((fibre n R 0 S).card * (if χ (x S) then (1:ℝ) else 0))) →
      (∀ S ⊆ range R, ¬ χ (x S)) ∨ ∃ j < R, C j ∧ Coordinate R χ x j) :
    ∃ j < R, C j ∧ ∀ P, Walk n 0 (2*(R:ℤ)-n) P → (χ P ↔ 0 < P (2*j+1)) := by
  obtain ⟨P,hp,hχ⟩ := hne
  obtain ⟨x,hx,hopt,he⟩ := FixedSupport.expose hn χ W M hmean hbest hp
  obtain ⟨j,hj,hC,hcoord⟩ := (hclass x hx hopt).resolve_left (fun h =>
    h (signs R P) (signs_sub R P) (he.symm ▸ hχ))
  refine ⟨j,hj,hC,?_⟩
  have hs : ({j} : Block) ⊆ range R := by simpa using hj
  have hsχ : χ (x {j}) := (hcoord _ hs).mpr (by simp)
  obtain ⟨hwalk,hsign⟩ := mem_fibre.mp (hx.1 _ hs)
  intro Q hq
  obtain ⟨y,hy,hopt',he'⟩ := FixedSupport.expose hn χ W M hmean hbest hq
  obtain ⟨hwalk',hsign'⟩ := mem_fibre.mp (hy.1 (range R) (Subset.refl _))
  have hall : χ (y (range R)) :=
    hc _ _ (FixedSupport.one_le_full hn hwalk hwalk' hsign hsign') hsχ
  obtain ⟨i,hi,_,hcoord'⟩ := (hclass y hy hopt').resolve_left
    (fun h => h _ (Subset.refl _) hall)
  have heq := unique_coord hn ho hx hy hj hi hcoord hcoord'
  subst i
  simpa only [he',mem_signs,hj,true_and] using hcoord' (signs R Q) (signs_sub R Q)

end Deep
end

/- ===== 27. UnshiftPrice ===== -/

/-
Undoing all left shifts for arbitrary nonnegative shadow prices.
Only the shifted equality statement is required. At a last step of a
minimal counterexample the candidate value forces equality of all
positively priced shadow sizes.
-/

noncomputable section
open Finset
open scoped Classical
namespace Deep
namespace PriceUndo

variable {n R j : ℕ} {K : Finset ℕ} {w : ℕ → ℝ} {a : ℝ} {G H : Fam}

lemma zero_layer (n : ℕ) (hG : G.Nonempty) : shad n 0 G = {∅} := by
  obtain ⟨A,hA⟩ := hG
  ext X
  rw [mem_shad,mem_layer,mem_singleton]
  constructor
  · exact fun h => card_eq_zero.mp h.1.2
  · rintro rfl
    exact ⟨⟨empty_subset _,card_empty⟩,A,hA,empty_subset _⟩

lemma shift_mono (hc : H.card = G.card)
    (hsh : ∀ k ∈ K, (shad n (R-k) H).card ≤ (shad n (R-k) G).card)
    (hw : ∀ k ∈ K, 0 ≤ w k) :
    price n R K w a G ≤ price n R K w a H := by
  unfold price
  rw [hc]
  exact sub_le_sub_left (sum_le_sum (fun k h =>
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hsh k h)) (hw k h))) _

lemma active_equal (hc : H.card = G.card)
    (hsh : ∀ k ∈ K, (shad n (R-k) H).card ≤ (shad n (R-k) G).card)
    (hw : ∀ k ∈ K, 0 ≤ w k)
    (he : price n R K w a H = price n R K w a G)
    {k : ℕ} (hk : k ∈ K) (hp : 0 < w k) :
    (shad n (R-k) H).card = (shad n (R-k) G).card := by
  by_contra hne
  have hlt : (shad n (R-k) H).card < (shad n (R-k) G).card :=
    lt_of_le_of_ne (hsh k hk) hne
  have hh : (∑ i ∈ K, w i * (shad n (R-i) H).card) <
      ∑ i ∈ K, w i * (shad n (R-i) G).card := by
    refine sum_lt_sum (fun i hi =>
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hsh i hi)) (hw i hi)) ?_
    exact ⟨k,hk,mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hlt) hp⟩
  unfold price at he
  rw [hc] at he
  linarith only [he,hh]

lemma full_shadow {u k : ℕ} (hn : 2*R ≤ n) (hu : u < R) (hkr : k ≤ R)
    (huk : u < k) : shad n (R-k) (majority n R u) = layer n (R-k) := by
  rw [Maj.shadow_level hn hu hkr]
  ext A
  rw [Maj.level,mem_filter]
  exact ⟨And.left,fun q => ⟨q,by omega⟩⟩

lemma useful_weight (hn : 2*R ≤ n) (hfree : 2*R < n ∨ j+1 = R)
    (hj : j < R) (hj' : j ≠ 0) (ha : 0 < a)
    (hk : ∀ k ∈ K, 1 ≤ k ∧ k ≤ R) (hw : ∀ k ∈ K, 0 ≤ w k)
    (hcase : 2*R < n ∨ ∃ k ∈ K, k < R ∧ 0 < w k)
    (hbest : price n R K w a (majority n R 0) ≤ price n R K w a (majority n R j)) :
    ∃ k ∈ K, k ≤ j ∧ 0 < w k := by
  by_cases hn' : 2*R < n
  · by_contra he
    have hsum : (∑ k ∈ K, w k * (shad n (R-k) (majority n R 0)).card) =
        ∑ k ∈ K, w k * (shad n (R-k) (majority n R j)).card := by
      apply sum_congr rfl
      intro k h
      by_cases hp : 0 < w k
      · have hlt : j < k := by
          by_contra! he'
          exact he ⟨k,h,he',hp⟩
        rw [full_shadow hn (by omega : 0 < R) (hk k h).2 (hk k h).1,
            full_shadow hn hj (hk k h).2 hlt]
      have hw0 := le_antisymm (not_lt.mp hp) (hw k h)
      rw [hw0,zero_mul,zero_mul]
    have hsize : ((majority n R j).card:ℝ) < (majority n R 0).card :=
      Nat.cast_lt.mpr (majority_decreasing hn' (Nat.pos_of_ne_zero hj') hj)
    unfold price at hbest
    rw [hsum] at hbest
    exact not_lt_of_ge hbest (sub_lt_sub_right (mul_lt_mul_of_pos_left hsize ha) _)
  obtain ⟨k,hk,hkr,hpos⟩ := hcase.resolve_left hn'
  have hlast := hfree.resolve_left hn'
  exact ⟨k,hk,by omega,hpos⟩

lemma restore {x y : ℕ} (hn : 2*R ≤ n) (hfree : 2*R < n ∨ j+1 = R)
    (hj : j < R) (ha : 0 < a)
    (hk : ∀ k ∈ K, 1 ≤ k ∧ k ≤ R) (hw : ∀ k ∈ K, 0 ≤ w k)
    (hcase : 2*R < n ∨ ∃ k ∈ K, k < R ∧ 0 < w k)
    (hbest : price n R K w a (majority n R 0) ≤ price n R K w a (majority n R j))
    (hxy : x < y) (hyn : y < n) (hG : G ⊆ layer n R) (hi : Inter G)
    (hne : G.Nonempty)
    (he : price n R K w a (Shift.shift x y G) = price n R K w a G)
    (hout : IsBlockMaj n R j (Shift.shift x y G)) : IsBlockMaj n R j G := by
  have hc := Shift.size_shift x y G
  by_cases hj0 : j = 0
  · have hne' : (Shift.shift x y G).Nonempty := by
      rw [←card_pos,hc]
      exact card_pos.mpr hne
    refine undo_majority hn hfree hj (show 1 ≤ R by omega) le_rfl
      (Or.inl hj0) hxy hyn hG hi ?_ hout
    rw [Nat.sub_self,zero_layer n hne',zero_layer n hne]
  obtain ⟨k,h,hkj,hpos⟩ := useful_weight hn hfree hj hj0 ha hk hw hcase hbest
  have hs : ∀ i ∈ K, (shad n (R-i) (Shift.shift x y G)).card ≤
      (shad n (R-i) G).card := fun _ _ => Shift.shadow_card x y hxy hyn
  exact undo_majority hn hfree hj (hk k h).1 (hk k h).2 (Or.inr hkj)
    hxy hyn hG hi (active_equal hc hs hw he h hpos) hout

end PriceUndo

/-- Recover every nonempty extremizer from the shifted equality statement.
When the chosen block is a singleton, the shadow at the last depth is
preserved even if all weights are zero. At larger blocks a positive
shallow weight is guaranteed by comparison with the full star. -/
theorem unshift_price {n R : ℕ} (hn : 2*R ≤ n) (hR : 0 < R)
    (K : Finset ℕ) (w : ℕ → ℝ) (a : ℝ) (ha : 0 < a)
    (hk : ∀ k ∈ K, 1 ≤ k ∧ k ≤ R) (hw : ∀ k ∈ K, 0 ≤ w k)
    (hcase : 2*R < n ∨ ∃ k ∈ K, k < R ∧ 0 < w k)
    (hshift : ∀ G : Fam, G ⊆ layer n R → Inter G → Shifted n R G → G.Nonempty →
      0 ≤ price n R K w a G →
      (∀ j < R, price n R K w a (majority n R j) ≤ price n R K w a G) →
      ∃ j < R, (2*R < n ∨ j+1 = R) ∧ G = majority n R j)
    {F : Fam} (hF : F ⊆ layer n R) (hi : Inter F) (hne : F.Nonempty)
    (hzero : 0 ≤ price n R K w a F)
    (hopt : ∀ j < R, price n R K w a (majority n R j) ≤ price n R K w a F) :
    ∃ j < R, (2*R < n ∨ j+1 = R) ∧ IsBlockMaj n R j F ∧
      price n R K w a F = price n R K w a (majority n R j) := by
  let P := fun G : Fam =>
    G ⊆ layer n R ∧ Inter G ∧ G.Nonempty ∧ 0 ≤ price n R K w a G ∧
    (∀ j < R, price n R K w a (majority n R j) ≤ price n R K w a G) ∧
    ¬(∃ j < R, (2*R < n ∨ j+1 = R) ∧ IsBlockMaj n R j G ∧
      price n R K w a G = price n R K w a (majority n R j))
  by_contra hex
  let T := (layer n R).powerset.filter P
  have ht : T.Nonempty :=
    ⟨F,mem_filter.mpr ⟨mem_powerset.mpr hF,hF,hi,hne,hzero,hopt,hex⟩⟩
  obtain ⟨G,hG,hm⟩ := exists_min_image T Shift.totalWeight ht
  obtain ⟨hsub,hint,hneG,hz,hbest,hbad⟩ := (mem_filter.mp hG).2
  have hs : Shifted n R G := by
    apply Shift.prefix_closed hsub
    intro X hX x y hxy hy hx
    by_contra hno
    have hyn : y < n := mem_range.mp ((mem_layer.mp (hsub hX)).1 hy)
    let H := Shift.shift x y G
    have hHL : H ⊆ layer n R := Shift.layer_shift hsub hxy
    have hHI : Inter H := Shift.inter_shift x y hint
    have hc : H.card = G.card := Shift.size_shift x y G
    have hneH : H.Nonempty := by
      rw [←card_pos,hc]
      exact card_pos.mpr hneG
    have hsh : ∀ i ∈ K, (shad n (R-i) H).card ≤ (shad n (R-i) G).card :=
      fun _ _ => Shift.shadow_card x y hxy hyn
    have hle : price n R K w a G ≤ price n R K w a H :=
      PriceUndo.shift_mono hc hsh hw
    have hnew : H ∈ T := by
      refine mem_filter.mpr ⟨mem_powerset.mpr hHL,hHL,hHI,hneH,
        le_trans hz hle,fun i h => le_trans (hbest i h) hle,?_⟩
      rintro ⟨j,hj,hfree,hout,he⟩
      have hsame : price n R K w a H = price n R K w a G :=
        le_antisymm (he.trans_le (hbest j hj)) hle
      have hstar := le_trans (hbest 0 hR) (hle.trans_eq he)
      have hmaj := PriceUndo.restore hn hfree hj ha hk hw hcase hstar
        hxy hyn hsub hint hneG hsame hout
      exact hbad ⟨j,hj,hfree,hmaj,hsame.symm.trans he⟩
    exact (Shift.less_weight hxy hX ⟨hy,hx,hno⟩).not_ge (hm H hnew)
  obtain ⟨j,hj,hfree,he⟩ := hshift G hsub hint hs hneG hz hbest
  exact hbad ⟨j,hj,hfree,he.symm ▸ majority_isBlockMaj hn hj,
    congrArg (price n R K w a) he⟩

end Deep
end

/- ===== 28. PriceMax ===== -/

noncomputable section
open Finset
open scoped Classical
namespace Deep.Free
open Bridge ShiftedEquality Weighted
variable {n R j k : ℕ} {a M : ℝ} {K : Finset ℕ} {w : ℕ → ℝ}
variable {f : Block → Prop} {χ : Trace → Prop} {F : Fam}

def coeff (n R : ℕ) (K : Finset ℕ) (w : ℕ → ℝ) (a : ℝ) (S : Block) : ℝ :=
  (a - ∑ k ∈ K, w k) + combined n R K w S

lemma value_zero (hf : ∀ S ⊆ range R, ¬ f S) (n : ℕ)
    (K : Finset ℕ) (w : ℕ → ℝ) (a : ℝ) :
    value n R K w a f = 0 := by
  have h : ∀ P, ¬ f (signs R P) := fun P => hf _ (signs_sub _ _)
  simp [value,top,lower,count,h]

lemma candidate_of_sign (hn : 2*R ≤ n) (ha : 0 < a)
    (hk : ∀ k ∈ K, 1 ≤ k ∧ k ≤ R) (hw : ∀ k ∈ K, 0 ≤ w k)
    (hf : MonInt R f) (hne : ¬ ∀ S ⊆ range R, ¬ f S)
    (hpos : 0 ≤ value n R K w a f) :
    ∃ j, GoodIndex R f j ∧ value n R K w a f ≤ price n R K w a (majority n R j) ∧
      (price n R K w a (majority n R j) ≤ value n R K w a f →
        top n R f = (majority n R j).card) := by
  push Not at hne
  obtain ⟨S,hs,hacc⟩ := hne
  have hR : 0 < R := by
    by_contra! h
    have hh : S = ∅ := subset_empty.mp (by simpa [show R = 0 by omega] using hs)
    subst S
    exact hf.2 _ _ hs hs (by simp) hacc hacc
  obtain ⟨i,hi⟩ := choose_index hR hf
  have hfull : f (range (i+1)) := hi.2.2.elim id (fun e => e.symm ▸ hf.1 _ _ hs (by simp) hacc)
  exact ⟨i,hi,sign_positive hn ha hk hw hf hi hfull hpos⟩

lemma sign_bound_free (hn : 2*R ≤ n) (ha : 0 < a)
    (hk : ∀ k ∈ K, 1 ≤ k ∧ k ≤ R) (hw : ∀ k ∈ K, 0 ≤ w k)
    (hf : MonInt R f) (hM : 0 ≤ M)
    (hMaj : ∀ j < R, price n R K w a (majority n R j) ≤ M) :
    value n R K w a f ≤ M := by
  by_cases he : ∀ S ⊆ range R, ¬ f S
  · rwa [value_zero he]
  by_cases hp : 0 ≤ value n R K w a f
  · obtain ⟨j,hj,hbound,_⟩ := candidate_of_sign hn ha hk hw hf he hp
    exact hbound.trans (hMaj j hj.1)
  exact (le_of_not_ge hp).trans hM

lemma sign_equal_free (hn : 2*R ≤ n) (ha : 0 < a)
    (hk : ∀ k ∈ K, 1 ≤ k ∧ k ≤ R) (hw : ∀ k ∈ K, 0 ≤ w k)
    (hcase : 2*R < n ∨ ∃ k ∈ K, k < R ∧ 0 < w k)
    (hf : MonInt R f) (hM : 0 ≤ M)
    (hMaj : ∀ j < R, price n R K w a (majority n R j) ≤ M)
    (hp : M ≤ value n R K w a f) :
    (∀ S ⊆ range R, ¬ f S) ∨
      ∃ j < R, (2*R < n ∨ j+1=R) ∧ ∀ S ⊆ range R, f S ↔ j ∈ S := by
  by_cases he : ∀ S ⊆ range R, ¬ f S
  · exact .inl he
  obtain ⟨j,hj,hbound,heq⟩ := candidate_of_sign hn ha hk hw hf he (hM.trans hp)
  have hfree : 2*R < n ∨ j+1 = R := by
    by_contra! h
    have hlt := hj.1
    have hpos := hcase.resolve_left (by omega)
    have hstrict := balanced_price (show n=2*R by omega) (by omega : j<R-1) hk hw hpos a
    exact hstrict.not_ge (((hMaj (R-1) (by omega)).trans hp).trans hbound)
  refine .inr ⟨j,hj.1,hfree,StrictBridge.singleton_coordinate hf hj.1 ?_⟩
  by_contra hsing
  exact (size_strict hn hf hj hfree hsing).ne (heq ((hMaj j hj.1).trans hp))

lemma value_eq (hn : 2*R ≤ n) (K : Finset ℕ) (w : ℕ → ℝ) (a : ℝ)
    (f : Block → Prop) :
    value n R K w a f =
      ∑ S ∈ (range R).powerset, coeff n R K w a S *
        ((fibre n R 0 S).card * (if f S then (1:ℝ) else 0)) := by
  have ht : top n R f = ∑ S ∈ (range R).powerset,
        (fibre n R 0 S).card * (if f S then (1:ℝ) else 0) := by
    rw [top, Score.decompose]
    exact sum_congr rfl fun S _ => Score.signs_count _ _ _
  have ho : objective n R K w (fun P => f (signs R P)) =
      (∑ k ∈ K, w k) * top n R f - ∑ k ∈ K, w k * lower n R k f := by
    rw [sum_mul,←sum_sub_distrib,objective]
    exact sum_congr rfl fun k _ => by rw [←mul_sub]; rfl
  simp only [coeff,add_mul,sum_add_distrib]
  rw [←mul_sum,← ht,← repr_signs hn,ho,value]
  ring

lemma shifted_price (hn : 2*R ≤ n) (hF : F ⊆ layer n R) (hs : Shifted n R F)
    (a : ℝ) (hk : ∀ k ∈ K, 1 ≤ k ∧ k ≤ R) (hw : ∀ k ∈ K, 0 ≤ w k) :
    price n R K w a F ≤ ∑ S ∈ (range R).powerset,
      coeff n R K w a S * count (fibre n R 0 S) (accepts n F) := by
  have h := combined_majorize hn (χ:=accepts n F) (fun _ _ h => accepts_mono h) hw
  rw [objective] at h
  simp_rw [← Score.shifted_gain hn hF hs] at h
  simp only [coeff,add_mul,sum_add_distrib]
  rw [←mul_sum,← Score.decompose,(count_accepts hn (Nat.zero_le R) hF hs).1,price_gain hk]
  exact add_le_add le_rfl h

lemma shifted_rigid (hn : 2*R ≤ n) (ha : 0 < a)
    (hk : ∀ k ∈ K, 1 ≤ k ∧ k ≤ R) (hw : ∀ k ∈ K, 0 ≤ w k)
    (hcase : 2*R < n ∨ ∃ k ∈ K, k < R ∧ 0 < w k)
    (G : Fam) (hG : G ⊆ layer n R) (hi : Inter G) (hs : Shifted n R G) (hne : G.Nonempty)
    (hzero : 0 ≤ price n R K w a G)
    (hopt : ∀ j < R, price n R K w a (majority n R j) ≤ price n R K w a G) :
    ∃ j < R, (2*R < n ∨ j+1=R) ∧ G = majority n R j := by
  let χ := accepts n G
  have hc : ∀ P Q, P ≤ Q → χ P → χ Q := fun _ _ h => accepts_mono h
  have ho : Opposite n R χ := fun _ _ p q h => accepts_opp hG hi hs p q h
  have hp : ∃ P, Walk n 0 (2*(R:ℤ)-n) P ∧ χ P := by
    have h : 0 < count (paths n 0 (2*(R:ℤ)-n)) χ := by
      rw [show χ = accepts n G by rfl, (count_accepts hn (Nat.zero_le R) hG hs).1]
      exact_mod_cast card_pos.mpr hne
    unfold count at h
    obtain ⟨P,hP⟩ := card_pos.mp (Nat.cast_pos.mp h)
    exact ⟨P,mem_paths.mp (mem_filter.mp hP).1,(mem_filter.mp hP).2⟩
  let C := fun j : ℕ => 2*R < n ∨ j+1=R
  have hfix : ∃ j < R, C j ∧ ∀ P, Walk n 0 (2*(R:ℤ)-n) P → (χ P ↔ 0 < P (2*j+1)) := by
    refine fixed_support hn χ (coeff n R K w a) (price n R K w a G) C hc ho hp
      (shifted_price hn hG hs a hk hw) ?_ ?_
    · intro x hx
      rw [←value_eq hn K w a (fun S => χ (x S))]
      exact sign_bound_free hn ha hk hw (Sync.sample hx χ hc ho) hzero hopt
    · intro x hx hh
      rw [←value_eq hn K w a (fun S => χ (x S))] at hh
      exact sign_equal_free hn ha hk hw hcase (Sync.sample hx χ hc ho) hzero hopt hh
  obtain ⟨j,hj,hc',hr⟩ := hfix
  exact ⟨j,hj,hc',Edge.shifted_of_sign hn hj hG hs hr⟩

end Deep.Free

namespace Deep
open Free

/-- For arbitrary nonnegative shadow costs, nonnegative reward for size,
and no relation between the costs and the reward, every common upper
bound on the empty family and the majorities works for every family. -/
theorem price_bound {n R : ℕ} (hn : 2*R ≤ n)
    {K : Finset ℕ} {w : ℕ → ℝ} {a M : ℝ}
    (hk : ∀ k ∈ K, 1 ≤ k ∧ k ≤ R) (hw : ∀ k ∈ K, 0 ≤ w k)
    (hM : 0 ≤ M) (hMaj : ∀ j < R, price n R K w a (majority n R j) ≤ M)
    (F : Fam) (hF : F ⊆ layer n R) (hi : Inter F) :
    price n R K w a F ≤ M := by
  by_cases ha : 0 < a
  case neg =>
    unfold price
    exact (sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt ha)
      (Nat.cast_nonneg _)).trans (sum_nonneg (fun k hx =>
        mul_nonneg (hw k hx) (Nat.cast_nonneg _))))).trans hM
  obtain ⟨G,hG,he,hIG,hs,hsh⟩ := shift_family_all F hF hi
  have hmon : price n R K w a F ≤ price n R K w a G := by
    unfold price
    rw [he]
    apply sub_le_sub_left
    exact sum_le_sum fun k h => mul_le_mul_of_nonneg_left (by exact_mod_cast hsh (R-k)) (hw k h)
  obtain ⟨x,hx,hb⟩ := Sync.support hn (accepts n G) (coeff n R K w a)
  rw [←value_eq hn K w a (fun S => accepts n G (x S))] at hb
  have hf := Sync.sample hx (accepts n G) (fun _ _ h => accepts_mono h)
    (fun _ _ p q e => accepts_opp hG hIG hs p q e)
  exact ((hmon.trans (shifted_price hn hG hs a hk hw)).trans hb).trans
    (sign_bound_free hn ha hk hw hf hM hMaj)

theorem price_necessity {n R : ℕ} (hn : 2*R ≤ n) (hR : 0 < R)
    (K : Finset ℕ) (w : ℕ → ℝ) (a : ℝ) (ha : 0 < a)
    (hk : ∀ k ∈ K, 1 ≤ k ∧ k ≤ R) (hw : ∀ k ∈ K, 0 ≤ w k)
    (hcase : 2*R < n ∨ ∃ k ∈ K, k < R ∧ 0 < w k)
    {F : Fam} (hF : F ⊆ layer n R) (hi : Inter F) (hne : F.Nonempty)
    (hzero : 0 ≤ price n R K w a F)
    (hopt : ∀ j < R, price n R K w a (majority n R j) ≤ price n R K w a F) :
    ∃ j < R, (2*R < n ∨ j+1=R) ∧ IsBlockMaj n R j F ∧
      price n R K w a F = price n R K w a (majority n R j) :=
  unshift_price hn hR K w a ha hk hw hcase
    (shifted_rigid hn ha hk hw hcase) hF hi hne hzero hopt

lemma price_empty (n R : ℕ) (K : Finset ℕ) (w : ℕ → ℝ) (a : ℝ) :
    price n R K w a ∅ = 0 := by
  simp [price,shad]

/-- Exact optimum at arbitrary shadow costs. A size coefficient of either sign
is permitted. Zero is included as an attainable value. -/
theorem price_maximum {n R : ℕ} (hn : 2*R ≤ n) (hR : 0 < R)
    (K : Finset ℕ) (w : ℕ → ℝ) (a : ℝ)
    (hk : ∀ k ∈ K, 1 ≤ k ∧ k ≤ R) (hw : ∀ k ∈ K, 0 ≤ w k) :
    ∃ M : ℝ,
      IsGreatest {z : ℝ | ∃ F : Fam, F ⊆ layer n R ∧ Inter F ∧ z = price n R K w a F} M ∧
      IsGreatest {z : ℝ | z = 0 ∨ ∃ j < R, z = price n R K w a (majority n R j)} M := by
  let V := fun j => price n R K w a (majority n R j)
  obtain ⟨i,hi,hbest⟩ := exists_max_image (range R) V ⟨0,mem_range.mpr hR⟩
  have hij := mem_range.mp hi
  have upper : ∀ j < R, V j ≤ max 0 (V i) :=
    fun j hj => (hbest j (mem_range.mpr hj)).trans (le_max_right _ _)
  refine ⟨max 0 (V i),⟨?_,?_⟩,⟨?_,?_⟩⟩
  · by_cases hx : 0 ≤ V i
    · exact ⟨majority n R i,(majority_good hn hij).1,(majority_good hn hij).2.1,
        max_eq_right hx⟩
    · exact ⟨∅,empty_subset _,by simp [Inter],(max_eq_left (le_of_not_ge hx)).trans
        (price_empty n R K w a).symm⟩
  · rintro _ ⟨F,hF,hI,rfl⟩
    exact price_bound hn hk hw (le_max_left _ _) upper F hF hI
  · by_cases hx : 0 ≤ V i
    · exact .inr ⟨i,hij,max_eq_right hx⟩
    · exact .inl (max_eq_left (le_of_not_ge hx))
  · rintro _ (rfl|⟨j,hj,rfl⟩)
    · exact le_max_left _ _
    · exact upper _ hj

end Deep
#print axioms Deep.price_bound
#print axioms Deep.price_maximum
#print axioms Deep.price_necessity
end

/- ===== 29. PriceCases ===== -/

/-
A block can be relabelled arbitrarily without changing any shadow size.
When n=2R and only the zero layer is charged, optimal nonempty families
of nonnegative value are exactly the complement selectors of such value.
-/

noncomputable section
open Finset
open scoped Classical
namespace Deep

/-- On the middle layer, take exactly one set from each complementary pair. -/
def Selector (n R : ℕ) (F : Fam) : Prop :=
  ∀ A ∈ layer n R, A ∈ F ↔ range n \ A ∉ F

namespace PriceCases

variable {n R j x y m : ℕ} {A B X Y : Block} {F G : Fam}

def exchange (x y : ℕ) (A : Block) : Block := A.map (Equiv.swap x y).toEmbedding

lemma twice (x y : ℕ) (A : Block) : exchange x y (exchange x y A) = A := by
  ext a
  simp only [exchange,mem_map_equiv]
  change Equiv.swap x y (Equiv.swap x y a) ∈ A ↔ a ∈ A
  rw [Equiv.swap_apply_self]

lemma card_exchange (h : ∀ A, exchange x y A ∈ G ↔ A ∈ F) : G.card = F.card := by
  refine card_bij' (fun A _ => exchange x y A) (fun B _ => exchange x y B) ?_ ?_
    (fun A _ => twice x y A) (fun B _ => twice x y B)
  · intro A hA
    exact (h _).mp (by rw [twice]; exact hA)
  · exact fun B hB => (h _).mpr hB

lemma on_ground (hx : x ∈ range n) (hy : y ∈ range n) :
    exchange x y (range n) = range n := by
  apply eq_of_subset_of_card_le _ (by rw [exchange,card_map])
  intro z hz
  obtain ⟨t,ht,rfl⟩ := mem_map.mp hz
  change Equiv.swap x y t ∈ range n
  by_cases e : t = x
  · rw [e,Equiv.swap_apply_left]; exact hy
  by_cases d : t = y
  · rw [d,Equiv.swap_apply_right]; exact hx
  rw [Equiv.swap_apply_of_ne_of_ne e d]
  exact ht

lemma near_exchange (hX : X ∈ powersetCard m (range n)) (hY : Y ∈ powersetCard m (range n))
    (hne : X ≠ Y) (ha : (X ∪ Y).card ≤ m+1) :
    ∃ x y, exchange x y (range n) = range n ∧ exchange x y X = Y := by
  obtain ⟨sx,cx⟩ := mem_powersetCard.mp hX
  obtain ⟨sy,cy⟩ := mem_powersetCard.mp hY
  obtain ⟨x,hx⟩ : (X \ Y).Nonempty :=
    sdiff_nonempty.mpr (fun h => hne (eq_of_subset_of_card_le h (by omega)))
  obtain ⟨y,hy⟩ : (Y \ X).Nonempty :=
    sdiff_nonempty.mpr (fun h => hne (eq_of_subset_of_card_le h (by omega)).symm)
  obtain ⟨hxX,hxY⟩ := mem_sdiff.mp hx
  obtain ⟨hyY,hyX⟩ := mem_sdiff.mp hy
  refine ⟨x,y,on_ground (sx hxX) (sy hyY),?_⟩
  have eq : insert x Y = X ∪ Y :=
    eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨mem_union.mpr (.inl hxX),subset_union_right⟩)
      (by rw [card_insert_of_notMem hxY,cy]; exact ha)
  apply eq_of_subset_of_card_le _ (by rw [exchange,card_map,cx,cy])
  intro z hz
  obtain ⟨t,ht,rfl⟩ := mem_map.mp hz
  change Equiv.swap x y t ∈ Y
  by_cases e : t = x
  · rw [e,Equiv.swap_apply_left]; exact hyY
  rw [Equiv.swap_apply_of_ne_of_ne e (fun d : t = y => hyX (d ▸ ht))]
  exact (mem_insert.mp (show t ∈ insert x Y by rw [eq]; exact mem_union.mpr (.inl ht))).resolve_left e

lemma exh_layer (hg : exchange x y (range n) = range n) (b : ℕ) (A : Block) :
    exchange x y A ∈ layer n b ↔ A ∈ layer n b := by
  have eq : exchange x y A ⊆ range n ↔ A ⊆ range n := by
    conv => lhs; rhs; rw [← hg]
    exact map_subset_map
  rw [mem_layer,mem_layer,eq,exchange,card_map]

lemma exh_block (hg : exchange x y (range n) = range n) (e : exchange x y X = Y)
    (R j : ℕ) (A : Block) :
    exchange x y A ∈ blockMaj n R j Y ↔ A ∈ blockMaj n R j X := by
  rw [blockMaj,blockMaj,mem_filter,mem_filter,exh_layer hg,← e,exchange,exchange,← map_inter,card_map]

lemma exh_shad (hg : exchange x y (range n) = range n)
    (h : ∀ B, exchange x y B ∈ G ↔ B ∈ F) (b : ℕ) (A : Block) :
    exchange x y A ∈ shad n b G ↔ A ∈ shad n b F := by
  rw [mem_shad,mem_shad,exh_layer hg]
  constructor
  · rintro ⟨ha,B,hB,hs⟩
    refine ⟨ha,exchange x y B,(h _).mp (by rw [twice]; exact hB),?_⟩
    have ht : exchange x y (exchange x y A) ⊆ exchange x y B := map_subset_map.mpr hs
    rwa [twice] at ht
  · rintro ⟨ha,B,hB,hs⟩
    exact ⟨ha,exchange x y B,(h _).mpr hB,map_subset_map.mpr hs⟩


lemma relabel_card (hn : 2*R ≤ n) (hj : j < R) (hX : X ∈ layer n (2*j+1)) :
    (blockMaj n R j X).card = (majority n R j).card ∧
    ∀ b, (shad n b (blockMaj n R j X)).card = (shad n b (majority n R j)).card := by
  have h0 : range (2*j+1) ∈ powersetCard (2*j+1) (range n) :=
    mem_powersetCard.mpr ⟨range_mono (by omega),card_range _⟩
  refine Undo.propagate (fun Y => (blockMaj n R j Y).card = (majority n R j).card ∧
    ∀ b, (shad n b (blockMaj n R j Y)).card = (shad n b (majority n R j)).card)
    h0 hX ⟨rfl,fun _ => rfl⟩ ?_
  intro A ha B hb hu h
  by_cases he : A = B
  · exact he ▸ h
  obtain ⟨x,y,hg,e⟩ := near_exchange ha hb he hu
  have hc := exh_block hg e R j
  exact ⟨(card_exchange hc).trans h.1, fun b =>
    (card_exchange (exh_shad hg hc b)).trans (h.2 b)⟩

lemma majority_ne (hn : 2*R ≤ n) (hj : j < R) : (majority n R j).Nonempty := by
  have hi : range (j+1) ⊆ range R ∩ range (2*j+1) :=
    subset_inter (range_mono (by omega)) (range_mono (by omega))
  have hc := card_le_card hi
  rw [card_range] at hc
  exact ⟨range R,mem_filter.mpr ⟨mem_layer.mpr ⟨range_mono (by omega),card_range _⟩,hc⟩⟩

end PriceCases

/-- Arbitrary labels on a majority block leave the entire shadow profile unchanged. -/
theorem block_data {n R j : ℕ} {F : Fam} (hn : 2*R ≤ n) (hj : j < R)
    (hm : IsBlockMaj n R j F) :
    F ⊆ layer n R ∧ Inter F ∧ F.Nonempty ∧ F.card = (majority n R j).card ∧
      ∀ b, (shad n b F).card = (shad n b (majority n R j)).card := by
  obtain ⟨X,hX,rfl⟩ := hm
  have hc := PriceCases.relabel_card hn hj hX
  refine ⟨filter_subset _ _,?_,card_pos.mp (by rw [hc.1]; exact card_pos.mpr (PriceCases.majority_ne hn hj)),hc⟩
  intro A hA B hB hab
  have ha : j < (A ∩ X).card := (mem_filter.mp hA).2
  have hb : j < (B ∩ X).card := (mem_filter.mp hB).2
  have hd : Disjoint (A ∩ X) (B ∩ X) :=
    hab.mono inter_subset_left inter_subset_left
  have inc : (A ∩ X) ∪ (B ∩ X) ⊆ X :=
    union_subset inter_subset_right inter_subset_right
  have hu := card_le_card inc
  rw [card_union_of_disjoint hd,(mem_layer.mp hX).2] at hu
  omega

theorem block_price {n R j : ℕ} {F : Fam} (hn : 2*R ≤ n) (hj : j < R)
    (hm : IsBlockMaj n R j F) (K : Finset ℕ) (w : ℕ → ℝ) (a : ℝ) :
    price n R K w a F = price n R K w a (majority n R j) := by
  obtain ⟨_,_,_,hc,hs⟩ := block_data hn hj hm
  unfold price
  rw [hc]
  exact congrArg (fun t : ℝ => a * (majority n R j).card - t)
    (sum_congr rfl (fun k _ => by rw [hs]))

namespace PriceCases

variable {n R j : ℕ} {F G : Fam} {A : Block}

lemma compl_layer (hn : n = 2*R) (hA : A ∈ layer n R) :
    range n \ A ∈ layer n R := by
  obtain ⟨s,c⟩ := mem_layer.mp hA
  refine mem_layer.mpr ⟨sdiff_subset,?_⟩
  rw [card_sdiff_of_subset s,card_range,c]
  omega

lemma size_bound (hn : n = 2*R) (hF : F ⊆ layer n R) (hi : Inter F) :
    2*F.card ≤ (layer n R).card ∧
    (2*F.card = (layer n R).card ↔ Selector n R F) := by
  let C : Fam := F.image (fun A => range n \ A)
  have hc : C.card = F.card := by
    apply card_image_iff.mpr
    intro A hA B hB e
    have h := congrArg (fun X : Block => range n \ X) e
    change range n \ (range n \ A) = range n \ (range n \ B) at h
    rwa [Finset.sdiff_sdiff_eq_self (mem_layer.mp (hF hA)).1,
      Finset.sdiff_sdiff_eq_self (mem_layer.mp (hF hB)).1] at h
  have hd : Disjoint F C := by
    refine disjoint_left.mpr ?_
    intro A hA h
    obtain ⟨B,hB,rfl⟩ := mem_image.mp h
    exact hi B hB _ hA disjoint_sdiff
  have hs : F ∪ C ⊆ layer n R := by
    apply union_subset hF
    intro A hA
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hA
    exact compl_layer hn (hF hB)
  have eq : (F ∪ C).card = 2*F.card := by
    rw [card_union_of_disjoint hd,hc,two_mul]
  rw [← eq]
  refine ⟨card_le_card hs, ?_⟩
  constructor
  · intro h A hA
    have e := eq_of_subset_of_card_le hs (le_of_eq h.symm)
    have ha : A ∈ F ∪ C := e.symm ▸ hA
    constructor
    · exact fun h1 h2 => hi _ h1 _ h2 disjoint_sdiff
    · intro h1
      rcases mem_union.mp ha with ha|ha
      · exact ha
      obtain ⟨B,hB,rfl⟩ := mem_image.mp ha
      rw [Finset.sdiff_sdiff_eq_self (mem_layer.mp (hF hB)).1] at h1
      exact False.elim (h1 hB)
  · intro sel
    have rev : layer n R ⊆ F ∪ C := by
      intro A hA
      apply mem_union.mpr
      by_cases ha : A ∈ F
      · exact .inl ha
      have hb : range n \ A ∈ F := by
        by_contra h
        exact ha ((sel A hA).mpr h)
      exact .inr (mem_image.mpr ⟨_,hb,Finset.sdiff_sdiff_eq_self (mem_layer.mp hA).1⟩)
    rw [Subset.antisymm hs rev]

lemma star_sel (hn : n = 2*R) (hR : 0 < R) : Selector n R (majority n R 0) := by
  have star : ∀ B ∈ layer n R, B ∈ majority n R 0 ↔ 0 ∈ B := by
    intro B hB
    rw [majority,mem_filter,and_iff_right hB,pref,card_pos]
    constructor
    · rintro ⟨x,hx⟩
      obtain ⟨h,h'⟩ := mem_inter.mp hx
      have : x < 2*0+1 := mem_range.mp h'
      rwa [show x = 0 by omega] at h
    · intro h
      exact ⟨0,mem_inter.mpr ⟨h,mem_range.mpr (by omega)⟩⟩
  intro A hA
  rw [star A hA,star _ (compl_layer hn hA),mem_sdiff,and_iff_right (mem_range.mpr (by omega)),not_not]

end PriceCases

theorem selector_inter {n R : ℕ} {F : Fam} (hn : n = 2*R) (hR : 0 < R)
    (hF : F ⊆ layer n R) (hsel : Selector n R F) : Inter F ∧ F.Nonempty := by
  constructor
  · intro A hA B hB hd
    have sub : B ⊆ range n \ A := by
      intro x hx
      exact mem_sdiff.mpr ⟨(mem_layer.mp (hF hB)).1 hx,fun h => disjoint_left.mp hd h hx⟩
    have e : B = range n \ A := eq_of_subset_of_card_le sub (by
      rw [(mem_layer.mp (PriceCases.compl_layer hn (hF hA))).2,(mem_layer.mp (hF hB)).2])
    exact (hsel _ (hF hA)).mp hA (e ▸ hB)
  · have h : range R ∈ layer n R := mem_layer.mpr ⟨range_mono (by omega),card_range _⟩
    by_cases b : range n \ range R ∈ F
    · exact ⟨_,b⟩
    · exact ⟨_,(hsel _ h).mpr b⟩

namespace PriceCases

lemma compare {n R : ℕ} {K : Finset ℕ} {w : ℕ → ℝ} {a : ℝ}
    (ha : 0 < a) (hk : ∀ k ∈ K, 1 ≤ k ∧ k ≤ R) (hz : ∀ k ∈ K, k < R → w k = 0)
    {F G : Fam} (hF : F.Nonempty) (hG : G.Nonempty) :
    price n R K w a F ≤ price n R K w a G ↔ F.card ≤ G.card := by
  have same : (∑ k ∈ K, w k * (shad n (R-k) F).card) =
      ∑ k ∈ K, w k * (shad n (R-k) G).card := by
    apply sum_congr rfl
    intro k h
    rcases lt_or_eq_of_le (hk k h).2 with he | he
    · rw [hz k h he,zero_mul,zero_mul]
    · rw [he,Nat.sub_self,PriceUndo.zero_layer n hF,PriceUndo.zero_layer n hG]
  rw [price,price,same,sub_le_sub_iff_right,mul_le_mul_iff_right₀ ha,Nat.cast_le]

end PriceCases

/-- The exceptional case. The nonnegativity test compares the common value
of the selectors with the empty family's value zero. -/
theorem exceptional_price_iff {n R : ℕ} (hn : n = 2*R) (hR : 0 < R)
    (K : Finset ℕ) (w : ℕ → ℝ) (a : ℝ) (ha : 0 < a)
    (hk : ∀ k ∈ K, 1 ≤ k ∧ k ≤ R) (hz : ∀ k ∈ K, k < R → w k = 0)
    {F : Fam} (hF : F ⊆ layer n R) (hi : Inter F) (hne : F.Nonempty) :
    (0 ≤ price n R K w a F ∧ ∀ j < R, price n R K w a (majority n R j) ≤ price n R K w a F) ↔
    (0 ≤ price n R K w a F ∧ Selector n R F) := by
  have hn' := le_of_eq hn.symm
  have hf := PriceCases.size_bound hn hF hi
  apply and_congr_right
  intro _
  constructor
  · intro opt
    obtain ⟨hs,hsi,_⟩ := majority_good hn' hR
    have eq := (PriceCases.size_bound hn hs hsi).2.mpr (PriceCases.star_sel hn hR)
    have hle := (PriceCases.compare ha hk hz (PriceCases.majority_ne hn' hR) hne).mp (opt 0 hR)
    exact hf.2.mp (le_antisymm hf.1 (by omega))
  · intro sel j hj
    obtain ⟨hs,hsi,_⟩ := majority_good hn' hj
    have he := hf.2.mpr sel
    have hle := (PriceCases.size_bound hn hs hsi).1
    exact (PriceCases.compare ha hk hz (PriceCases.majority_ne hn' hj) hne).mpr (by omega)

end Deep
end

/- ===== 30. PriceClass ===== -/

/-
All maximizing families, including ties with the empty family.
A nonpositive size coefficient is allowed in the last theorem.
-/

noncomputable section
open Finset
open scoped Classical
namespace Deep

/-- Feasibility and optimality against every intersecting family on the layer. -/
def PriceOpt (n R : ℕ) (K : Finset ℕ) (w : ℕ → ℝ) (a : ℝ) (F : Fam) : Prop :=
  F ⊆ layer n R ∧ Inter F ∧
    ∀ G : Fam, G ⊆ layer n R → Inter G → price n R K w a G ≤ price n R K w a F

/-- It suffices to compare with the empty family and the R standard blocks. -/
theorem price_opt_test {n R : ℕ} (hn : 2*R ≤ n) {K : Finset ℕ} {w : ℕ → ℝ} {a : ℝ}
    (hk : ∀ k ∈ K, 1 ≤ k ∧ k ≤ R) (hw : ∀ k ∈ K, 0 ≤ w k) (F : Fam) :
    PriceOpt n R K w a F ↔
    F ⊆ layer n R ∧ Inter F ∧ 0 ≤ price n R K w a F ∧
      ∀ i < R, price n R K w a (majority n R i) ≤ price n R K w a F := by
  constructor
  · rintro ⟨hF,hi,h⟩
    refine ⟨hF,hi,?_,fun i hI =>
      h _ (majority_good hn hI).1 (majority_good hn hI).2.1⟩
    rw [← price_empty n R K w a]
    exact h ∅ (empty_subset _) (by simp [Inter])
  · rintro ⟨hF,hi,hz,h⟩
    exact ⟨hF,hi,price_bound hn hk hw hz h⟩

/-- Complete classification for positive reward. The branches may overlap:
a block majority can also be a complement selector. In the last branch
the value of every selector is the same, so only zero needs to be tested. -/
theorem price_opt_iff {n R : ℕ} (hn : 2*R ≤ n) (hR : 0 < R)
    (K : Finset ℕ) (w : ℕ → ℝ) (a : ℝ) (ha : 0 < a)
    (hk : ∀ k ∈ K, 1 ≤ k ∧ k ≤ R) (hw : ∀ k ∈ K, 0 ≤ w k) (F : Fam) :
    PriceOpt n R K w a F ↔
    (F = ∅ ∧ ∀ i < R, price n R K w a (majority n R i) ≤ 0) ∨
    (∃ j < R, IsBlockMaj n R j F ∧
      price n R K w a (majority n R j) = price n R K w a F ∧
      0 ≤ price n R K w a (majority n R j) ∧
      ∀ i < R, price n R K w a (majority n R i) ≤ price n R K w a (majority n R j)) ∨
    (n = 2*R ∧ (∀ k ∈ K, k < R → w k = 0) ∧
      F ⊆ layer n R ∧ Selector n R F ∧ 0 ≤ price n R K w a F) := by
  rw [price_opt_test hn hk hw]
  constructor
  · rintro ⟨hF,hi,hz,h⟩
    by_cases he : F = ∅
    · rw [he,price_empty] at h
      exact .inl ⟨he,h⟩
    have hne := nonempty_iff_ne_empty.mpr he
    by_cases hc : 2*R < n ∨ ∃ k ∈ K, k < R ∧ 0 < w k
    · obtain ⟨j,hj,_,hb,eq⟩ := price_necessity hn hR K w a ha hk hw hc hF hi hne hz h
      exact .inr (.inl ⟨j,hj,hb,eq.symm,hz.trans_eq eq,fun i hI => (h i hI).trans_eq eq⟩)
    have hn' : n = 2*R := le_antisymm (not_lt.mp (fun p => hc (.inl p))) hn
    have hz' : ∀ k ∈ K, k < R → w k = 0 := by
      intro k hK hl
      exact le_antisymm (not_lt.mp (fun p => hc (.inr ⟨k,hK,hl,p⟩))) (hw k hK)
    have hs := (exceptional_price_iff hn' hR K w a ha hk hz' hF hi hne).mp ⟨hz,h⟩
    exact .inr (.inr ⟨hn',hz',hF,hs.2,hz⟩)
  · rintro (⟨rfl,h⟩ | ⟨j,hj,hb,eq,hz,h⟩ | ⟨hn',hz',hF,hs,hz⟩)
    · rw [price_empty]
      exact ⟨empty_subset _,by simp [Inter],le_rfl,h⟩
    · obtain ⟨hF,hi,_⟩ := block_data hn hj hb
      exact ⟨hF,hi,hz.trans_eq eq,fun i hI => (h i hI).trans_eq eq⟩
    · obtain ⟨hi,hne⟩ := selector_inter hn' hR hF hs
      exact ⟨hF,hi,(exceptional_price_iff hn' hR K w a ha hk hz' hF hi hne).mpr ⟨hz,hs⟩⟩

namespace PriceCases

lemma shadow_ne {n R k : ℕ} {F : Fam} (hF : F ⊆ layer n R) (hne : F.Nonempty) :
    (shad n (R-k) F).Nonempty := by
  obtain ⟨A,hA⟩ := hne
  obtain ⟨hs,hc⟩ := mem_layer.mp (hF hA)
  obtain ⟨B,hB,he⟩ := exists_subset_card_eq (show R-k ≤ A.card by omega)
  exact ⟨B,mem_shad.mpr ⟨mem_layer.mpr ⟨hB.trans hs,he⟩,A,hA,hB⟩⟩

lemma price_nonpos {n R : ℕ} {K : Finset ℕ} {w : ℕ → ℝ} {a : ℝ}
    (ha : a ≤ 0) (hw : ∀ k ∈ K, 0 ≤ w k) (F : Fam) :
    price n R K w a F ≤ 0 := by
  exact sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg ha (Nat.cast_nonneg _)).trans
    (sum_nonneg (fun k h => mul_nonneg (hw k h) (Nat.cast_nonneg _))))

end PriceCases

/-- If size has nonpositive reward, either every feasible family is optimal
(all coefficients zero) or the empty family is the unique optimum. -/
theorem price_nonpos_iff {n R : ℕ} (hn : 2*R ≤ n)
    (K : Finset ℕ) (w : ℕ → ℝ) (a : ℝ) (ha : a ≤ 0)
    (hk : ∀ k ∈ K, 1 ≤ k ∧ k ≤ R) (hw : ∀ k ∈ K, 0 ≤ w k) (F : Fam) :
    PriceOpt n R K w a F ↔
    F = ∅ ∨ (a = 0 ∧ (∀ k ∈ K, w k = 0) ∧ F ⊆ layer n R ∧ Inter F) := by
  rw [price_opt_test hn hk hw]
  constructor
  · rintro ⟨hF,hi,hz,_⟩
    by_cases he : F = ∅
    · exact .inl he
    have hne := nonempty_iff_ne_empty.mpr he
    have hc : 0 < (F.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hne)
    have hp : ∀ k ∈ K, 0 ≤ w k * (shad n (R-k) F).card := fun k h =>
      mul_nonneg (hw k h) (Nat.cast_nonneg _)
    have hle := sub_nonneg.mp hz
    have heq : a = 0 := by
      have heq' : 0 ≤ a * (F.card : ℝ) := (sum_nonneg hp).trans hle
      exact le_antisymm ha ((mul_le_mul_iff_left₀ hc).mp (by rw [zero_mul]; exact heq'))
    refine .inr ⟨heq,?_,hF,hi⟩
    intro k h
    have hpos : 0 < ((shad n (R-k) F).card : ℝ) :=
      Nat.cast_pos.mpr (card_pos.mpr (PriceCases.shadow_ne hF hne))
    have hs := (single_le_sum hp h).trans hle
    rw [heq,zero_mul] at hs
    exact le_antisymm ((mul_le_mul_iff_left₀ hpos).mp (by rw [zero_mul]; exact hs)) (hw _ h)
  · rintro (rfl | ⟨rfl,h,hF,hi⟩)
    · rw [price_empty]
      exact ⟨empty_subset _,by simp [Inter],le_rfl,fun _ _ => PriceCases.price_nonpos ha hw _⟩
    · have he : price n R K w 0 F = 0 := by
        rw [price,zero_mul,sum_eq_zero (fun i hI => by rw [h i hI,zero_mul]),sub_zero]
      rw [he]
      exact ⟨hF,hi,le_rfl,fun _ _ => PriceCases.price_nonpos ha hw _⟩

#print axioms price_opt_iff
#print axioms price_nonpos_iff

end Deep
end

/- ===== 31. Stationary ===== -/

noncomputable section
open Finset
open scoped Classical
namespace Deep.Sync
variable {A I : Type} {s : Finset A} {J : Finset I} {T : I → A → A}

def Closed (J : Finset I) (T : I → A → A) (s : Finset A) : Prop :=
  ∀ x ∈ s, ∀ i ∈ J, T i x ∈ s

/-- A constant difference of two Laplacians on a closed class must be zero. -/
lemma rate_le (hs : s.Nonempty) (hc : Closed J T s)
    (f g : A → ℝ) (c d : ℝ)
    (h : ∀ x ∈ s, lap J T f x + c ≤ lap J T g x + d) : c ≤ d := by
  obtain ⟨x,hx,hm⟩ := exists_max_image s (fun x => f x - g x) hs
  have hh : lap J T g x ≤ lap J T f x := by
    apply sum_le_sum
    intro i hi
    have e := hm _ (hc x hx i hi)
    linarith only [e]
  exact le_of_add_le_add_left ((add_le_add_left hh c).trans (h x hx))

lemma unique_rate (hs : s.Nonempty) (hc : Closed J T s)
    (f g : A → ℝ) (c d : ℝ)
    (h : ∀ x ∈ s, lap J T f x + c = lap J T g x + d) : c = d :=
  le_antisymm (rate_le hs hc f g c d (fun x hx => (h x hx).le))
    (rate_le hs hc g f d c (fun x hx => (h x hx).ge))

lemma closed_injective (hs : s.Nonempty) (hc : Closed J T s)
    (hmin : ∀ u ⊆ s, u.Nonempty → Closed J T u → s.card ≤ u.card) :
    Function.Injective (augmented s J T) := by
  suffices ker : ∀ g : ↥s → ℝ, augmented s J T g = 0 → g = 0 by
    intro f g hfg
    exact sub_eq_zero.mp (ker (f-g) (by rw [map_sub,hfg,sub_self]))
  intro g hg
  let f := extend s g
  have eq : ∀ x ∈ s, lap J T f x + (∑ u ∈ s,f u) = 0 := by
    intro x hx
    exact congrFun hg ⟨x,hx⟩
  have hz : (∑ u ∈ s,f u) = 0 :=
    unique_rate hs hc f (fun _ => 0) _ _ (fun x hx => by rw [eq x hx]; simp [lap])
  obtain ⟨x,hx,hm⟩ := exists_max_image s f hs
  let Amax := s.filter (fun z => f z = f x)
  have hclose : Closed J T Amax := by
    intro y hy i hi
    obtain ⟨hys,he⟩ := mem_filter.mp hy
    have hl : lap J T f y = 0 := by simpa [hz] using eq y hys
    have hn : ∀ j ∈ J, 0 ≤ f y - f (T j y) :=
      fun j hj => sub_nonneg.mpr ((hm _ (hc y hys j hj)).trans he.ge)
    have e := (sum_eq_zero_iff_of_nonneg hn).mp hl i hi
    exact mem_filter.mpr ⟨hc y hys i hi,(sub_eq_zero.mp e).symm.trans he⟩
  have inc : Amax ⊆ s := filter_subset _ _
  have hfull : Amax = s := eq_of_subset_of_card_le inc
    (hmin Amax inc ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩ hclose)
  have con : ∀ z ∈ s, f z = f x := fun z hz =>
    (mem_filter.mp (show z ∈ Amax by rwa [hfull])).2
  rw [sum_congr (s₁:=s) rfl con,sum_const,nsmul_eq_mul] at hz
  have e := (mul_eq_zero.mp hz).resolve_left (by exact_mod_cast (card_pos.mpr hs).ne')
  funext z
  have hv := (con _ z.property).trans e
  simpa [f] using hv

/-- On any closed nonempty finite system of simultaneous deterministic moves,
there are weights of mass 1 annihilating the Laplacian, supported inside
the system. No irreducibility assumption on the joint system is required. -/
theorem stationary (hs : s.Nonempty) (hc : Closed J T s) :
    ∃ U ⊆ s, ∃ w : A → ℝ, (∀ x ∈ U, 0 ≤ w x) ∧ (∑ x ∈ U, w x) = 1 ∧
      ∀ g : A → ℝ, (∑ x ∈ U, w x * lap J T g x) = 0 := by
  let subs := s.powerset.filter fun u => u.Nonempty ∧ Closed J T u
  have hsub : subs.Nonempty :=
    ⟨s,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),hs,hc⟩⟩
  obtain ⟨U,hU,hmin⟩ := exists_min_image subs card hsub
  obtain ⟨hu,hne,hcl⟩ := mem_filter.mp hU
  have hinj := closed_injective hne hcl (fun V hv he h =>
    hmin V (mem_filter.mpr ⟨mem_powerset.mpr (hv.trans (mem_powerset.mp hu)),he,h⟩))
  have solve (z : A) : ∃ f : A → ℝ, ∀ x ∈ U,
      lap J T f x + (∑ y ∈ U, f y) = if x = z then 1 else 0 := by
    obtain ⟨g,hg⟩ := LinearMap.surjective_of_injective hinj
      (fun x => if x.val = z then (1:ℝ) else 0)
    exact ⟨extend U g,fun x hx => congrFun hg ⟨x,hx⟩⟩
  choose basis hb using solve
  let w := fun z => ∑ y ∈ U, basis z y
  have sumlaw (g : A → ℝ) : ∃ f : A → ℝ, ∀ x ∈ U,
      lap J T f x + (∑ z ∈ U, w z * g z) = g x := by
    let f := fun y => ∑ z ∈ U, basis z y * g z
    refine ⟨f,?_⟩
    intro x hx
    have hl : lap J T f x = ∑ z ∈ U, lap J T (basis z) x * g z := by
      simp only [lap,f,←sum_sub_distrib,sum_mul,sub_mul]
      exact sum_comm
    rw [hl,←sum_add_distrib]
    calc
      _ = ∑ z ∈ U, (if x=z then (1:ℝ) else 0)*g z := by
        apply sum_congr rfl
        intro z _
        rw [← add_mul,←hb z x hx]
      _ = _ := by simp [ite_mul,hx]
  refine ⟨U,mem_powerset.mp hu,w,?_,?_,?_⟩
  · intro x _
    apply rate_le hne hcl (fun _ => 0) (basis x) 0 (w x)
    intro y hy
    unfold w
    rw [hb x y hy]
    simp only [lap,sub_self,sum_const_zero,add_zero]
    split <;> norm_num
  · obtain ⟨f,hf⟩ := sumlaw (fun _ => 1)
    exact unique_rate hne hcl f (fun _ => 0) _ _ (fun x hx => by
      simpa [lap] using hf x hx)
  · intro g
    obtain ⟨f,hf⟩ := sumlaw (lap J T g)
    exact unique_rate hne hcl f g _ _ (fun x hx => by rw [hf x hx,add_zero])

end Deep.Sync
end

/- ===== 32. Arrays ===== -/

noncomputable section
open Finset
open scoped Classical
namespace Deep.Sync
variable {n R : ℕ} {x : Block → Trace}

def canon (A : Fam) (x : Block → Trace) (S : Block) : Trace :=
  if S ∈ A then x S else 0

lemma finite_configs (n R : ℕ) (A : Fam) (ha : A ⊆ (range R).powerset) :
    ∃ V : Finset (Block → Trace), ∀ x, Good n R x → canon A x ∈ V := by
  induction A using Finset.induction_on with
  | empty =>
    refine ⟨{fun _ => 0},fun x _ => mem_singleton.mpr ?_⟩
    funext S
    simp [canon]
  | @insert S A h ih =>
    obtain ⟨V,hV⟩ := ih (Subset.trans (subset_insert ..) ha)
    let U := fibre n R 0 S
    let set := fun p : Trace × (Block → Trace) => fun B : Block =>
      if B=S then p.1 else p.2 B
    refine ⟨(U ×ˢ V).image set, ?_⟩
    intro x hx
    refine mem_image.mpr ⟨(x S,canon A x),mem_product.mpr
      ⟨hx.1 _ (mem_powerset.mp (ha (mem_insert_self ..))),hV x hx⟩,?_⟩
    funext B
    by_cases e : B=S
    · simp [set,canon,e]
    · simp [set,canon,e]

lemma canon_good (hx : Good n R x) : Good n R (canon (range R).powerset x) := by
  have eq (S : Block) (hs : S ⊆ range R) : canon (range R).powerset x S = x S :=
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
theorem uniform_arrays (hn : 2*R ≤ n) :
    ∃ U : Finset (Block → Trace), ∃ w : (Block → Trace) → ℝ,
      (∀ x ∈ U, Good n R x) ∧ (∀ x ∈ U, 0 ≤ w x) ∧ (∑ x ∈ U, w x) = 1 ∧
      ∀ (χ : Trace → Prop) (S : Block), S ⊆ range R →
      (fibre n R 0 S).card * (∑ x ∈ U, w x * if χ (x S) then (1:ℝ) else 0) =
      count (fibre n R 0 S) χ := by
  let A := (range R).powerset
  obtain ⟨V,hV⟩ := finite_configs n R A (Subset.refl _)
  let E := V.filter (Good n R)
  have hE (x) (hx : Good n R x) : canon A x ∈ E :=
    mem_filter.mpr ⟨hV x hx,canon_good hx⟩
  let T := fun j : ℕ × Bool => fun x : Block → Trace => canon A (fun S => step n j (x S))
  have hc : Closed (moves n) T E := by
    intro x hx j _
    exact hE _ (update (mem_filter.mp hx).2 j)
  obtain ⟨U,hu,w,hw,h1,hstat⟩ := stationary ⟨_,hE _ (start hn)⟩ hc
  have good : ∀ x ∈ U, Good n R x := fun x hx => (mem_filter.mp (hu hx)).2
  refine ⟨U,w,good,hw,h1,?_⟩
  intro χ S hs
  let F : Trace → ℝ := fun p => if χ p then 1 else 0
  obtain ⟨g,hg⟩ := poisson (fibre_kernel (n:=n) (R:=R) (a:=0) (by norm_num) S) F
  have he := hstat (fun x => g (x S))
  have ht : ∀ x ∈ U, lap (moves n) T (fun x => g (x S)) x =
      (fibre n R 0 S).card * F (x S) - count (fibre n R 0 S) χ := by
    intro x hx
    have hm : S ∈ A := mem_powerset.mpr hs
    have hb := hg (x S) ((good x hx).1 S hs)
    rw [show (∑ z ∈ fibre n R 0 S,F z) = count _ χ from Heat.sum_count _ χ] at hb
    simpa only [lap,T,canon,ite_eq_left hm] using hb
  have heq : ∀ x ∈ U, w x * lap (moves n) T (fun x => g (x S)) x =
      (fibre n R 0 S).card * (w x * F (x S)) - w x * count (fibre n R 0 S) χ := by
    intro x hx
    rw [ht x hx]
    ring
  rw [sum_congr (s₁:=U) rfl heq,sum_sub_distrib,←mul_sum,←sum_mul,h1,one_mul] at he
  exact sub_eq_zero.mp he

end Deep.Sync
end

/- ===== 33. Mixture ===== -/

noncomputable section
open Finset
open scoped Classical
namespace Deep
namespace Mixture
open Free
variable {n R k : ℕ} {F : Fam}

lemma sample_mix (hn : 2*R ≤ n) (hR : 0 < R) {f : Block → Prop}
    (hf : MonInt R f) :
    ∃ j < R, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ top n R f = t * (majority n R j).card ∧
      ∀ k, 1 ≤ k → k ≤ R →
        t * (shad n (R-k) (majority n R j)).card ≤ lower n R k f := by
  by_cases h : f (range R)
  case neg =>
    have hz (P : Trace) : ¬f (signs R P) := fun he =>
      h (hf.1 _ _ (signs_sub _ _) (Subset.refl _) he)
    exact ⟨0,hR,0,le_rfl,zero_le_one,by simp [top,count,hz],
      fun k _ _ => by simp [lower,count,hz]⟩
  obtain ⟨j,hj⟩ := Bridge.choose_index hR hf
  have hfull : f (range (j+1)) := hj.2.2.elim id (fun e => by rwa [e])
  let N := ((majority n R j).card:ℝ)
  have hnpos : 0 < N := by
    unfold N
    exact_mod_cast card_pos.mpr (majority_nonempty hn hj.1)
  have ht : 0 ≤ top n R f := by unfold top count; positivity
  have hdiff : 0 ≤ N - top n R f := (deficits hn hf hj hfull (Nat.zero_le R)).1
  let t := top n R f / N
  have hmul : t*N = top n R f := div_mul_cancel₀ _ hnpos.ne'
  have ht1 : t ≤ 1 := (div_le_one hnpos).mpr (sub_nonneg.mp hdiff)
  refine ⟨j,hj.1,t,div_nonneg ht hnpos.le,ht1,hmul.symm,?_⟩
  intro k hk hkr
  have hbound := (deficits hn hf hj hfull hkr).2
  have hs := mul_le_mul_of_nonneg_right (rel_strict hn hj.1 hk hkr).le (sub_nonneg.mpr ht1)
  change ((shad n (R-k) (majority n R j)).card:ℝ) - lower n R k f ≤
    rel j k * (N-top n R f) at hbound
  change rel j k * N * (1-t) ≤ _ at hs
  rw [←hmul] at hbound
  linarith only [hs,hbound]

abbrev Config := Block → Trace
def flags (χ : Trace → Prop) (x : Config) : Block → Prop := fun S => χ (x S)

lemma expected (hn : 2*R ≤ n) (hF : F ⊆ layer n R) (hs : Shifted n R F) :
    ∃ U : Finset Config, ∃ w : Config → ℝ,
      (∀ x ∈ U, Sync.Good n R x) ∧ (∀ x ∈ U, 0 ≤ w x) ∧ (∑ x ∈ U, w x) = 1 ∧
      (∑ x ∈ U, w x * top n R (flags (accepts n F) x)) = F.card ∧
      ∀ k, k ≤ R → (∑ x ∈ U, w x * lower n R k (flags (accepts n F) x)) ≤
        (shad n (R-k) F).card := by
  let χ := accepts n F
  let A := (range R).powerset
  obtain ⟨U,w,hgood,hw,h1,hlaw⟩ := Sync.uniform_arrays hn
  let mean := fun S => ∑ x ∈ U, w x * if χ (x S) then (1:ℝ) else 0
  have eq (a : ℤ) :
      (∑ x ∈ U, w x * count (paths n a (2*(R:ℤ)-n)) (fun p => χ (x (signs R p)))) =
        ∑ S ∈ A, (fibre n R a S).card * mean S := by
    have hx (x : Config) :
        count (paths n a (2*(R:ℤ)-n)) (fun p => χ (x (signs R p))) =
          ∑ S ∈ A, (fibre n R a S).card * (if χ (x S) then (1:ℝ) else 0) := by
      rw [Score.decompose]
      exact sum_congr rfl fun S _ => Score.signs_count a S (fun P => χ (x P))
    simp_rw [hx,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun S _ => by
      rw [show mean S = ∑ x ∈ U, w x * if χ (x S) then (1:ℝ) else 0 from rfl,mul_sum]
      exact sum_congr rfl fun x _ => mul_left_comm _ _ _
  refine ⟨U,w,hgood,hw,h1,?_,?_⟩
  · unfold top flags
    rw [eq 0,←(count_accepts hn (Nat.zero_le R) hF hs).1, Score.decompose]
    exact sum_congr rfl fun S hS => hlaw χ S (mem_powerset.mp hS)
  · intro k hk
    unfold lower flags
    rw [eq _,←(count_accepts hn hk hF hs).2,Score.decompose]
    apply sum_le_sum
    intro S hS
    apply le_of_mul_le_mul_left _ (Score.zero_pos hn hS)
    rw [mul_left_comm,show ((fibre n R 0 S).card:ℝ)*mean S = count _ χ
      from hlaw χ S (mem_powerset.mp hS)]
    exact fibre_order S χ (fun _ _ h => accepts_mono h)

lemma collect {U : Finset Config} {J : Config → ℕ}
    (hj : ∀ x ∈ U, J x < R) (v : Config → ℝ) (C : ℕ → ℝ) :
    (∑ j ∈ range R, (∑ x ∈ U.filter (fun y => J y = j), v x) * C j) =
      ∑ x ∈ U, v x * C (J x) := by
  have hm : ∀ x ∈ U, J x ∈ range R := fun x hx => mem_range.mpr (hj x hx)
  rw [← sum_fiberwise_of_maps_to hm (fun x => v x * C (J x))]
  apply sum_congr rfl
  intro j _
  rw [sum_mul]
  exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]

end Mixture

open Mixture Free
/-- A single subprobability mixture of block majorities reproduces the
size of the family exactly, and simultaneously underestimates each of
its shadows. The remaining probability is assigned to the empty family. -/
theorem simultaneous_shadows {n R : ℕ} (hn : 2*R ≤ n) (hR : 0 < R)
    (F : Fam) (hF : F ⊆ layer n R) (hi : Inter F) :
    ∃ p : ℕ → ℝ, (∀ j < R, 0 ≤ p j) ∧ (∑ j ∈ range R, p j) ≤ 1 ∧
      (∑ j ∈ range R, p j * (majority n R j).card) = F.card ∧
      ∀ k, 1 ≤ k → k ≤ R →
        (∑ j ∈ range R, p j * (shad n (R-k) (majority n R j)).card) ≤
        (shad n (R-k) F).card := by
  obtain ⟨G,hG,hcard,hI,hs,hsh⟩ := shift_family_all F hF hi
  obtain ⟨U,w,hgood,hw,h1,hsize,hlower⟩ := expected hn hG hs
  let f := flags (accepts n G)
  have pick (x : Config) : ∃ j : ℕ, ∃ t : ℝ,
      x ∈ U → j < R ∧ 0 ≤ t ∧ t ≤ 1 ∧ top n R (f x) = t * (majority n R j).card ∧
      ∀ k, 1 ≤ k → k ≤ R →
        t * (shad n (R-k) (majority n R j)).card ≤ lower n R k (f x) := by
    by_cases hx : x ∈ U
    · have hx' := Sync.sample (hgood x hx) (accepts n G) (fun _ _ h => accepts_mono h)
        (fun _ _ p q e => accepts_opp hG hI hs p q e)
      obtain ⟨j,hj,t,ht⟩ := sample_mix hn hR hx'
      exact ⟨j,t,fun _ => ⟨hj,ht⟩⟩
    · exact ⟨0,0,fun h => False.elim (hx h)⟩
  choose J t hm using pick
  have hj : ∀ x ∈ U, J x < R := fun x hx => (hm x hx).1
  let v := fun x => w x * t x
  let p := fun j => ∑ x ∈ U.filter (fun y => J y = j), v x
  refine ⟨p,?_,?_,?_,?_⟩
  · intro j _
    exact sum_nonneg fun x hx => mul_nonneg (hw x (mem_filter.mp hx).1)
      (hm x (mem_filter.mp hx).1).2.1
  · have he := collect hj v (fun _ => 1)
    simp only [mul_one] at he
    rw [show (∑ j ∈ range R,p j) = ∑ x ∈ U,v x from he,←h1]
    exact sum_le_sum fun x hx => mul_le_of_le_one_right (hw x hx) (hm x hx).2.2.1
  · rw [←hcard,←hsize]
    refine (collect hj v (fun j => (majority n R j).card)).trans ?_
    exact sum_congr rfl fun x hx => by
      change w x * t x * (majority n R (J x)).card = w x * top n R (f x)
      rw [mul_assoc,(hm x hx).2.2.2.1]
  · intro k hk hkr
    refine le_trans (le_of_eq (collect hj v
      (fun j => (shad n (R-k) (majority n R j)).card))) ?_
    refine le_trans ?_ ((hlower k hkr).trans (by exact_mod_cast hsh (R-k)))
    apply sum_le_sum
    intro x hx
    unfold v
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((hm x hx).2.2.2.2 k hk hkr) (hw x hx)

#print axioms Deep.simultaneous_shadows
end Deep
end
