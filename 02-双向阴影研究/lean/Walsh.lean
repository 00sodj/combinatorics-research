import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Simultaneous coordinate allocation on the uniform Boolean cube.

For an increasing intersecting Boolean function f, there are nonnegative
real numbers c_i of sum 2 E f such that for every set T of coordinates,
  ∑_{i ∈ T} c_i ≤ 2 (E[f(S ∪ T)] - E[f(S)]).
The argument uses finite conditional averages, with no independence
assumption on the events obtained by applying f. No local imports.
Labels are 0,...,r-1 and S is a uniform subset.
-/

noncomputable section
open Finset
open scoped Classical
namespace UniformAllocation

abbrev Block := Finset ℕ
abbrev Test := Block → ℝ

def cube (r : ℕ) := (range r).powerset

def avg (r : ℕ) (g : Test) : ℝ := (∑ X ∈ cube r, g X) / (cube r).card

def patch (A X Y : Block) : Block := (X \ A) ∪ (Y ∩ A)

def project (r : ℕ) (A : Block) (g : Test) : Test :=
  fun X => avg r (fun Y => g (patch A X Y))

def energy (r : ℕ) (g : Test) (A : Block) : ℝ :=
  avg r (fun X => project r A g X * project r A g X)

variable {r : ℕ} {A B C X Y : Block} {f g : Test}

lemma in_cube : X ∈ cube r ↔ X ⊆ range r := mem_powerset

lemma cube_pos (r : ℕ) : 0 < ((cube r).card:ℝ) := by
  have h : (cube r).Nonempty := ⟨∅,in_cube.mpr (empty_subset _)⟩
  exact_mod_cast card_pos.mpr h

lemma avg_congr (h : ∀ X ∈ cube r, f X = g X) : avg r f = avg r g := by
  unfold avg
  rw [sum_congr rfl h]

lemma avg_le (h : ∀ X ∈ cube r, f X ≤ g X) : avg r f ≤ avg r g :=
  div_le_div_of_nonneg_right (sum_le_sum h) (cube_pos _).le

lemma avg_nn (h : ∀ X ∈ cube r, 0 ≤ f X) : 0 ≤ avg r f :=
  div_nonneg (sum_nonneg h) (cube_pos _).le

lemma avg_const (r : ℕ) (c : ℝ) : avg r (fun _ => c) = c := by
  unfold avg
  rw [sum_const,nsmul_eq_mul,mul_comm,mul_div_cancel_right₀ _ (cube_pos _).ne']

lemma avg_add (r : ℕ) (f g : Test) :
    avg r (fun X => f X + g X) = avg r f + avg r g := by
  unfold avg; rw [sum_add_distrib,add_div]

lemma avg_sub (r : ℕ) (f g : Test) :
    avg r (fun X => f X - g X) = avg r f - avg r g := by
  unfold avg; rw [sum_sub_distrib,sub_div]

lemma avg_mul_left (r : ℕ) (f : Test) (a : ℝ) :
    avg r (fun X => a * f X) = a * avg r f := by
  unfold avg; rw [←mul_sum,mul_div_assoc]

lemma avg_mul_right (r : ℕ) (f : Test) (a : ℝ) :
    avg r (fun X => f X * a) = avg r f * a := by
  unfold avg; rw [←sum_mul,div_mul_eq_mul_div]

lemma patch_mem (A : Block) (hx : X ∈ cube r) (hy : Y ∈ cube r) :
    patch A X Y ∈ cube r := by
  apply in_cube.mpr
  exact union_subset (Subset.trans sdiff_subset (in_cube.mp hx))
    (Subset.trans inter_subset_left (in_cube.mp hy))

lemma patch_twice (A X Y : Block) : patch A (patch A X Y) (patch A Y X) = X := by
  ext i
  by_cases h : i ∈ A <;> simp [patch,h]

lemma patch_join (A B X Y Z : Block) :
    patch B (patch A X Y) Z = patch (A ∪ B) X (patch B Y Z) := by
  ext i
  by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;> simp [patch,ha,hb]

/-- Exchange the A-coordinates of two independent uniform subsets. -/
lemma switch (r : ℕ) (A : Block) (G : Block → Block → ℝ) :
    avg r (fun X => avg r (fun Y => G (patch A X Y) (patch A Y X))) =
    avg r (fun X => avg r (fun Y => G X Y)) := by
  simp only [avg,div_eq_mul_inv,←sum_mul]
  rw [←sum_product',←sum_product']
  let σ := fun z : Block × Block => (patch A z.1 z.2,patch A z.2 z.1)
  have map : ∀ z ∈ cube r ×ˢ cube r, σ z ∈ cube r ×ˢ cube r := by
    intro z hz
    obtain ⟨hx,hy⟩ := mem_product.mp hz
    exact mem_product.mpr ⟨patch_mem A hx hy,patch_mem A hy hx⟩
  have inv : ∀ z, σ (σ z) = z := by
    rintro ⟨X,Y⟩
    simp only [σ,patch_twice]
  congr 2
  exact sum_bij' (fun z _ => σ z) (fun z _ => σ z) map map
    (fun z _ => inv z) (fun z _ => inv z) (fun _ _ => rfl)

lemma avg_project (r : ℕ) (A : Block) (g : Test) :
    avg r (project r A g) = avg r g := by
  have h := switch r A (fun X _ => g X)
  simp only [avg_const] at h
  exact h

lemma project_comp (r : ℕ) (A B : Block) (g : Test) :
    project r A (project r B g) = project r (A ∪ B) g := by
  funext X
  change avg r (fun Y => avg r (fun Z => g (patch B (patch A X Y) Z))) = _
  simp only [patch_join]
  exact avg_project r B (fun W => g (patch (A ∪ B) X W))

lemma adjoint (r : ℕ) (A : Block) (f g : Test) :
    avg r (fun X => project r A f X * g X) = avg r (fun X => f X * project r A g X) := by
  have h := switch r A (fun X Y => f X * g (patch A X Y))
  simp only [patch_twice,avg_mul_left,avg_mul_right] at h
  exact h

lemma product (r : ℕ) (A B : Block) (g : Test) :
    avg r (fun X => project r A g X * project r B g X) = energy r g (A ∪ B) := by
  unfold energy
  rw [adjoint,adjoint,project_comp,project_comp,union_idempotent]

lemma project_sub (r : ℕ) (A : Block) (f g : Test) :
    project r A (fun X => f X - g X) = fun X => project r A f X - project r A g X := by
  funext X
  exact avg_sub r _ _

lemma diff_energy (r : ℕ) (g : Test) (h : A ⊆ B) :
    avg r (fun X => (project r A g X - project r B g X)^2) =
    energy r g A - energy r g B := by
  have he (X : Block) :
      (project r A g X - project r B g X)^2 =
      project r A g X * project r A g X -
      2*(project r A g X * project r B g X) +
      project r B g X * project r B g X := by ring
  simp_rw [he]
  rw [avg_add,avg_sub,avg_mul_left,product,product,product,
    union_idempotent,union_idempotent,union_eq_right.mpr h]
  ring

lemma antitone (r : ℕ) (g : Test) (h : A ⊆ B) : energy r g B ≤ energy r g A := by
  apply sub_nonneg.mp
  rw [←diff_energy r g h]
  exact avg_nn fun _ _ => sq_nonneg _

lemma residual (r : ℕ) (g : Test) (A B : Block) :
    energy r (fun X => g X - project r B g X) A =
      energy r g A - energy r g (A ∪ B) := by
  rw [← diff_energy r g (show A ⊆ A ∪ B from subset_union_left)]
  unfold energy
  rw [project_sub,project_comp]
  simp only [pow_two]

/-- The energy lost by averaging over B can only decrease after more
coordinates have been averaged out. -/
theorem marginal (r : ℕ) (g : Test) (B : Block) (h : A ⊆ C) :
    energy r g C - energy r g (C ∪ B) ≤ energy r g A - energy r g (A ∪ B) := by
  rw [←residual,←residual]
  exact antitone _ _ h

/-- Charge each coordinate its drop of energy in the natural order. -/
def weight (r : ℕ) (g : Test) (i : ℕ) :=
  energy r g (range i) - energy r g (range (i+1))

lemma weight_nn (r : ℕ) (g : Test) (i : ℕ) : 0 ≤ weight r g i :=
  sub_nonneg.mpr (antitone r g (range_mono (Nat.le_succ i)))

lemma weight_total (r : ℕ) (g : Test) :
    (∑ i ∈ range r, weight r g i) = energy r g ∅ - energy r g (range r) := by
  have h (j : ℕ) : (∑ i ∈ range j, weight r g i) =
      energy r g ∅ - energy r g (range j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [sum_range_succ,ih,weight]
      ring
  exact h r

theorem weight_partial (g : Test) {T : Block} (ht : T ⊆ range r) :
    (∑ i ∈ T, weight r g i) ≤ energy r g ∅ - energy r g T := by
  suffices h : ∀ j, ∀ U ⊆ range j, (∑ i ∈ U, weight r g i) ≤
      energy r g ∅ - energy r g U from h r T ht
  intro j
  induction j with
  | zero =>
    intro U hu
    have he : U = ∅ := by simpa using hu
    simp [he]
  | succ j ih =>
    intro U hu
    by_cases hj : j ∈ U
    · have hu' : U.erase j ⊆ range j := by
        intro i hi
        obtain ⟨hne,hi⟩ := mem_erase.mp hi
        have h := mem_range.mp (hu hi)
        exact mem_range.mpr (by omega)
      have h := marginal r g {j} hu'
      rw [union_singleton,union_singleton,insert_erase hj,←range_add_one] at h
      have h' := ih _ hu'
      rw [← add_sum_erase _ _ hj,weight]
      linarith only [h,h']
    apply ih U
    intro i hi
    have h := mem_range.mp (hu hi)
    have hne : i ≠ j := fun h => hj (h ▸ hi)
    exact mem_range.mpr (by omega)

/-- Increasing and intersecting on the cube, including exclusion of an
accepted empty set. -/
def MonInt (r : ℕ) (f : Block → Prop) : Prop :=
  (∀ X Y : Block, X ⊆ Y → Y ⊆ range r → f X → f Y) ∧
  (∀ X Y : Block, X ⊆ range r → Y ⊆ range r → Disjoint X Y → f X → ¬ f Y)

def bit (f : Block → Prop) (X : Block) : ℝ := if f X then 1 else 0
def flip (r : ℕ) (g : Test) : Test := fun X => g (range r \ X)
def signed (r : ℕ) (f : Block → Prop) : Test :=
  fun X => bit f X - flip r (bit f) X
def forced (T : Block) (f : Block → Prop) : Test := fun X => bit f (X ∪ T)

variable {F : Block → Prop} {T : Block}

lemma flip_avg (r : ℕ) (g : Test) : avg r (flip r g) = avg r g := by
  unfold avg
  apply congrArg (fun x : ℝ => x / (cube r).card)
  let σ := fun X : Block => range r \ X
  have hm : ∀ X ∈ cube r, σ X ∈ cube r := fun _ _ => in_cube.mpr sdiff_subset
  have hi : ∀ X ∈ cube r, σ (σ X) = X := by
    intro X hx
    ext i
    have h : i ∈ X → i ∈ range r := fun h => in_cube.mp hx h
    simp only [σ,mem_sdiff]
    tauto
  exact sum_bij' (fun X _ => σ X) (fun X _ => σ X) hm hm hi hi (fun _ _ => rfl)

lemma project_empty (r : ℕ) (g : Test) : project r ∅ g = g := by
  funext X
  simp [project,patch,avg_const]

lemma project_full (g : Test) (hx : X ∈ cube r) : project r (range r) g X = avg r g := by
  apply avg_congr
  intro Y hy
  have h : patch (range r) X Y = Y := by
    ext i
    have h1 : i ∈ X → i ∈ range r := fun h => in_cube.mp hx h
    have h2 : i ∈ Y → i ∈ range r := fun h => in_cube.mp hy h
    simp only [patch,mem_union,mem_inter,mem_sdiff]
    tauto
  rw [h]

lemma disj (hF : MonInt r F) (hx : X ∈ cube r) : F X → ¬F (range r \ X) :=
  hF.2 X _ (in_cube.mp hx) sdiff_subset
    (disjoint_left.mpr (fun _ h h' => (mem_sdiff.mp h').2 h))

lemma bit_nn (F : Block → Prop) (X : Block) : 0 ≤ bit F X := by
  unfold bit; split <;> norm_num

lemma bit_mono (hF : MonInt r F) (h : X ⊆ Y) (hy : Y ⊆ range r) : bit F X ≤ bit F Y := by
  by_cases hx : F X
  · simp [bit,hx,hF.1 X Y h hy hx]
  simpa only [bit,ite_eq_right hx] using bit_nn F Y

lemma pair_le (hF : MonInt r F) (hx : X ∈ cube r) :
    bit F X + flip r (bit F) X ≤ 1 := by
  by_cases h : F X
  · simp [bit,flip,h,disj hF hx h]
  unfold flip bit
  rw [ite_eq_right h]
  split <;> norm_num

lemma energy_empty (hF : MonInt r F) :
    energy r (signed r F) ∅ = 2 * avg r (bit F) := by
  unfold energy
  rw [project_empty]
  have he : avg r (fun X => signed r F X * signed r F X) =
      avg r (fun X => bit F X + flip r (bit F) X) := by
    apply avg_congr
    intro X hx
    by_cases h : F X
    · simp [signed,bit,flip,h,disj hF hx h]
    by_cases h' : F (range r \ X) <;> norm_num [signed,flip,bit,h,h']
  rw [he,avg_add,flip_avg]
  ring

lemma energy_full (r : ℕ) (F : Block → Prop) :
    energy r (signed r F) (range r) = 0 := by
  unfold energy
  have hs : avg r (signed r F) = 0 := by
    unfold signed; rw [avg_sub,flip_avg,sub_self]
  rw [←avg_const r 0]
  apply avg_congr
  intro X hx
  rw [project_full _ hx,hs,zero_mul]

lemma point_ineq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b ≤ 1)
    {x y : ℝ} (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1)
    (hax : a ≤ x) (hby : b ≤ y) :
    2*(a+b)-(x+y) ≤ (a-b)*(a-b) := by
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
  · linarith [sq_nonneg (a-b)]
  · have h : a = 0 := by linarith
    subst a
    linarith [sq_nonneg (b-1)]
  · have h : b = 0 := by linarith
    subst b
    linarith [sq_nonneg (a-1)]
  linarith [sq_nonneg (a-b)]

lemma point (hF : MonInt r F) (ht : T ⊆ range r) (hx : X ∈ cube r) :
    2*(project r T (bit F) X + project r T (flip r (bit F)) X) -
    (forced T F X + flip r (forced T F) X) ≤
      project r T (signed r F) X * project r T (signed r F) X := by
  have ha : 0 ≤ project r T (bit F) X := avg_nn (fun _ _ => bit_nn _ _)
  have hb : 0 ≤ project r T (flip r (bit F)) X := avg_nn (fun _ _ => bit_nn _ _)
  have hab : project r T (bit F) X + project r T (flip r (bit F)) X ≤ 1 := by
    unfold project
    rw [←avg_add,← avg_const r 1]
    exact avg_le fun _ hy => pair_le hF (patch_mem T hx hy)
  have hax : project r T (bit F) X ≤ forced T F X := by
    rw [←avg_const r (forced T F X)]
    apply avg_le
    intro Y _
    apply bit_mono hF _ (union_subset (in_cube.mp hx) ht)
    intro i hi
    rcases mem_union.mp hi with h|h
    · exact mem_union.mpr (.inl (mem_sdiff.mp h).1)
    exact mem_union.mpr (.inr (mem_inter.mp h).2)
  have hby : project r T (flip r (bit F)) X ≤ flip r (forced T F) X := by
    rw [←avg_const r (flip r (forced T F) X)]
    apply avg_le
    intro Y _
    apply bit_mono hF _ (union_subset sdiff_subset ht)
    intro i hi
    obtain ⟨hr,hn⟩ := mem_sdiff.mp hi
    by_cases h : i ∈ T
    · exact mem_union.mpr (.inr h)
    exact mem_union.mpr (.inl (mem_sdiff.mpr ⟨hr,
      fun h' => hn (mem_union.mpr (.inl (mem_sdiff.mpr ⟨h',h⟩)))⟩))
  have hbit (Y : Block) : bit F Y = 0 ∨ bit F Y = 1 := by
    unfold bit
    split <;> simp
  unfold signed
  rw [project_sub]
  exact point_ineq ha hb hab (hbit _) (hbit _) hax hby

theorem gain_bound (hF : MonInt r F) (ht : T ⊆ range r) :
    energy r (signed r F) ∅ - energy r (signed r F) T ≤
      2 * (avg r (forced T F) - avg r (bit F)) := by
  have h := avg_le (fun _ hx => point hF ht hx)
  rw [avg_sub,avg_mul_left,avg_add,avg_add,avg_project,avg_project,flip_avg,flip_avg] at h
  rw [energy_empty hF]
  unfold energy
  linarith only [h]

/-- An explicit allocation for every increasing intersecting Boolean rule.
There is no lower bound on the number of coordinates. -/
theorem uniform_allocation (hF : MonInt r F) :
    ∃ c : ℕ → ℝ, (∀ i < r, 0 ≤ c i) ∧ (∑ i ∈ range r, c i) = 2 * avg r (bit F) ∧
      ∀ T ⊆ range r, (∑ i ∈ T, c i) ≤ 2 * (avg r (forced T F) - avg r (bit F)) := by
  refine ⟨weight r (signed r F),fun i _ => weight_nn ..,?_,?_⟩
  · rw [weight_total,energy_full,energy_empty hF,sub_zero]
  intro T ht
  exact le_trans (weight_partial _ ht) (gain_bound hF ht)

#print axioms marginal
#print axioms weight_partial
#print axioms gain_bound
#print axioms uniform_allocation

end UniformAllocation
