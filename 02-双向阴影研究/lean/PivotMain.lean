import PivotWitness

/-!
Public one-based statements. The ground set has labels 0,...,n-1. Prefix
lengths and template indices agree with the corresponding labels 1,...,n.
The endpoint range is 0 ≤ k ≤ d+m and 0 ≤ l ≤ m+e.
-/

noncomputable section
open Finset Deep
open scoped Classical
namespace Mixed.Pivot

variable {n d m e k l i j : ℕ} {F : Fam}

def selectFam (F : Fam) (g : Block → Prop) := F.filter g

lemma mem_selectFam {A : Block} {g : Block → Prop} :
    A ∈ selectFam F g ↔ A ∈ F ∧ g A := mem_filter

/-- Union of the prefix intersection and the suffix intersection.
All template indices in this definition are one-based. -/
def required (n d m j : ℕ) : Fam :=
  selectFam (layer n (d+m)) (fun A =>
    (∀ i, 1 ≤ i → i ≤ j → A ∈ template n d m i) ∨
    (∀ i, j ≤ i → i ≤ m → A ∈ template n d m i))

lemma required_mem {A : Block} : A ∈ required n d m j ↔ A ∈ layer n (d+m) ∧
    ((∀ i, 1 ≤ i → i ≤ j → A ∈ template n d m i) ∨
     (∀ i, j ≤ i → i ≤ m → A ∈ template n d m i)) := mem_selectFam

/-- The one-based binomial factor, used below with i ≥ 1. -/
def factor (d i k : ℕ) : ℝ :=
  ((d+2*i-1).choose (i+k) : ℝ) / ((d+2*i-1).choose i : ℝ)

def coefficient (d m e j k l : ℕ) : ℝ :=
  factor d (j-1) k * factor e (m-j) l

def Affine (n d m j k l : ℕ) (F : Fam) (c : ℝ) : Prop :=
  ((gamma n (d+m) k l (template n d m j)).card : ℝ) -
    (gamma n (d+m) k l F).card ≤ c * (((template n d m j).card : ℝ) - F.card)

lemma mem_template_iff {A : Block} (hA : A ∈ layer n (d+m)) (hi : 1 ≤ i) (him : i ≤ m) :
    A ∈ template n d m i ↔ i-1 ∈ obsSet d m 0 A := by
  rw [template_eq_lift n d him,mem_lift]
  exact ⟨fun h => h.2.2,fun h => ⟨hA,by omega,h⟩⟩

lemma required_eq (n d : ℕ) (hj : j < m) : required n d m (j+1) = core n d m j := by
  ext A
  rw [required_mem,core,mem_lift]
  apply and_congr_right
  intro hA
  constructor
  · rintro (h|h)
    · left
      intro z hz
      have h1 := mem_range.mp hz
      exact (mem_template_iff hA (show 1 ≤ z+1 by omega) (by omega)).mp
        (h (z+1) (by omega) (by omega))
    right
    intro z hz
    obtain ⟨h1,h2⟩ := mem_Ico.mp hz
    exact (mem_template_iff hA (show 1 ≤ z+1 by omega) (by omega)).mp
      (h (z+1) (by omega) (by omega))
  rintro (h|h)
  · left
    intro z hz hz'
    exact (mem_template_iff hA hz (by omega)).mpr (h (mem_range.mpr (by omega)))
  right
  intro z hz hz'
  exact (mem_template_iff hA (by omega) hz').mpr (h (mem_Ico.mpr ⟨by omega,by omega⟩))

lemma factor_eq (d k : ℕ) (hi : 0 < i) : factor d i k = V d (i-1) k := by
  unfold factor V ratio bin atTime
  rw [show d+2*(i-1)+1 = d+2*i-1 by omega,show i-1+1 = i by omega]

lemma coefficient_eq (d e k l : ℕ) (hj : 0 < j) (hm : j+1 < m) :
    coefficient d m e (j+1) k l = slope d m e j k l := by
  unfold coefficient slope
  rw [factor_eq d k (show 0 < j+1-1 by omega),factor_eq e l (show 0 < m-(j+1) by omega),
    show j+1-1-1 = j-1 by omega,show m-(j+1)-1 = m-1-j-1 by omega]

/-- Relative mixed-neighbourhood bound at every pivot, including endpoints. -/
theorem pivot_relative (hn : n = d + 2*m + e) (hj : 1 ≤ j) (hm : j ≤ m)
    (hF : F ⊆ layer n (d+m)) (ht : meets (d+1) F) (hcore : required n d m j ⊆ F)
    (hkr : k ≤ d+m) (hlr : l ≤ m+e) (hk : k = 0 ∨ d-1 ≤ k) (hl : l = 0 ∨ e-1 ≤ l) :
    F.card ≤ (template n d m j).card ∧
    F.card * (gamma n (d+m) k l (template n d m j)).card ≤
      (gamma n (d+m) k l F).card * (template n d m j).card := by
  cases j with
  | zero => omega
  | succ j =>
    rw [required_eq n d hm] at hcore
    have h := family_bound hn hm hF ht hcore hkr hlr (by unfold Allowed; omega)
      (by unfold Allowed; omega)
    exact ⟨h.1,h.2.2⟩

/-- Sharp affine domination at interior pivots. -/
theorem pivot_affine (hn : n = d + 2*m + e) (hj : 1 < j) (hm : j < m)
    (hF : F ⊆ layer n (d+m)) (ht : meets (d+1) F) (hcore : required n d m j ⊆ F)
    (hkr : k ≤ d+m) (hlr : l ≤ m+e) (hk : k = 0 ∨ d-1 ≤ k) (hl : l = 0 ∨ e-1 ≤ l) :
    Affine n d m j k l F (coefficient d m e j k l) := by
  cases j with
  | zero => omega
  | succ j =>
    have h : j < m := by omega
    rw [required_eq n d h] at hcore
    rw [coefficient_eq d e k l (by omega) hm]
    exact (family_bound hn h hF ht hcore hkr hlr (by unfold Allowed; omega)
      (by unfold Allowed; omega)).2.1

/-- The same lifted family attains the affine identity for every pair,
even when that pair lies outside the sufficient range of pivot_affine. -/
theorem pivot_witness (hn : n = d + 2*m + e) (hj : 1 < j) (hm : j < m) :
    ∃ F ⊆ layer n (d+m), meets (d+1) F ∧ required n d m j ⊆ F ∧
      F.card < (template n d m j).card ∧
      ∀ k ≤ d+m, ∀ l ≤ m+e,
      ((gamma n (d+m) k l (template n d m j)).card:ℝ) -
        (gamma n (d+m) k l F).card =
        coefficient d m e j k l * (((template n d m j).card:ℝ) - F.card) := by
  cases j with
  | zero => omega
  | succ j =>
    have hj' : 0 < j := by omega
    obtain ⟨G,hG,ht,hc,hlt,he⟩ := sharp_witness hn hj' hm
    rw [required_eq n d (show j < m by omega)]
    refine ⟨G,hG,ht,hc,hlt,?_⟩
    intro k hk l hl
    rw [coefficient_eq d e k l hj' hm]
    exact he k hk l hl

/-- Exact least admissible coefficient for fixed parameters and pivot. -/
theorem pivot_optimal (hn : n = d + 2*m + e) (hj : 1 < j) (hm : j < m)
    (hkr : k ≤ d+m) (hlr : l ≤ m+e) (hk : k = 0 ∨ d-1 ≤ k) (hl : l = 0 ∨ e-1 ≤ l)
    (c : ℝ) :
    (∀ F ⊆ layer n (d+m), meets (d+1) F → required n d m j ⊆ F →
      Affine n d m j k l F c) ↔ coefficient d m e j k l ≤ c := by
  constructor
  · intro hall
    obtain ⟨G,hG,ht,hcore,hlt,he⟩ := pivot_witness hn hj hm
    have h := hall G hG ht hcore
    unfold Affine at h
    rw [he k hkr l hlr] at h
    exact le_of_mul_le_mul_right h (sub_pos.mpr (by exact_mod_cast hlt))
  intro hc G hG ht hcore
  have h := pivot_affine hn hj hm hG ht hcore hkr hlr hk hl
  have hle := (pivot_relative hn (by omega) hm.le hG ht hcore hkr hlr hk hl).1
  exact le_trans h (mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr (by exact_mod_cast hle)))

#print axioms pivot_relative
#print axioms pivot_affine
#print axioms pivot_witness
#print axioms pivot_optimal
end Mixed.Pivot
