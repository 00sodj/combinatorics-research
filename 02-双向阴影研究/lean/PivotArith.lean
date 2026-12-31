import MixedReduction

/-! Elementary comparisons of the binomial ratios for a pivot.
Signs are numbered from zero. The external parameter j is introduced later. -/

noncomputable section
open Finset Deep
open scoped Classical
namespace Mixed.Pivot

def atTime (d i : ℕ) := d+2*i+1

def bin (n a : ℕ) : ℝ := (n.choose a : ℝ)
def ratio (n a k : ℕ) : ℝ := bin n (a+k) / bin n a
def V (d i k : ℕ) : ℝ := ratio (atTime d i) (i+1) k
def U (d i k : ℕ) : ℝ := ratio (atTime d i) i k
def Allowed (d k : ℕ) : Prop := k = 0 ∨ d ≤ k+1

variable {n a b d i j k : ℕ}

lemma bin_pos (ha : a ≤ n) : 0 < bin n a := by
  unfold bin
  exact_mod_cast Nat.choose_pos ha

lemma bin_nn (n a : ℕ) : 0 ≤ bin n a := by unfold bin; positivity
lemma ratio_nn (n a k : ℕ) : 0 ≤ ratio n a k := div_nonneg (bin_nn ..) (bin_nn ..)
lemma V_nn (d i k : ℕ) : 0 ≤ V d i k := ratio_nn .. 
lemma U_nn (d i k : ℕ) : 0 ≤ U d i k := ratio_nn ..

lemma ratio_zero (ha : a ≤ n) : ratio n a 0 = 1 :=
  div_self (bin_pos ha).ne'

lemma ratio_mul (ha : a ≤ n) (k : ℕ) :
    ratio n a k * bin n a = bin n (a+k) := div_mul_cancel₀ _ (bin_pos ha).ne'

lemma bin_step (n a : ℕ) :
    bin n (a+1)*((a:ℝ)+1) = bin n a * ((n-a:ℕ):ℝ) := by
  unfold bin
  exact_mod_cast Nat.choose_succ_right_eq n a

lemma ratio_step (ha : a+1 ≤ n) (k : ℕ) : ratio n (a+1) k ≤ ratio n a k := by
  unfold ratio
  apply (div_le_div_iff₀ (bin_pos ha) (bin_pos (by omega : a ≤ n))).mpr
  rw [show a+1+k = a+k+1 by omega]
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < ((a+k:ℕ):ℝ)+1)
  calc
    _ = bin n a * (bin n (a+k) * ((n-(a+k):ℕ):ℝ)) := by
      rw [← bin_step]
      ring
    _ ≤ bin n a * (bin n (a+k) * ((n-a:ℕ):ℝ)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : n-(a+k) ≤ n-a))
          (bin_nn ..)) (bin_nn ..)
    _ = bin n (a+k) * bin n (a+1) * ((a:ℝ)+1) := by
      rw [mul_assoc (bin n (a+k)) (bin n (a+1)), bin_step]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) k])
      (mul_nonneg (bin_nn ..) (bin_nn ..))

theorem ratio_antitone (hab : a ≤ b) (hb : b ≤ n) (k : ℕ) : ratio n b k ≤ ratio n a k := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih => exact le_trans (ratio_step hb k) (ih (by omega))

lemma V_le_U (d i k : ℕ) : V d i k ≤ U d i k :=
  ratio_step (by unfold atTime; omega) k

lemma V_self (d i : ℕ) : V d i d ≤ 1 := by
  have ht : i+1 ≤ atTime d i := by unfold atTime; omega
  have he : bin (atTime d i) (i+1+d) = bin (atTime d i) i := by
    unfold bin
    rw [Nat.choose_symm_of_eq_add (show atTime d i = (i+1+d)+i by unfold atTime; omega)]
  unfold V ratio
  rw [he]
  apply (div_le_one (bin_pos ht)).mpr
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (i:ℝ)+1)
  rw [bin_step]
  refine mul_le_mul_of_nonneg_left ?_ (bin_nn ..)
  exact_mod_cast (by unfold atTime; omega : i+1 ≤ atTime d i-i)

lemma bin_jump (ha : a ≤ n) :
    bin (n+2) (a+1)*(((a:ℝ)+1)*(n+1-(a:ℝ))) = bin n a * (((n:ℝ)+1)*(n+2)) := by
  have h1 : bin (n+2) (a+1)*((a:ℝ)+1) = ((n:ℝ)+1+1) * bin (n+1) a := by
    unfold bin
    exact_mod_cast (Nat.add_one_mul_choose_eq (n+1) a).symm
  have h2 : bin (n+1) a*((n:ℝ)+1-a) = bin n a*((n:ℝ)+1) := by
    rw [← Nat.cast_add_one, ← Nat.cast_sub (show a ≤ n+1 by omega)]
    unfold bin
    exact_mod_cast (Nat.choose_mul_succ_eq n a).symm
  rw [←mul_assoc,h1,mul_assoc,h2]
  ring

lemma V_step (hk : Allowed d k) (i : ℕ) : V d i k ≤ V d (i+1) k := by
  let n := atTime d i
  let a := i+1
  have hn : atTime d (i+1) = n+2 := by unfold n atTime; omega
  have ha : a ≤ n := by unfold n a atTime; omega
  unfold V
  rw [hn]
  change ratio n a k ≤ ratio (n+2) (a+1) k
  by_cases h : n < a+k
  · refine le_trans (le_of_eq ?_) (ratio_nn ..)
    simp [ratio,bin,Nat.choose_eq_zero_of_lt h]
  have hak : a+k ≤ n := by omega
  have hcomp : (((a+k:ℕ):ℝ)+1)*((n:ℝ)+1-((a+k:ℕ):ℝ)) ≤
      ((a:ℝ)+1)*((n:ℝ)+1-a) := by
    rcases hk with he | hd
    · simp [he]
    have hp : 0 ≤ (k:ℝ) * ((k:ℝ)+1-d) :=
      mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (by exact_mod_cast hd))
    unfold n a atTime
    push_cast
    linarith only [hp]
  have hpos : 0 < ((a:ℝ)+1)*((n:ℝ)+1-a) := by
    have : (a:ℝ) ≤ n := by exact_mod_cast ha
    exact mul_pos (by positivity) (by linarith)
  unfold ratio
  apply (div_le_div_iff₀ (bin_pos ha) (bin_pos (by omega : a+1 ≤ n+2))).mpr
  rw [show a+1+k = a+k+1 by omega]
  apply le_of_mul_le_mul_right _ hpos
  rw [mul_assoc,bin_jump ha]
  calc
    _ = bin (n+2) (a+k+1) * bin n a *
      ((((a+k:ℕ):ℝ)+1)*((n:ℝ)+1-((a+k:ℕ):ℝ))) := by
      rw [mul_comm (bin (n+2) (a+k+1)),mul_assoc (bin n a),bin_jump hak]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hcomp (mul_nonneg (bin_nn ..) (bin_nn ..))

theorem V_mono (hk : Allowed d k) (h : i ≤ j) : V d i k ≤ V d j k := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact le_trans ih (V_step hk j)

#print axioms V_mono
#print axioms ratio_antitone
#print axioms V_self
end Mixed.Pivot
