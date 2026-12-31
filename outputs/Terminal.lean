/-
Goubko's Conjecture 3 (arXiv:1507.01733v2, p. 12), with an explicit
comparison family and a strict universal upper bound on the error.

The input is a tree indexed in breadth-first order with nonincreasing
degrees. No row or metric inequalities are assumed. Edges are indexed
by the child. The distance of two vertices is the sum over edges of
squared differences of the two path indicators, i.e. the number of
edges separating them. We use the Rayleigh supremum as the definition
of the top eigenvalue. The output compares an m-leaf input to a spider
with m arms of length two and 2m arms of length one.

This file does not assert the sharper fixed-leaf formula of the paper.
Top-level results are in TerminalDistance.BFS at the end of the file.
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

open Finset

namespace TerminalDistance

noncomputable def sharp : ℝ := (4+3*Real.sqrt 2)/8

noncomputable def testRatio (m : ℝ) : ℝ :=
  ((4+3*Real.sqrt 2)*m-3)/(8*m-8/3)

lemma sharp_eq : sharp*(sharp-1) = 1/32 := by
  unfold sharp
  nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

lemma sqrt_lo : (7:ℝ)/5 < Real.sqrt 2 := by
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]

lemma sqrt_hi : Real.sqrt 2 < (22:ℝ)/15 := by
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem ratio_pos {m : ℝ} (hm : 2 ≤ m) : 1 < testRatio m := by
  unfold testRatio
  apply (lt_div_iff₀ (show (0:ℝ) < 8*m-8/3 by linarith)).2
  nlinarith only [hm, mul_le_mul_of_nonneg_right sqrt_lo.le (show (0:ℝ) ≤ m by linarith)]

lemma ratio_gap {m : ℝ} (hm : 2 ≤ m) :
    (3*m-1)*(sharp-testRatio m) = (5-3*Real.sqrt 2)/8 := by
  have hpos : 0 < 8*m-8/3 := by linarith
  have he : testRatio m * (8*m-8/3) = (4+3*Real.sqrt 2)*m-3 := by
    exact div_mul_cancel₀ _ hpos.ne'
  unfold sharp
  linarith only [he]

theorem ratio_lt_sharp {m : ℝ} (hm : 2 ≤ m) :
    testRatio m < sharp := by
  have h := ratio_gap hm
  by_contra! h'
  have hh := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 3*m-1 by linarith)
      (sub_nonpos.mpr h')
  linarith only [h, hh, sqrt_hi]

lemma scalar_ratio {m : ℝ} (hm : 2 ≤ m) :
    (m-2)^2 < 32*(m-1)^2*(testRatio m * (testRatio m-1)) := by
  let s := testRatio m
  have g : (3*m-1)*(sharp-s) = (5-3*Real.sqrt 2)/8 := ratio_gap hm
  have h0 : 0 < 3*m-1 := by linarith
  have h1 : (3*m-1) * (1-32*(s*(s-1))) < 4 := by
    have sq : 0 ≤ (3*m-1)*(sharp-s)^2 := mul_nonneg h0.le (sq_nonneg _)
    have p := congrArg (fun x : ℝ => 24*Real.sqrt 2*x) g
    have d : (3*m-1)*(1-32*(s*(s-1))) =
        24*Real.sqrt 2*((3*m-1)*(sharp-s)) -32*((3*m-1)*(sharp-s)^2) := by
      have h := congrArg (fun x : ℝ => (3*m-1)*32*x) sharp_eq
      unfold sharp at h ⊢
      linarith only [h]
    rw [d]
    linarith only [p, sq, sqrt_hi, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have h2 : 4*(m-1)^2 < (2*m-3)*(3*m-1) := by nlinarith [sq_nonneg (m-2)]
  have h3 := mul_lt_mul_of_pos_right h1 (show 0 < (m-1)^2 by
    exact sq_pos_of_pos (by linarith))
  change (m-2)^2 < 32*(m-1)^2*(s*(s-1))
  apply lt_of_mul_lt_mul_left _ h0.le
  linarith only [h2, h3]

/-- If all leaf rows are in [h,h+m-2] and average R, V is their
    variance. The second inequality is the tree cut budget. -/
theorem variance_scalar {m R V h : ℝ} (hm : 2 ≤ m)
    (havg : h ≤ R)
    (hcut : m*R ≤ 2*(m-1)*(h-m+2))
    (hvar : V ≤ (R-h)*(h+m-2-R)) :
    32*(m-1)^2*V ≤ (m-2)^2*R^2 := by
  have h1 : 2*(m-1)*(m-2+(R-h)) ≤ (m-2)*R := by linarith only [hcut]
  have h2 : 0 ≤ 2*(m-1)*(m-2+(R-h)) := by
    apply mul_nonneg
    · linarith
    · linarith
  have h3 := pow_le_pow_left₀ h2 h1 2
  have h4 := mul_le_mul_of_nonneg_left hvar (show 0 ≤ 32*(m-1)^2 by positivity)
  have h5 := sq_nonneg ((m-1)*(m-2-3*(R-h)))
  linarith only [h3,h4,h5]

theorem variance_target {m R V h : ℝ} (hm : 2 ≤ m)
    (hR : 0 < R) (havg : h ≤ R)
    (hcut : m*R ≤ 2*(m-1)*(h-m+2))
    (hvar : V ≤ (R-h)*(h+m-2-R)) :
    V < (testRatio m*R)*(testRatio m*R-R) := by
  have h0 := variance_scalar hm havg hcut hvar
  have h1 := mul_lt_mul_of_pos_right (scalar_ratio hm) (sq_pos_of_pos hR)
  have h2 : 0 < 32*(m-1)^2 := mul_pos (by norm_num) (sq_pos_of_pos (by linarith))
  apply lt_of_mul_lt_mul_left _ h2.le
  linarith only [h0,h1]

end TerminalDistance

namespace TerminalDistance

/-- Index sets may be arbitrary finite subsets of the natural numbers. -/
def Quad (s : Finset ℕ) (D : ℕ → ℕ → ℝ) (x : ℕ → ℝ) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s, D i j * x i * x j

def Row (s : Finset ℕ) (D : ℕ → ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑ j ∈ s, D i j

def CND (s : Finset ℕ) (D : ℕ → ℕ → ℝ) : Prop :=
  ∀ x : ℕ → ℝ, (∑ i ∈ s, x i) = 0 → Quad s D x ≤ 0

def CutForm (E : Finset ℕ) (u : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ :=
  ∑ v ∈ E, (u v i - u v j)^2

lemma cut_symm (E : Finset ℕ) (u : ℕ → ℕ → ℝ) (i j : ℕ) :
    CutForm E u i j = CutForm E u j i := by
  unfold CutForm
  apply sum_congr rfl
  intro v _
  ring

theorem cuts_cnd (s E : Finset ℕ) (u : ℕ → ℕ → ℝ) : CND s (CutForm E u) := by
  intro x hx
  unfold Quad CutForm
  simp only [sum_mul]
  rw [show (∑ i ∈ s, ∑ j ∈ s, ∑ v ∈ E,
          (u v i - u v j)^2*x i*x j) =
      (∑ v ∈ E, ∑ i ∈ s, ∑ j ∈ s, (u v i-u v j)^2*x i*x j) from by
    rw [sum_comm (s := E) (t := s)]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]]
  apply sum_nonpos
  intro v _
  calc
    _ = ∑ i ∈ s, ∑ j ∈ s,
        ((u v i)^2*x i*x j + x i*((u v j)^2*x j) -
          (2*(u v i*x i))*(u v j*x j)) := by
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      ring
    _ = -2*(∑ i ∈ s, u v i*x i)^2 := by
      simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul, hx,
        mul_zero, zero_mul, zero_add]
      ring
    _ ≤ 0 := by nlinarith only [sq_nonneg (∑ i ∈ s, u v i*x i)]

lemma centered_bound {s : Finset ℕ} {D : ℕ → ℕ → ℝ}
    (hs : ∀ i j, D i j = D j i) (hc : CND s D)
    (x : ℕ → ℝ) (a : ℝ) (ha : (∑ i ∈ s, x i) = (s.card:ℝ)*a) :
    Quad s D x ≤ 2*a*(∑ i ∈ s, x i*Row s D i) - a^2*(∑ i ∈ s, Row s D i) := by
  have hz : (∑ i ∈ s, (x i-a)) = 0 := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ha, sub_self]
  have h0 := hc (fun i => x i-a) hz
  have eq : Quad s D (fun i => x i-a) =
      Quad s D x - a*(∑ i ∈ s, ∑ j ∈ s, x i * D i j) -
      a*(∑ i ∈ s, ∑ j ∈ s, x j * D j i) +
      a^2*(∑ i ∈ s, ∑ j ∈ s, D i j) := by
    unfold Quad
    simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [hs j i]
    ring
  rw [sum_comm (f := fun i j => x j * D j i)] at eq
  rw [eq] at h0
  unfold Row
  simp only [← mul_sum] at h0
  linarith only [h0]

theorem upper_variance (s : Finset ℕ) (r : ℕ → ℝ)
    {m R h : ℝ} (hm : (s.card:ℝ) = m)
    (hR : (∑ i ∈ s, r i) = m*R)
    (lo : ∀ i ∈ s, h ≤ r i) (hi : ∀ i ∈ s, r i ≤ h+m-2) :
    (∑ i ∈ s, (r i-R)^2) ≤ m*((R-h)*(h+m-2-R)) := by
  calc
    _ ≤ ∑ i ∈ s, ((2*h+m-2-2*R)*r i + (R^2-h*(h+m-2))) := by
      apply sum_le_sum
      intro i hi'
      nlinarith only [mul_nonneg (sub_nonneg.mpr (lo i hi'))
        (sub_nonneg.mpr (hi i hi'))]
    _ = _ := by
      rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, hm, hR]
      ring

lemma matrix_scalar (s : Finset ℕ) (r x : ℕ → ℝ) {m R a l : ℝ}
    (hm : (s.card:ℝ) = m) (hR : (∑ i ∈ s, r i) = m*R)
    (hx : (∑ i ∈ s, x i) = m*a) (hl : 0 < l)
    (hv : (∑ i ∈ s, (r i-R)^2) ≤ m*(l*(l-R))) :
    2*a*(∑ i ∈ s, x i*r i) - a^2*(∑ i ∈ s, r i) ≤
      l*(∑ i ∈ s, (x i)^2) := by
  have hs : (∑ i ∈ s, 2*l*a*(x i*r i)) ≤
      ∑ i ∈ s, (l^2*(x i)^2 + a^2*(r i-R)^2 + (2*a^2*l)*(r i-R) +
          a^2*l^2 - (2*a*l*(l-R))*x i) := by
    apply sum_le_sum
    intro i _
    nlinarith only [sq_nonneg (l*x i - a*(r i + l - R))]
  rw [← mul_sum, sum_sub_distrib, sum_add_distrib, sum_add_distrib,
      sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, sum_sub_distrib,
      sum_const, nsmul_eq_mul, sum_const, nsmul_eq_mul, ← mul_sum,
      hm, hR, hx] at hs
  rw [hR]
  apply le_of_mul_le_mul_left _ hl
  linarith only [hs,mul_le_mul_of_nonneg_left hv (sq_nonneg a)]

lemma smaller_parameter {R a V : ℝ} (hR : 0 < R) (ha : 0 < a) (hv : V < a*(a-R)) :
    ∃ l : ℝ, 0 < l ∧ l < a ∧ V < l*(l-R) := by
  let e := min (a/2) ((a*(a-R)-V)/(2*a))
  have he : 0 < e := lt_min (by linarith) (div_pos (sub_pos.mpr hv) (by linarith))
  have h1 : e ≤ a/2 := min_le_left _ _
  have h2 : e ≤ (a*(a-R)-V)/(2*a) := min_le_right _ _
  rw [le_div_iff₀ (by linarith : 0 < 2*a)] at h2
  refine ⟨a-e,by linarith,by linarith,?_⟩
  nlinarith only [h2, mul_pos he hR, sq_nonneg e]

theorem matrix_better (s : Finset ℕ) (D : ℕ → ℕ → ℝ)
    {m R h : ℝ} (hm' : (s.card:ℝ) = m) (hm : 2 ≤ m)
    (hs : ∀ i j, D i j = D j i) (hc : CND s D)
    (hR : (∑ i ∈ s, Row s D i) = m*R) (hpos : 0 < R)
    (lo : ∀ i ∈ s, h ≤ Row s D i) (hi : ∀ i ∈ s, Row s D i ≤ h+m-2)
    (hcut : m*R ≤ 2*(m-1)*(h-m+2)) :
    ∃ l : ℝ, l < testRatio m*R ∧ ∀ x, Quad s D x ≤ l*(∑ i ∈ s, (x i)^2) := by
  have mp : 0 < m := by linarith
  have havg : h ≤ R := by
    have he := sum_le_sum lo
    rw [sum_const, nsmul_eq_mul, hm', hR] at he
    exact le_of_mul_le_mul_left he mp
  have hh := variance_target hm hpos havg hcut
    (le_refl ((R-h)*(h+m-2-R)))
  obtain ⟨l,hp,hl,hv'⟩ := smaller_parameter hpos
    (mul_pos (by linarith [ratio_pos hm]) hpos) hh
  refine ⟨l,hl,?_⟩
  intro x
  have hv := (upper_variance s (Row s D) hm' hR lo hi).trans
    (mul_le_mul_of_nonneg_left hv'.le mp.le)
  let a := (∑ i ∈ s, x i)/m
  have ha : (∑ i ∈ s, x i) = m*a := by
    rw [mul_comm]
    exact (div_mul_cancel₀ _ mp.ne').symm
  have h := centered_bound hs hc x a (by rw [hm',ha])
  exact h.trans (matrix_scalar s (Row s D) x hm' hR ha hp hv)

theorem matrix_bound (s : Finset ℕ) (D : ℕ → ℕ → ℝ)
    {m R h : ℝ} (hm' : (s.card:ℝ) = m) (hm : 2 ≤ m)
    (hs : ∀ i j, D i j = D j i) (hc : CND s D)
    (hR : (∑ i ∈ s, Row s D i) = m*R) (hpos : 0 < R)
    (lo : ∀ i ∈ s, h ≤ Row s D i) (hi : ∀ i ∈ s, Row s D i ≤ h+m-2)
    (hcut : m*R ≤ 2*(m-1)*(h-m+2)) (x : ℕ → ℝ) :
    Quad s D x ≤ (testRatio m*R)*(∑ i ∈ s, (x i)^2) := by
  obtain ⟨l,hl,hb⟩ := matrix_better s D hm' hm hs hc hR hpos lo hi hcut
  exact (hb x).trans (mul_le_mul_of_nonneg_right hl.le (sum_nonneg (fun _ _ => sq_nonneg _)))

end TerminalDistance

namespace TerminalDistance

def children (n : ℕ) (p : ℕ → ℕ) (v : ℕ) : Finset ℕ :=
  (Ico 1 n).filter (fun w => p w = v)

/-- Breadth-first representation. The vertices are 0,...,n-1 and the
    leaves form [b,n). The last two assumptions are exactly nonincreasing
    degrees, with the root having one extra child at equal degree. -/
structure BFS where
  n : ℕ
  b : ℕ
  p : ℕ → ℕ
  hb : 0 < b
  many : b + 2 ≤ n
  earlier : ∀ i, 0 < i → i < n → p i < i
  ordered : ∀ i j, 0 < i → i ≤ j → j < n → p i ≤ p j
  internal : ∀ v, v < n → ((children n p v).Nonempty ↔ v < b)
  antitone : ∀ i j, i < j → j < n →
    (children n p j).card ≤ (children n p i).card
  rootDegree : ∀ i, 0 < i → i < n →
    (children n p i).card < (children n p 0).card

namespace BFS

variable (T : BFS)

def ch (i : ℕ) := children T.n T.p i
def leaves := Ico T.b T.n
def edges := Ico 1 T.n
noncomputable def m : ℝ := (T.leaves.card : ℝ)

lemma m_ge : 2 ≤ T.m := by
  have h := T.many
  have ht : 2 ≤ T.leaves.card := by
    rw [leaves,Nat.card_Ico]
    omega
  unfold m
  exact_mod_cast ht

lemma first : T.b ∈ T.leaves :=
  mem_Ico.mpr ⟨le_rfl, lt_of_lt_of_le (by omega : T.b < T.b+2) T.many⟩

lemma is_child {i j : ℕ} :
    j ∈ T.ch i ↔ 0 < j ∧ j < T.n ∧ T.p j = i := by
  simp only [ch,children,mem_filter,mem_Ico]
  omega

lemma child_after {i j : ℕ} (h : j ∈ T.ch i) :
    i < j ∧ j < T.n := by
  obtain ⟨a,b,c⟩ := T.is_child.mp h
  exact ⟨c ▸ T.earlier j a b,b⟩

lemma parent_internal {i : ℕ} (a : 0 < i) (b : i < T.n) : T.p i < T.b :=
  (T.internal (T.p i) (lt_trans (T.earlier i a b) b)).mp
    ⟨i,T.is_child.mpr ⟨a,b,rfl⟩⟩

/-- u v i counts appearances of v on the ancestral path from i to 0.
    It takes only values zero and one on vertices. -/
noncomputable def u (v i : ℕ) : ℝ :=
  if h : 0 < i ∧ i < T.n then
    u v (T.p i) + (if v = i then 1 else 0)
  else if v = i then 1 else 0
termination_by i
decreasing_by exact T.earlier i h.1 h.2

lemma up_zero (v : ℕ) : T.u v 0 = if v = 0 then 1 else 0 := by
  rw [u]
  simp

lemma up_step {i : ℕ} (a : 0 < i) (b : i < T.n) (v : ℕ) :
    T.u v i = T.u v (T.p i) + (if v=i then 1 else 0) := by
  rw [u, dite_eq_left (show 0 < i ∧ i < T.n from ⟨a,b⟩)]

lemma up_later {v i : ℕ} (a : i < v) (b : i < T.n) : T.u v i = 0 := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases hi : i = 0
    · subst i
      rw [T.up_zero, ite_eq_right (by omega)]
    · have h := T.earlier i (by omega) b
      rw [T.up_step (by omega) b, ih _ h (by omega) (by omega),
        ite_eq_right (by omega : v ≠ i), add_zero]

lemma up_self {i : ℕ} (b : i < T.n) : T.u i i = 1 := by
  by_cases hi : i = 0
  · subst i
    simp [T.up_zero]
  · have hp := T.earlier i (by omega) b
    rw [T.up_step (by omega) b, T.up_later hp (by omega), ite_eq_left rfl, zero_add]

lemma up_bit {i : ℕ} (b : i < T.n) (v : ℕ) : T.u v i = 0 ∨ T.u v i = 1 := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases hv : v = i
    · exact Or.inr (by rw [hv,T.up_self b])
    by_cases hi : i = 0
    · subst i
      exact Or.inl (by simp [T.up_zero,hv])
    · have h := T.earlier i (by omega) b
      rw [T.up_step (by omega) b,ite_eq_right hv,add_zero]
      exact ih _ h (by omega)

lemma up_root {i : ℕ} (b : i < T.n) : T.u 0 i = 1 := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases hi : i = 0
    · subst i
      exact T.up_self b
    · have h := T.earlier i (by omega) b
      rw [T.up_step (by omega) b,ite_eq_right (by omega : 0 ≠ i),add_zero]
      exact ih _ h (by omega)

lemma up_split (v : ℕ) {i : ℕ} (b : i < T.n) :
    T.u v i = (if v=i then 1 else 0) + ∑ w ∈ T.ch v, T.u w i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases hi : i = 0
    · subst i
      rw [T.up_zero, sum_eq_zero (fun w hw => T.up_later
        (T.is_child.mp hw).1 b), add_zero]
    have a : 0 < i := by omega
    have h := T.earlier i a b
    have c : (∑ w ∈ T.ch v, T.u w i) = (∑ w ∈ T.ch v, T.u w (T.p i)) +
        (if v = T.p i then 1 else 0) := by
      simp_rw [T.up_step a b]
      rw [sum_add_distrib, sum_ite_eq']
      simp [T.is_child, a, b, eq_comm]
    rw [T.up_step a b, c, ih _ h (by omega)]
    ring

noncomputable def mass (v : ℕ) := ∑ i ∈ T.leaves, T.u v i

lemma root_mass : T.mass 0 = T.m := by
  unfold mass m
  rw [sum_congr rfl (fun i (hi : i ∈ T.leaves) => T.up_root (mem_Ico.mp hi).2)]
  simp

lemma leaf_children {v : ℕ} (hv : v ∈ T.leaves) : T.ch v = ∅ := by
  obtain ⟨a,b⟩ := mem_Ico.mp hv
  by_contra hn
  have h' := (T.internal v b).mp (nonempty_of_ne_empty hn)
  omega

lemma leaf_up {v : ℕ} (hv : v ∈ T.leaves) {i : ℕ} (hi : i < T.n) :
    T.u v i = if v=i then 1 else 0 := by
  rw [T.up_split v hi, T.leaf_children hv, sum_empty, add_zero]

lemma leaf_mass {v : ℕ} (hv : v ∈ T.leaves) : T.mass v = 1 := by
  unfold mass
  rw [sum_congr rfl (fun i (hi : i ∈ T.leaves) => T.leaf_up hv (mem_Ico.mp hi).2),
    sum_ite_eq, ite_eq_left hv]

lemma internal_mass {v : ℕ} (h : v < T.b) :
    T.mass v = ∑ w ∈ T.ch v, T.mass w := by
  unfold mass
  rw [sum_comm (s := T.ch v)]
  apply sum_congr rfl
  intro i hi
  obtain ⟨a,b⟩ := mem_Ico.mp hi
  rw [T.up_split v b, ite_eq_right (by omega : v ≠ i), zero_add]

end BFS
end TerminalDistance

namespace TerminalDistance

lemma compare_blocks (f : ℕ → ℝ) (A B : Finset ℕ) (ha : A.Nonempty)
    (hab : B.card ≤ A.card) (hpos : ∀ i ∈ A, 0 ≤ f i)
    (hord : ∀ i ∈ A, ∀ j ∈ B, f j ≤ f i) :
    (∑ j ∈ B, f j) ≤ ∑ i ∈ A, f i := by
  have h0 : (∑ j ∈ B, ∑ _i ∈ A, f j) ≤ (∑ _j ∈ B, ∑ i ∈ A, f i) := by
    apply sum_le_sum
    intro j hj
    apply sum_le_sum
    intro i hi
    exact hord i hi j hj
  simp only [sum_const, nsmul_eq_mul, ← mul_sum] at h0
  have hp : (0:ℝ) < A.card := by exact_mod_cast card_pos.mpr ha
  exact le_of_mul_le_mul_left (h0.trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hab) (sum_nonneg hpos))) hp

namespace BFS
variable (T : BFS)

lemma nonempty {v : ℕ} (hv : v < T.b) : (T.ch v).Nonempty := by
  have ht := T.many
  exact (T.internal v (by omega)).mpr hv

lemma mass_nonneg (v : ℕ) : 0 ≤ T.mass v := by
  apply sum_nonneg
  intro i hi
  rcases T.up_bit (mem_Ico.mp hi).2 v with h | h <;> norm_num [h]

lemma mass_pos {v : ℕ} (hv : v < T.n) : 1 ≤ T.mass v := by
  suffices aux : ∀ l i : ℕ, i < T.n → T.n-i ≤ l → 1 ≤ T.mass i from
    aux (T.n-v) v hv le_rfl
  intro l
  induction l with
  | zero => intro i h h'; omega
  | succ l ih =>
    intro i hi h
    by_cases ht : i < T.b
    · obtain ⟨w,hw⟩ := T.nonempty ht
      obtain ⟨a,b⟩ := T.child_after hw
      rw [T.internal_mass ht]
      exact (ih w b (by omega)).trans (single_le_sum (fun j _ => T.mass_nonneg j) hw)
    · rw [T.leaf_mass (show i ∈ T.leaves from mem_Ico.mpr ⟨by omega,hi⟩)]

lemma children_order {i j a b : ℕ} (h : i < j) (ha : a ∈ T.ch i)
    (hb : b ∈ T.ch j) : a < b := by
  obtain ⟨_,ha',ea⟩ := T.is_child.mp ha
  obtain ⟨hb',_,eb⟩ := T.is_child.mp hb
  by_contra! h'
  have hh := T.ordered b a hb' h' ha'
  omega

lemma mass_order {a b : ℕ} (h : a < b) (hb : b < T.n) : T.mass b ≤ T.mass a := by
  suffices aux : ∀ l i j : ℕ, i < j → j < T.n → T.n-i ≤ l →
      T.mass j ≤ T.mass i from aux (T.n-a) a b h hb le_rfl
  intro l
  induction l with
  | zero => intro i j hi hj hx; omega
  | succ l ih =>
    intro i j hij hj hx
    by_cases ht : j < T.b
    · have hi := lt_trans hij ht
      rw [T.internal_mass ht,T.internal_mass hi]
      apply compare_blocks T.mass (T.ch i) (T.ch j) (T.nonempty hi)
        (T.antitone i j hij hj) (fun v _ => T.mass_nonneg v)
      intro a ha b hb
      have ha' := T.child_after ha
      exact ih a b (T.children_order hij ha hb) (T.child_after hb).2 (by omega)
    · rw [T.leaf_mass (show j ∈ T.leaves from mem_Ico.mpr ⟨by omega,hj⟩)]
      exact T.mass_pos (lt_trans hij hj)

lemma first_branch : 2*T.mass 1 ≤ T.m := by
  have hn := T.many
  have ht := T.hb
  have h1 : 1 < T.n := by omega
  have hp := T.earlier 1 (by omega) h1
  have hmem : 1 ∈ T.ch 0 := T.is_child.mpr ⟨by omega,h1,by omega⟩
  by_cases hi : 1 < T.b
  · have hc : (T.ch 1).card ≤ ((T.ch 0).erase 1).card := by
      rw [card_erase_of_mem hmem]
      have hk : (T.ch 1).card < (T.ch 0).card := T.rootDegree 1 (by omega) h1
      omega
    have non : ((T.ch 0).erase 1).Nonempty :=
      card_pos.mp (lt_of_lt_of_le (card_pos.mpr (T.nonempty hi)) hc)
    have h : (∑ v ∈ T.ch 1, T.mass v) ≤ ∑ w ∈ (T.ch 0).erase 1, T.mass w := by
      apply compare_blocks T.mass _ _ non hc (fun _ _ => T.mass_nonneg _)
      intro i ha j hb
      exact T.mass_order (T.children_order (by decide : 0 < 1)
        (mem_erase.mp ha).2 hb) (T.child_after hb).2
    rw [← T.internal_mass hi] at h
    have he := add_sum_erase (T.ch 0) T.mass hmem
    rw [← T.internal_mass ht,T.root_mass] at he
    linarith only [h,he]
  · rw [T.leaf_mass (show 1 ∈ T.leaves from mem_Ico.mpr ⟨by omega,h1⟩)]
    linarith [T.m_ge]

lemma half {i : ℕ} (hi : i ∈ T.edges) : 2*T.mass i ≤ T.m := by
  obtain ⟨a,b⟩ := mem_Ico.mp hi
  rcases eq_or_lt_of_le a with h|h
  · rw [← h]
    exact T.first_branch
  · linarith only [T.mass_order h b,T.first_branch]

noncomputable def D := CutForm T.edges T.u
noncomputable def r := Row T.leaves T.D

lemma distance_step {i : ℕ} (a : 0 < i) (b : i < T.n) (j : ℕ) :
    T.D i j = T.D (T.p i) j + (1-2*T.u i j) := by
  have hp := T.earlier i a b
  have hi : i ∈ T.edges := mem_Ico.mpr ⟨a,b⟩
  have single : (∑ v ∈ T.edges, if v=i then 1-2*T.u i j else 0) = 1-2*T.u i j := by
    rw [sum_ite_eq',ite_eq_left hi]
  unfold D CutForm
  conv_rhs => rhs; rw [← single]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro v _
  by_cases hv : v = i
  · subst v
    rw [T.up_self b,T.up_later hp (by omega),ite_eq_left rfl]
    ring
  · rw [T.up_step a b,ite_eq_right hv,ite_eq_right hv,add_zero,add_zero]

lemma row_step {i : ℕ} (a : 0 < i) (b : i < T.n) :
    T.r i = T.r (T.p i) + T.m - 2*T.mass i := by
  unfold r Row
  simp_rw [T.distance_step a b]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum,sum_const,nsmul_eq_mul]
  unfold mass m
  ring

lemma row_order {i j : ℕ} (h : i ≤ j) (b : j < T.n) : T.r i ≤ T.r j := by
  induction j using Nat.strong_induction_on generalizing i with
  | ind j ih =>
    rcases eq_or_lt_of_le h with h'|h'
    · rw [h']
    have a : 0 < j := by omega
    have hp := T.earlier j a b
    have hd := T.row_step a b
    by_cases hi : i = 0
    · subst i
      have hu := ih (T.p j) hp (Nat.zero_le _) (by omega)
      have ht := T.half (show j ∈ T.edges from mem_Ico.mpr ⟨a,b⟩)
      linarith only [hu,ht,hd]
    · have e : 0 < i := by omega
      have hq := T.ordered i j e h b
      have hu := ih (T.p j) hp hq (by omega)
      linarith only [T.row_step e (by omega),hd,hu,T.mass_order h' b]

lemma row_low (i : ℕ) (hi : i ∈ T.leaves) : T.r T.b ≤ T.r i := by
  obtain ⟨a,b⟩ := mem_Ico.mp hi
  exact T.row_order a b

lemma row_high (i : ℕ) (hi : i ∈ T.leaves) : T.r i ≤ T.r T.b + T.m-2 := by
  obtain ⟨a,b⟩ := mem_Ico.mp hi
  have hb := T.hb
  have ht := T.many
  have e : 0 < i := by omega
  have h := T.parent_internal e b
  have h1 := T.row_order (le_of_lt h) (by omega)
  rw [T.row_step e b,T.leaf_mass hi]
  linarith only [h1]

end BFS
end TerminalDistance

namespace TerminalDistance.BFS
variable (T : BFS)

/-- The number of leaves separated from i by the cut at v. -/
noncomputable def part (v i : ℕ) := ∑ j ∈ T.leaves, (T.u v i - T.u v j)^2

lemma r_parts (i : ℕ) : T.r i = ∑ v ∈ T.edges, T.part v i := by
  unfold r Row D CutForm part
  rw [sum_comm]

lemma part_value (v i : ℕ) (hi : i ∈ T.leaves) :
    T.part v i = T.mass v + T.u v i * (T.m - 2 * T.mass v) := by
  calc
    _ = ∑ j ∈ T.leaves, (T.u v j + T.u v i * (1 - 2*T.u v j)) := by
      apply sum_congr rfl
      intro j hj
      rcases T.up_bit (mem_Ico.mp hi).2 v with a|a <;>
        rcases T.up_bit (mem_Ico.mp hj).2 v with b|b <;> norm_num [a,b]
    _ = _ := by
      rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
      unfold mass m
      ring

lemma part_total (v : ℕ) :
    (∑ i ∈ T.leaves, T.part v i) = 2*T.mass v*(T.m-T.mass v) := by
  rw [sum_congr rfl (fun i (hi : i ∈ T.leaves) => T.part_value v i hi)]
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← sum_mul]
  unfold m mass
  ring

lemma first_edge : T.b ∈ T.edges := mem_Ico.mpr ⟨T.hb,(mem_Ico.mp T.first).2⟩

lemma first_part : T.part T.b T.b = T.m - 1 := by
  rw [T.part_value T.b T.b T.first,T.leaf_mass T.first,T.up_self (mem_Ico.mp T.first).2]
  ring

lemma first_pos : 0 < T.r T.b := by
  have h : T.part T.b T.b ≤ ∑ v ∈ T.edges, T.part v T.b :=
    single_le_sum (f := fun v => T.part v T.b)
      (fun v _ => by unfold part; exact sum_nonneg (fun _ _ => sq_nonneg _)) T.first_edge
  rw [← T.r_parts,T.first_part] at h
  linarith only [h,T.m_ge]

noncomputable def excess (v : ℕ) :=
  2*(T.m-1)*T.part v T.b - (∑ i ∈ T.leaves, T.part v i)

lemma excess_nonneg (v : ℕ) (hv : v ∈ T.edges) : 0 ≤ T.excess v := by
  have h1 := T.mass_pos (mem_Ico.mp hv).2
  have h2 : 1 ≤ T.m-T.mass v := by linarith only [T.half hv,T.m_ge]
  rw [excess,T.part_total,T.part_value v T.b T.first]
  rcases T.up_bit (mem_Ico.mp T.first).2 v with he|he
  · rw [he]
    nlinarith only [h1]
  · rw [he]
    nlinarith only [h2]

theorem tree_cut :
    (∑ i ∈ T.leaves, T.r i) ≤ 2*(T.m-1)*(T.r T.b-T.m+2) := by
  have h : T.excess T.b ≤ ∑ v ∈ T.edges, T.excess v :=
    single_le_sum T.excess_nonneg T.first_edge
  have h0 : T.excess T.b = 2*(T.m-1)*(T.m-2) := by
    rw [excess,T.first_part,T.part_total,T.leaf_mass T.first]
    ring
  have h1 : (∑ v ∈ T.edges, T.excess v) =
      2*(T.m-1)*T.r T.b - ∑ i ∈ T.leaves, T.r i := by
    unfold excess
    rw [sum_sub_distrib,← mul_sum,← T.r_parts,
      sum_comm (s := T.edges) (t := T.leaves)]
    simp_rw [← T.r_parts]
  linarith only [h,h0,h1]

noncomputable def avg := (∑ i ∈ T.leaves, T.r i)/T.m

lemma avg_eq : (∑ i ∈ T.leaves, T.r i) = T.m*T.avg := by
  have hh : 0 < T.m := by linarith only [T.m_ge]
  rw [mul_comm]
  exact (div_mul_cancel₀ _ hh.ne').symm

lemma avg_pos : 0 < T.avg := by
  have h := sum_le_sum T.row_low
  rw [sum_const,nsmul_eq_mul,T.avg_eq] at h
  change T.m*T.r T.b ≤ T.m*T.avg at h
  exact lt_of_lt_of_le T.first_pos (le_of_mul_le_mul_left h (by linarith [T.m_ge]))

/-- The main result for an arbitrary valid breadth-first degree list.
    The inequality is simultaneous over all real leaf vectors. -/
theorem terminal_bound (x : ℕ → ℝ) :
    Quad T.leaves T.D x ≤
      (testRatio T.m*T.avg)*(∑ i ∈ T.leaves, (x i)^2) := by
  apply matrix_bound T.leaves T.D (m := T.m) (R := T.avg) (h := T.r T.b)
    rfl T.m_ge (cut_symm T.edges T.u) (cuts_cnd T.leaves T.edges T.u)
    T.avg_eq T.avg_pos T.row_low T.row_high
  rw [← T.avg_eq]
  exact T.tree_cut

theorem terminal_strict (x : ℕ → ℝ) (hx : 0 < ∑ i ∈ T.leaves, (x i)^2) :
    Quad T.leaves T.D x < (sharp*T.avg)*(∑ i ∈ T.leaves, (x i)^2) := by
  exact lt_of_le_of_lt (T.terminal_bound x) (mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_right (ratio_lt_sharp T.m_ge) T.avg_pos) hx)

end TerminalDistance.BFS

namespace TerminalDistance

/-- The largest Rayleigh quotient, expressed by an unconditional supremum.
    Nonemptiness and bounds for both matrices are proved below. -/
def values (s : Finset ℕ) (D : ℕ → ℕ → ℝ) : Set ℝ :=
  {a | ∃ x : ℕ → ℝ, (0 < ∑ i ∈ s, (x i)^2) ∧
           a = Quad s D x / (∑ i ∈ s, (x i)^2)}

noncomputable def radius (s : Finset ℕ) (D : ℕ → ℕ → ℝ) :=
  sSup (values s D)

lemma ray_upper (s : Finset ℕ) (D : ℕ → ℕ → ℝ) (b : ℝ)
    (h : ∀ x, Quad s D x ≤ b * (∑ i ∈ s, (x i)^2)) :
    b ∈ upperBounds (values s D) := by
  rintro _ ⟨x,hx,rfl⟩
  exact (div_le_iff₀ hx).mpr (h x)

lemma avg_mem (s : Finset ℕ) (D : ℕ → ℕ → ℝ)
    (hcard : 0 < (s.card : ℝ)) :
    (∑ i ∈ s, Row s D i)/(s.card:ℝ) ∈ values s D := by
  refine ⟨fun _ => 1, ?_, ?_⟩
  · simpa using hcard
  · simp [Quad, Row]

namespace BFS
variable (T : BFS)

noncomputable def rho := radius T.leaves T.D

theorem rho_lower : T.avg ≤ T.rho := by
  have hh : 0 < T.m := by linarith [T.m_ge]
  exact le_csSup (s := values T.leaves T.D)
    ⟨_,ray_upper _ _ _ T.terminal_bound⟩ (avg_mem _ _ hh)

theorem rho_upper : T.rho < testRatio T.m*T.avg := by
  have hh : 0 < T.m := by linarith [T.m_ge]
  have cut : T.m*T.avg ≤ 2*(T.m-1)*(T.r T.b-T.m+2) := by
    rw [← T.avg_eq]
    exact T.tree_cut
  obtain ⟨l,hl,hb⟩ := matrix_better T.leaves T.D (m := T.m) (R := T.avg) (h := T.r T.b)
    rfl T.m_ge (cut_symm T.edges T.u) (cuts_cnd T.leaves T.edges T.u)
    T.avg_eq T.avg_pos T.row_low T.row_high cut
  exact lt_of_le_of_lt (csSup_le (s := values T.leaves T.D)
    ⟨_,avg_mem _ _ hh⟩ (ray_upper _ _ _ hb)) hl

lemma rho_pos : 0 < T.rho := lt_of_lt_of_le T.avg_pos T.rho_lower

noncomputable def error := 1 - T.avg/T.rho

theorem error_lt_sharp : T.error <
    (3*Real.sqrt 2-4)/(3*Real.sqrt 2+4) := by
  have h := lt_trans T.rho_upper
    (mul_lt_mul_of_pos_right (ratio_lt_sharp T.m_ge) T.avg_pos)
  have h0 : 0 < 3*Real.sqrt 2+4 := by linarith only [sqrt_lo]
  unfold error
  rw [lt_div_iff₀ h0, sub_mul, one_mul, sub_lt_comm, div_mul_eq_mul_div,
      lt_div_iff₀ T.rho_pos]
  unfold sharp at h
  linarith only [h]

end BFS

namespace Spider

/-- m long arms of length two followed by 2m short arms of length one. -/
def leaves (m : ℕ) := range (m+2*m)
def arm (m i : ℕ) : ℝ := if i < m then 2 else 1
def D (m i j : ℕ) : ℝ := if i=j then 0 else arm m i + arm m j
noncomputable def test (m i : ℕ) : ℝ := if i < m then Real.sqrt 2 else 1
noncomputable def avg (m : ℕ) := (∑ i ∈ leaves m, Row (leaves m) (D m) i) /
    ((leaves m).card : ℝ)
noncomputable def rho (m : ℕ) := radius (leaves m) (D m)
noncomputable def error (m : ℕ) := 1 - avg m / rho m

lemma num (m : ℕ) : ((leaves m).card : ℝ) = 3*m := by
  simp [leaves]
  ring

lemma grouped (m : ℕ) (f : ℕ → ℝ) {a b : ℝ}
    (ha : ∀ i, i < m → f i = a) (hb : ∀ i, m ≤ i → f i = b) :
    (∑ i ∈ leaves m, f i) = (m:ℝ)*a+2*m*b := by
  unfold leaves
  rw [sum_range_add, sum_congr rfl (fun i (hi : i ∈ range m) => ha i (mem_range.mp hi))]
  rw [sum_congr (s₁ := range (2*m)) rfl (fun i _ => hb (m+i) (by omega))]
  simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]

lemma arm_sum (m : ℕ) : (∑ i ∈ leaves m, arm m i) = 4*m := by
  have h := grouped m (arm m) (a := 2) (b := 1)
    (fun i hi => ite_eq_left hi) (fun i hi => ite_eq_right (not_lt.mpr hi))
  linarith only [h]

lemma expand (m : ℕ) (x : ℕ → ℝ) :
    Quad (leaves m) (D m) x =
      2*(∑ i ∈ leaves m, x i)*(∑ i ∈ leaves m, arm m i*x i)
        - 2*(∑ i ∈ leaves m, arm m i*(x i)^2) := by
  calc
    _ = ∑ i ∈ leaves m, ∑ j ∈ leaves m,
        ((arm m i*x i)*x j + x i*(arm m j*x j) -
          (if i=j then 2*(arm m i*(x i)^2) else 0)) := by
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      unfold D
      by_cases h : i=j
      · subst j
        rw [ite_eq_left rfl,ite_eq_left rfl]
        ring
      · rw [ite_eq_right h,ite_eq_right h]
        ring
    _ = _ := by
      simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,← sum_mul]
      have d : (∑ i ∈ leaves m, ∑ j ∈ leaves m,
          if i=j then 2*(arm m i*(x i)^2) else 0) =
          2*(∑ i ∈ leaves m, arm m i*(x i)^2) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro i hi
        rw [sum_ite_eq,ite_eq_left hi]
      rw [d]
      ring

lemma average {m : ℕ} (hm : 2 ≤ m) : avg m = 8*(m:ℝ)-8/3 := by
  have h : (2:ℝ) ≤ m := by exact_mod_cast hm
  have he := expand m (fun _ => 1)
  simp only [Quad,mul_one,one_pow,sum_const,nsmul_eq_mul,num,arm_sum] at he
  unfold avg Row
  rw [num,div_eq_iff (by linarith : (3:ℝ)*(m:ℝ) ≠ 0)]
  linarith only [he]

lemma test_norm (m : ℕ) :
    (∑ i ∈ leaves m, (test m i)^2) = 4*(m:ℝ) := by
  have h := grouped m (fun i => (test m i)^2) (a := 2) (b := 1)
    (fun i hi => by simp [test,hi,Real.sq_sqrt])
    (fun i hi => by simp [test,not_lt.mpr hi])
  linarith only [h]

lemma test_quad (m : ℕ) : Quad (leaves m) (D m) (test m) =
    ((4+3*Real.sqrt 2)*m-3)*(4*m) := by
  have h1 := grouped m (test m) (a := Real.sqrt 2) (b := 1)
    (fun i hi => by simp [test,hi]) (fun i hi => by simp [test,not_lt.mpr hi])
  have h2 := grouped m (fun i => arm m i*test m i) (a := 2*Real.sqrt 2) (b := 1)
    (fun i hi => by simp [test,arm,hi])
    (fun i hi => by simp [test,arm,not_lt.mpr hi])
  have h3 := grouped m (fun i => arm m i*(test m i)^2) (a := 4) (b := 1)
    (fun i hi => by norm_num [test,arm,hi,Real.sq_sqrt])
    (fun i hi => by simp [test,arm,not_lt.mpr hi])
  rw [expand,h1,h2,h3]
  have he := congrArg (fun x : ℝ => (m:ℝ)^2*x) (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2))
  linarith only [he]

end Spider
end TerminalDistance

namespace TerminalDistance

namespace Spider

lemma entry (m i j : ℕ) : 0 ≤ D m i j ∧ D m i j ≤ 4 := by
  unfold D arm
  split_ifs <;> norm_num

lemma bound (m : ℕ) (x : ℕ → ℝ) :
    Quad (leaves m) (D m) x ≤ 4*((leaves m).card:ℝ)*(∑ i ∈ leaves m, (x i)^2) := by
  calc
    _ ≤ ∑ i ∈ leaves m, ∑ j ∈ leaves m,
          (2*(x i)^2 + 2*(x j)^2) := by
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro j _
      obtain ⟨h0,h1⟩ := entry m i j
      have ha := mul_nonneg h0 (sq_nonneg (x i-x j))
      have hb := mul_nonneg (sub_nonneg.mpr h1) (add_nonneg (sq_nonneg (x i)) (sq_nonneg (x j)))
      linarith only [ha,hb]
    _ = _ := by
      simp only [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
      ring

lemma avg_pos {m : ℕ} (hm : 2 ≤ m) : 0 < avg m := by
  rw [average hm]
  have h : (2:ℝ) ≤ m := by exact_mod_cast hm
  linarith

theorem rho_lower {m : ℕ} (hm : 2 ≤ m) :
    testRatio (m:ℝ)*avg m ≤ rho m := by
  have h : (2:ℝ) ≤ m := by exact_mod_cast hm
  apply le_csSup (s := values (leaves m) (D m)) ⟨_,ray_upper _ _ _ (bound m)⟩
  refine ⟨test m, ?_, ?_⟩
  · rw [test_norm]
    linarith
  · rw [test_norm,test_quad,average hm]
    unfold testRatio
    rw [div_mul_cancel₀ _ (by linarith),mul_div_cancel_right₀ _ (by linarith)]

theorem rho_pos {m : ℕ} (hm : 2 ≤ m) : 0 < rho m := by
  have h : (2:ℝ) ≤ m := by exact_mod_cast hm
  exact lt_of_lt_of_le (mul_pos (by linarith [ratio_pos h]) (avg_pos hm)) (rho_lower hm)

end Spider

namespace BFS

/-- Direct comparison with a specified two-length spider. This proves
    the requested existence in Conjecture 3, with m long and 2m short
    arms whenever the input has m leaves. -/
theorem goubko_three_explicit (T : BFS) :
    T.error < Spider.error T.leaves.card := by
  have hm : 2 ≤ T.leaves.card := by
    have h := T.m_ge
    unfold m at h
    exact_mod_cast h
  have hs : testRatio T.m*Spider.avg T.leaves.card ≤ Spider.rho T.leaves.card :=
    Spider.rho_lower hm
  unfold error Spider.error
  apply sub_lt_sub_left
  rw [div_lt_div_iff₀ (Spider.rho_pos hm) T.rho_pos]
  have a := mul_lt_mul_of_pos_left T.rho_upper (Spider.avg_pos hm)
  have b := mul_le_mul_of_nonneg_left hs T.avg_pos.le
  linarith only [a,b]

/-- Both arm counts in this particular comparison family are positive. -/
theorem goubko_three (T : BFS) :
    ∃ a : ℕ, 0 < a ∧ 0 < 2*a ∧ T.error ≤ Spider.error a := by
  have h := card_pos.mpr (show T.leaves.Nonempty from ⟨T.b,T.first⟩)
  exact ⟨T.leaves.card,h,by omega,T.goubko_three_explicit.le⟩

end BFS

/- The tree with two vertices has both vertices as leaves. Unlike
    the other inputs it has no internal root for a BFS encoding. -/
namespace SingleEdge

def D (i j : ℕ) : ℝ := if i = j then 0 else 1

theorem radius_eq : radius (range 2) D = 1 := by
  have h : (1 : ℝ) ∈ values (range 2) D := by
    have h0 := avg_mem (range 2) D (by norm_num)
    norm_num [Row, D, sum_range_succ] at h0
    exact h0
  have hu : (1:ℝ) ∈ upperBounds (values (range 2) D) := by
    apply ray_upper
    intro x
    norm_num [Quad, D, sum_range_succ]
    nlinarith [sq_nonneg (x 0 - x 1)]
  exact le_antisymm (csSup_le ⟨1,h⟩ hu) (le_csSup ⟨1,hu⟩ h)

noncomputable def error := 1 -
    ((∑ i ∈ range 2, Row (range 2) D i)/2) / radius (range 2) D

theorem error_eq : error = 0 := by
  norm_num [error, radius_eq, Row, D, sum_range_succ]

theorem goubko_three_explicit : error < Spider.error 2 := by
  have h := Spider.rho_lower (m := 2) le_rfl
  have hl : 1 < testRatio (↑(2:ℕ)) := ratio_pos (by norm_num)
  have ha : Spider.avg 2 < Spider.rho 2 :=
    lt_of_lt_of_le (lt_mul_of_one_lt_left (Spider.avg_pos le_rfl) hl) h
  rw [error_eq, Spider.error, sub_pos, div_lt_one (Spider.rho_pos le_rfl)]
  exact ha

end SingleEdge

#print axioms TerminalDistance.SingleEdge.goubko_three_explicit
#print axioms TerminalDistance.BFS.terminal_bound
#print axioms TerminalDistance.BFS.error_lt_sharp
#print axioms TerminalDistance.BFS.goubko_three_explicit
#print axioms TerminalDistance.BFS.goubko_three
end TerminalDistance

