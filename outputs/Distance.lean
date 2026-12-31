/-
An exact matrix certificate against the proposed ordinary 6% bound.
There is a centre 0. Vertices 1..60 lie on four arms of length 15
and 61..124 on four arms of length 16. Order within each arm is by
distance from the centre. The formula below is the tree metric.
No external computation or native_decide is used in the proof.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Finset

namespace OrdinaryDistance

def arm (i : ℕ) : ℕ :=
  if i = 0 then 8 else if i ≤ 60 then (i-1)/15 else 4+(i-61)/16

def depth (i : ℕ) : ℕ :=
  if i = 0 then 0 else if i ≤ 60 then 1+(i-1)%15 else 1+(i-61)%16

def distance (i j : ℕ) : ℕ :=
  if arm i = arm j then (depth i-depth j)+(depth j-depth i)
  else depth i+depth j

def testVec (i : ℕ) : ℕ :=
  1100 + (if i ≤ 60 then 85 else 83)*depth i + (depth i)^2

/-- A recursion on natural numbers, with an elementary bridge to finite sums. -/
def sumNat (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 => sumNat f m + f m

theorem cast_sumNat (f : ℕ → ℕ) (n : ℕ) :
    (sumNat f n : ℝ) = ∑ i ∈ range n, (f i : ℝ) := by
  induction n with
  | zero => simp [sumNat]
  | succ n ih => rw [sumNat, Nat.cast_add, ih, sum_range_succ]

def U : ℕ := sumNat (fun i => sumNat (distance i) 125) 125
def N : ℕ := sumNat (fun i => (testVec i)^2) 125
def Q : ℕ := sumNat (fun i => sumNat
    (fun j => testVec i * distance i j * testVec j) 125) 125

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

theorem check_N : N = 465242960 := by decide +kernel
theorem check_U : U = 234112 := by decide +kernel
theorem check_Q : Q = 926981416192 := by decide +kernel

def D (i j : ℕ) : ℝ := distance i j
def f (i : ℕ) : ℝ := testVec i

def total (d : ℕ → ℕ → ℝ) (n : ℕ) :=
  ∑ i ∈ range n, ∑ j ∈ range n, d i j

def normSq (x : ℕ → ℝ) (n : ℕ) := ∑ i ∈ range n, (x i)^2

def quad (d : ℕ → ℕ → ℝ) (x : ℕ → ℝ) (n : ℕ) :=
  ∑ i ∈ range n, ∑ j ∈ range n, x i * d i j * x j

theorem total_125 : total D 125 = 234112 := by
  have h := congrArg Nat.cast (α := ℕ) (β := ℝ) check_U
  simpa only [U, cast_sumNat, total, D, Nat.cast_ofNat] using h

theorem norm_125 : normSq f 125 = 465242960 := by
  have h := congrArg Nat.cast (α := ℕ) (β := ℝ) check_N
  simpa only [N, cast_sumNat, normSq, f, Nat.cast_pow, Nat.cast_ofNat] using h

theorem quad_125 : quad D f 125 = 926981416192 := by
  have h := congrArg Nat.cast (α := ℕ) (β := ℝ) check_Q
  simpa only [Q, cast_sumNat, quad, f, D, Nat.cast_mul, Nat.cast_ofNat] using h

/-- The proposed six-percent estimate in quadratic-form language. -/
def SixPercent (d : ℕ → ℕ → ℝ) (n : ℕ) : Prop :=
  ∀ x : ℕ → ℝ, 47*(n:ℝ)*quad d x n ≤ 50*total d n*normSq x n

theorem exact_gap :
    47*125*quad D f 125 - 50*total D 125*normSq f 125 = 67827552000 := by
  rw [quad_125, total_125, norm_125]
  norm_num

theorem refutation : ¬SixPercent D 125 := by
  intro h
  have hx := h f
  norm_num only [Nat.cast_ofNat] at hx
  linarith [exact_gap]

/-- Every positive upper bound on the Rayleigh quotient of this matrix,
    and in particular its spectral radius, gives error above 6 percent. -/
theorem error_above_six (ρ : ℝ) (hρ : 0 < ρ)
    (h : ∀ x, quad D x 125 ≤ ρ * normSq x 125) :
    (3:ℝ)/50 < 1 - total D 125/(125*ρ) := by
  have hv := h f
  rw [quad_125, norm_125] at hv
  rw [total_125, lt_sub_comm, div_lt_iff₀ (by positivity : (0:ℝ) < 125*ρ)]
  linarith

#print axioms OrdinaryDistance.exact_gap
#print axioms OrdinaryDistance.refutation
#print axioms OrdinaryDistance.error_above_six

end OrdinaryDistance

