import BalanceHardCore

/-! The exact gain in available vertices after sorting one parity by intersection
and union. Both marginal laws on the chosen parity can be arbitrary. -/

noncomputable section
open Finset
open scoped Classical
namespace Balance

variable {n m : ℕ}
def meet (z : Bits n × Bits n) : Bits n := mix (fun _ => true) z
def join (z : Bits n × Bits n) : Bits n := mix (fun _ => false) z

def Vacant (N : Fin n → Prop) (x : Bits n) : Prop :=
  ∀ j, N j → x j = false

def value (P : Prop) : ℝ := if P then 1 else 0

def Gain (N : Fin n → Prop) (z : Bits n × Bits n) : Prop :=
  ¬Vacant N z.1 ∧ ¬Vacant N z.2 ∧ Vacant N (meet z)

lemma vacant_join (N : Fin n → Prop) (z : Bits n × Bits n) :
    Vacant N (join z) ↔ Vacant N z.1 ∧ Vacant N z.2 := by
  simp [Vacant, join, mix, choose, forall_and]

lemma vacant_meet (N : Fin n → Prop) (z : Bits n × Bits n)
    (h : Vacant N z.1 ∨ Vacant N z.2) : Vacant N (meet z) := by
  intro j hj
  rcases h with h | h <;> simp [meet, mix, choose, h j hj]

/-- The increment is exactly one when both inputs hit the neighbourhood and
their intersection misses it, and zero in every other case. -/
theorem point_gain (N : Fin n → Prop) (z : Bits n × Bits n) :
    value (Vacant N (meet z)) + value (Vacant N (join z)) =
      value (Vacant N z.1) + value (Vacant N z.2) + value (Gain N z) := by
  by_cases h₁ : Vacant N z.1
  · have he := vacant_meet N z (Or.inl h₁)
    simp [Gain, value, vacant_join, he, h₁]
  by_cases h₂ : Vacant N z.2
  · have he := vacant_meet N z (Or.inr h₂)
    simp [Gain, value, vacant_join, he, h₁, h₂]
  simp [Gain, value, vacant_join, h₁, h₂]

def available (E : Fin m → Fin n → Prop) (x : Bits n) : ℝ :=
  ∑ i, value (Vacant (E i) x)

def gain (E : Fin m → Fin n → Prop) (z : Bits n × Bits n) : ℝ :=
  ∑ i, value (Gain (E i) z)

theorem availability_gain (E : Fin m → Fin n → Prop) (z : Bits n × Bits n) :
    available E (meet z) + available E (join z) =
      available E z.1 + available E z.2 + gain E z := by
  simp only [available, gain, ← sum_add_distrib, point_gain]

theorem mean_gain (E : Fin m → Fin n → Prop) (u v : Law (Bits n)) :
    ((ordered n u v).map meet).avg (available E) +
      ((ordered n u v).map join).avg (available E) =
        u.avg (available E) + v.avg (available E) + (ordered n u v).avg (gain E) := by
  have h (w : Law (Bits n × Bits n)) :
      (w.map meet).avg (available E) + (w.map join).avg (available E) =
      (w.map Prod.fst).avg (available E) + (w.map Prod.snd).avg (available E) +
        w.avg (gain E) := by
    simp only [Law.avg_map, ← Law.avg_add, availability_gain]
  have he := h (ordered n u v)
  rw [(ordered_properties u v).1, (ordered_properties u v).2.1] at he
  exact he

def score (E : Fin m → Fin n → Prop) (t L : ℝ) (x : Bits n) : ℝ :=
  t * count x + L * available E x

/-- The gain is paid for by the two input divergences from the one-parity law.
Here t is log activity and L is log(1 + activity). -/
theorem gain_bound {E : Fin m → Fin n → Prop} {t L C : ℝ} {μ : Law (Bits n)}
    (hm : μ.Gibbs (fun _ => True) (score E t L) C) (u v : Law (Bits n)) :
    L * (ordered n u v).avg (gain E) ≤ u.div μ + v.div μ := by
  have hd (w : Law (Bits n)) :
      w.div μ + (free w t + L * w.avg (available E)) = C := by
    have h := Law.gibbs_div (w := w) hm (fun _ _ => trivial)
    unfold score at h
    rw [Law.avg_add, Law.avg_smul, Law.avg_smul] at h
    rw [free, add_assoc w.entropy]
    exact h
  have hp (w : Law (Bits n)) : 0 ≤ w.div μ :=
    Law.div_nonneg hm (fun _ _ => trivial)
  let a := (ordered n u v).map meet
  let b := (ordered n u v).map join
  have hf : free u t + free v t ≤ free a t + free b t := free_sort u v (fun _ => true) t
  have hg : a.avg (available E) + b.avg (available E) =
      u.avg (available E) + v.avg (available E) + (ordered n u v).avg (gain E) :=
    mean_gain E u v
  linarith only [hd u, hd v, hd a, hd b, hp a, hp b, hf, congrArg (L * ·) hg]

#print axioms Balance.point_gain
#print axioms Balance.availability_gain
#print axioms Balance.mean_gain
#print axioms Balance.gain_bound

end Balance
