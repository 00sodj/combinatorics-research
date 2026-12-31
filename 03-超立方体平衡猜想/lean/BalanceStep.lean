import BalanceLaw

/-! One adapted step of the common-uniform coupling. -/
noncomputable section
open Finset
open scoped Classical
namespace Balance

variable {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]

lemma bit_total (u : Law Bool) : u.mass true + u.mass false = 1 := by
  simpa only [Fintype.sum_bool] using u.total

lemma bit_ext {u v : Law Bool} (h : u.mass true = v.mass true) : u = v := by
  ext b
  cases b
  · linarith [bit_total u, bit_total v]
  exact h

/-- The four probabilities of simultaneously thresholding a common uniform.
The probability of two ones is the smaller of the two thresholds. -/
def common (u v : Law Bool) : Law (Bool × Bool) where
  mass z :=
    let m := min (u.mass true) (v.mass true)
    if z.1 then (if z.2 then m else u.mass true - m)
    else (if z.2 then v.mass true - m else 1 - u.mass true - v.mass true + m)
  nonneg := by
    rintro ⟨x,y⟩
    cases x <;> cases y <;> simp only [Bool.false_eq_true, ite_false, ite_true]
    · rcases le_total (u.mass true) (v.mass true) with h | h
      · rw [min_eq_left h]
        linarith [bit_total v, v.nonneg false]
      rw [min_eq_right h]
      linarith [bit_total u, u.nonneg false]
    · exact sub_nonneg.mpr (min_le_right _ _)
    · exact sub_nonneg.mpr (min_le_left _ _)
    exact le_min (u.nonneg true) (v.nonneg true)
  total := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, Bool.false_eq_true, ite_false, ite_true]
    ring

def choose (o : Bool) (z : Bool × Bool) : Bool :=
  if o then z.1 && z.2 else z.1 || z.2

lemma common_fst (u v : Law Bool) : (common u v).map Prod.fst = u := by
  apply bit_ext
  simp [Law.map, common, Fintype.sum_prod_type]

lemma common_snd (u v : Law Bool) : (common u v).map Prod.snd = v := by
  apply bit_ext
  simp [Law.map, common, Fintype.sum_prod_type]

lemma choose_min (u v : Law Bool) :
    ((common u v).map (choose true)).mass true = min (u.mass true) (v.mass true) := by
  simp [Law.map, common, choose, Fintype.sum_prod_type]

lemma choose_max (u v : Law Bool) :
    ((common u v).map (choose false)).mass true = max (u.mass true) (v.mass true) := by
  simp [Law.map, common, choose, Fintype.sum_prod_type]
  linarith [min_add_max (u.mass true) (v.mass true)]

lemma common_entropy (u v : Law Bool) (o : Bool) :
    ((common u v).map (choose o)).entropy + ((common u v).map (choose (!o))).entropy =
      u.entropy + v.entropy := by
  have h := choose_min u v
  have h' := choose_max u v
  rcases le_total (u.mass true) (v.mass true) with he | he
  · rw [min_eq_left he] at h
    rw [max_eq_right he] at h'
    cases o <;> simp only [Bool.not_true, Bool.not_false, bit_ext h, bit_ext h', add_comm]
  rw [min_eq_right he] at h
  rw [max_eq_left he] at h'
  cases o <;> simp only [Bool.not_true, Bool.not_false, bit_ext h, bit_ext h', add_comm]

def kernel (k : α → Law Bool) (l : β → Law Bool) (z : α × β) :
    Law (Bool × Bool) := common (k z.1) (l z.2)

/-- Append a pair of bits using only the two histories. -/
def step (w : Law (α × β)) (k : α → Law Bool) (l : β → Law Bool) :
    Law ((α × Bool) × (β × Bool)) :=
  (w.expand (kernel k l)).map (fun z => ((z.1.1,z.2.1), (z.1.2,z.2.2)))

lemma step_fst (w : Law (α × β)) (k : α → Law Bool) (l : β → Law Bool) :
    (step w k l).map Prod.fst = (w.map Prod.fst).expand k := by
  apply Law.ext_avg
  intro f
  simp only [step, Law.avg_map, Law.avg_expand]
  apply congrArg w.avg
  funext x
  have h := Law.avg_map (kernel k l x) Prod.fst (fun b => f (x.1,b))
  rw [kernel, common_fst] at h
  exact h.symm

lemma step_snd (w : Law (α × β)) (k : α → Law Bool) (l : β → Law Bool) :
    (step w k l).map Prod.snd = (w.map Prod.snd).expand l := by
  apply Law.ext_avg
  intro f
  simp only [step, Law.avg_map, Law.avg_expand]
  apply congrArg w.avg
  funext x
  have h := Law.avg_map (kernel k l x) Prod.snd (fun b => f (x.2,b))
  rw [kernel, common_snd] at h
  exact h.symm

def next (f : α × β → γ) (o : Bool) (z : (α × Bool) × (β × Bool)) : γ × Bool :=
  (f (z.1.1,z.2.1), choose o (z.1.2,z.2.2))

lemma entropy_one (w : Law (α × β)) (k : α → Law Bool) (l : β → Law Bool)
    (f : α × β → γ) (o : Bool) :
    (w.map f).entropy + w.avg (fun x => ((kernel k l x).map (choose o)).entropy) ≤
      ((step w k l).map (next f o)).entropy := by
  have h := Law.entropy_coarsen w (fun x => (kernel k l x).map (choose o)) f
  have hm := Law.map_expand w (kernel k l) (fun _ => choose o)
  rw [← hm, Law.map_map] at h
  rw [step, Law.map_map]
  exact h

theorem entropy_step (w : Law (α × β)) (k : α → Law Bool) (l : β → Law Bool)
    (f : α × β → γ) (g : α × β → δ) (o : Bool)
    (h : (w.map Prod.fst).entropy + (w.map Prod.snd).entropy ≤
              (w.map f).entropy + (w.map g).entropy) :
    ((w.map Prod.fst).expand k).entropy + ((w.map Prod.snd).expand l).entropy ≤
      ((step w k l).map (next f o)).entropy +
        ((step w k l).map (next g (!o))).entropy := by
  have he : w.avg (fun x => ((kernel k l x).map (choose o)).entropy) +
      w.avg (fun x => ((kernel k l x).map (choose (!o))).entropy) =
      (w.map Prod.fst).avg (fun x => (k x).entropy) +
        (w.map Prod.snd).avg (fun y => (l y).entropy) := by
    rw [← Law.avg_add, Law.avg_map, Law.avg_map, ← Law.avg_add]
    apply congrArg w.avg
    funext z
    exact common_entropy (k z.1) (l z.2) o
  rw [Law.entropy_expand, Law.entropy_expand]
  linarith only [h, he, entropy_one w k l f o, entropy_one w k l g (!o)]

#print axioms Balance.common_entropy
#print axioms Balance.step_fst
#print axioms Balance.step_snd
#print axioms Balance.entropy_step

/-- Given both histories, the joint next-bit law is the common-uniform coupling.
An identity of masses handles null histories without a positivity assumption. -/
theorem step_mass (w : Law (α × β)) (k : α → Law Bool) (l : β → Law Bool)
    (x : α) (y : β) (b c : Bool) :
    (step w k l).mass ((x,b),(y,c)) =
      w.mass (x,y) * (common (k x) (l y)).mass (b,c) := by
  let e := Equiv.prodProdProdComm α β Bool Bool
  change ((w.expand (kernel k l)).map e).mass (e ((x,y),(b,c))) = _
  simp [Law.map, e.injective.eq_iff, Law.expand, kernel]

theorem step_left (w : Law (α × β)) (k : α → Law Bool) (l : β → Law Bool)
    (x : α) (y : β) (b : Bool) :
    ∑ c, (step w k l).mass ((x,b),(y,c)) =
      w.mass (x,y) * (k x).mass b := by
  simp only [step_mass, ← mul_sum, ← Law.fst_mass, common_fst]

theorem step_right (w : Law (α × β)) (k : α → Law Bool) (l : β → Law Bool)
    (x : α) (y : β) (c : Bool) :
    ∑ b, (step w k l).mass ((x,b),(y,c)) =
      w.mass (x,y) * (l y).mass c := by
  simp only [step_mass, ← mul_sum]
  apply congrArg (w.mass (x,y) * ·)
  cases c <;> simp [common]
  linarith [bit_total (l y)]

#print axioms Balance.step_mass
#print axioms Balance.step_left
#print axioms Balance.step_right

end Balance
