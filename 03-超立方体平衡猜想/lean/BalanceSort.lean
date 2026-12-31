import BalanceStep

/-! Sequential sorting of arbitrary laws on binary vectors in the specified order. -/

noncomputable section
open Finset
open scoped Classical
namespace Balance

abbrev Bits (n : ℕ) := Fin n → Bool

variable {n : ℕ}

def splitLast : Bits (n+1) ≃ Bits n × Bool :=
  ((Equiv.prodComm (Bits n) Bool).trans (Fin.snocEquiv (fun _ => Bool))).symm

def dual (o : Bits n) : Bits n := fun i => !(o i)

/-- True selects the intersection bit and false selects the union bit. -/
def mix (o : Bits n) (z : Bits n × Bits n) : Bits n :=
  fun i => choose (o i) (z.1 i,z.2 i)

def joinBoth (z : (Bits n × Bool) × (Bits n × Bool)) : Bits (n+1) × Bits (n+1) :=
  (splitLast.symm z.1, splitLast.symm z.2)

lemma split_mix (o : Bits (n+1)) (z : (Bits n × Bool) × (Bits n × Bool)) :
    mix o (joinBoth z) =
      splitLast.symm (next (mix (splitLast o).1) (splitLast o).2 z) := by
  apply splitLast.injective
  rw [Equiv.apply_symm_apply]
  ext i <;> simp [splitLast, joinBoth, next, mix, Fin.init]

/-- A coupling, fixed by the input laws alone, without reference to the orientation.
Coordinates are appended in increasing order. -/
def ordered : (n : ℕ) → Law (Bits n) → Law (Bits n) → Law (Bits n × Bits n)
  | 0, u, v => u.expand (fun _ => v)
  | n+1, u, v =>
    let a := u.map splitLast
    let b := v.map splitLast
    let w := ordered n (a.map Prod.fst) (b.map Prod.fst)
    (step w a.cond b.cond).map joinBoth

lemma law_unique {α : Type} [Fintype α] [Subsingleton α] (u v : Law α) :
    u = v := by
  ext x
  have h (w : Law α) : w.mass x = 1 := by
    have he : (univ : Finset α) = {x} := by
      ext y
      simp [Subsingleton.elim y x]
    simpa [he] using w.total
  exact (h u).trans (h v).symm

lemma mix_entropy (w : Law ((Bits n × Bool) × (Bits n × Bool))) (o : Bits (n+1)) :
    ((w.map joinBoth).map (mix o)).entropy =
      (w.map (next (mix (splitLast o).1) (splitLast o).2)).entropy := by
  rw [Law.map_map]
  simp only [split_mix]
  rw [← Law.map_map, Law.entropy_map_equiv]

lemma map_back (w : Law (Bits (n+1))) :
    (w.map splitLast).map splitLast.symm = w := by
  rw [Law.map_map]
  simp only [Equiv.symm_apply_apply, Law.map_id]

/-- The input marginals are exact. Every fixed orientation has the entropy inequality,
simultaneously for this one distribution of the pair of input vectors. -/
theorem ordered_properties (u v : Law (Bits n)) :
    (ordered n u v).map Prod.fst = u ∧ (ordered n u v).map Prod.snd = v ∧
    ∀ o, u.entropy + v.entropy ≤ ((ordered n u v).map (mix o)).entropy +
      ((ordered n u v).map (mix (dual o))).entropy := by
  induction n with
  | zero =>
    refine ⟨law_unique _ _, law_unique _ _, fun o => ?_⟩
    rw [law_unique ((ordered 0 u v).map (mix o)) u,
        law_unique ((ordered 0 u v).map (mix (dual o))) v]
  | succ n ih =>
    let a := u.map splitLast
    let b := v.map splitLast
    let w := ordered n (a.map Prod.fst) (b.map Prod.fst)
    obtain ⟨h₁,h₂,h₃⟩ := ih (a.map Prod.fst) (b.map Prod.fst)
    change w.map Prod.fst = _ at h₁
    change w.map Prod.snd = _ at h₂
    have he : ordered (n+1) u v = (step w a.cond b.cond).map joinBoth := by
      rw [ordered]
    rw [he]
    refine ⟨?_,?_,fun o => ?_⟩
    · rw [Law.map_map]
      change ((step w a.cond b.cond).map (fun z => splitLast.symm z.1)) = u
      rw [← Law.map_map, step_fst, h₁, Law.expand_cond]
      exact map_back u
    · rw [Law.map_map]
      change ((step w a.cond b.cond).map (fun z => splitLast.symm z.2)) = v
      rw [← Law.map_map, step_snd, h₂, Law.expand_cond]
      exact map_back v
    rw [mix_entropy, mix_entropy]
    let q := (splitLast o).1
    have h : (w.map Prod.fst).entropy + (w.map Prod.snd).entropy ≤
        (w.map (mix q)).entropy + (w.map (mix (dual q))).entropy := by
      rw [h₁,h₂]
      exact h₃ q
    have hs := entropy_step w a.cond b.cond (mix q) (mix (dual q)) (splitLast o).2 h
    rw [h₁,h₂, Law.expand_cond, Law.expand_cond] at hs
    have ha : a.entropy = u.entropy := Law.entropy_map_equiv u splitLast
    have hb : b.entropy = v.entropy := Law.entropy_map_equiv v splitLast
    rw [ha,hb] at hs
    exact hs

theorem sorting_entropy (u v : Law (Bits n)) (o : Bits n) :
    u.entropy + v.entropy ≤ ((ordered n u v).map (mix o)).entropy +
      ((ordered n u v).map (mix (dual o))).entropy :=
  (ordered_properties u v).2.2 o

#print axioms Balance.ordered_properties
#print axioms Balance.sorting_entropy

end Balance
