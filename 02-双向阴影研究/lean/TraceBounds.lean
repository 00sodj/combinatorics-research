import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset
open scoped Classical
noncomputable section
namespace TwoTraces
variable {α β : Type*} [Fintype α] [Fintype β]

/-! A sharp two-sided count on one pair of opposite levels. -/

def lev (α : Type*) [Fintype α] (k : ℕ) : Finset (Finset α) :=
  powersetCard k univ

@[simp] lemma mem_lev {k : ℕ} {U : Finset α} :
    U ∈ lev α k ↔ U.card = k := by simp [lev]

@[simp] lemma card_lev (k : ℕ) :
    (lev α k).card = (Fintype.card α).choose k := by
  simp [lev]

def cone (U : Finset α) (k : ℕ) := (lev α k).filter (U ⊆ ·)

@[simp] lemma mem_cone {k : ℕ} {U V : Finset α} :
    V ∈ cone U k ↔ V.card = k ∧ U ⊆ V := by simp [cone]

def forced (n u k : ℕ) := if u ≤ k then (n-u).choose (k-u) else 0

theorem card_cone (U : Finset α) (k : ℕ) :
    (cone U k).card = forced (Fintype.card α) U.card k := by
  unfold forced
  split
  next h =>
    rw [← card_compl U, ← card_powersetCard]
    refine card_bij' (fun V _ => V \ U) (fun W _ => W ∪ U) ?_ ?_ ?_ ?_
    · intro V hV
      obtain ⟨e, hUV⟩ := mem_cone.mp hV
      refine mem_powersetCard.mpr ⟨?_, by rw [card_sdiff_of_subset hUV,e]⟩
      intro x hx
      exact mem_compl.mpr (mem_sdiff.mp hx).2
    · intro W hW
      obtain ⟨l, e⟩ := mem_powersetCard.mp hW
      have d : Disjoint W U := disjoint_left.mpr fun _ hw hu => mem_compl.mp (l hw) hu
      exact mem_cone.mpr ⟨by rw [card_union_of_disjoint d,e]; omega, subset_union_right⟩
    · intro V hV
      exact sdiff_union_of_subset (mem_cone.mp hV).2
    · intro W hW
      have l := (mem_powersetCard.mp hW).1
      ext x
      have hn : x ∈ W → x ∉ U := fun hx => mem_compl.mp (l hx)
      simp only [mem_sdiff,mem_union]
      tauto
  next h =>
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro V hV
    obtain ⟨e, hv⟩ := mem_cone.mp hV
    exact h (e ▸ card_le_card hv)

lemma choose_strict {n p q : ℕ} (hp : p < q) (hq : p+q < n) :
    n.choose p < n.choose q := by
  have hm {j : ℕ} (hj : j < n / 2) : n.choose j < n.choose (j+1) := by
    apply Nat.lt_of_mul_lt_mul_right
    rw [Nat.choose_succ_right_eq n j]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.choose_pos (by omega))
  have h1 : ∀ i, p < i → i ≤ n / 2 → n.choose p < n.choose i := by
    intro i hi h2
    induction i with
    | zero => omega
    | succ i ih =>
      by_cases e : p = i
      · rw [e]; exact hm (by omega)
      · exact (ih (by omega) (by omega)).trans (hm (by omega))
  by_cases h : q ≤ n/2
  · exact h1 _ hp h
  · rw [← Nat.choose_symm (show q ≤ n by omega)]
    exact h1 _ (by omega) (by omega)

theorem projection_cap {k : ℕ} {D : Finset (Finset α)} {U : Finset α}
    (hu : 0 < U.card) (hu' : 2*U.card < Fintype.card α)
    (hk : 2*k < Fintype.card α)
    (mem : ∀ V ∈ D, V.card = k ∧ ¬ Disjoint V U) :
    D.card + (cone U k).card < (lev α k).card := by
  have hd : Disjoint D (powersetCard k Uᶜ) := by
    apply disjoint_left.mpr
    intro V hv h
    exact (mem V hv).2 (disjoint_left.mpr fun _ hx =>
      mem_compl.mp ((mem_powersetCard.mp h).1 hx))
  have hs : D ∪ powersetCard k Uᶜ ⊆ lev α k := by
    intro V hV
    exact mem_lev.mpr ((mem_union.mp hV).elim (fun h => (mem V h).1)
      (fun h => (mem_powersetCard.mp h).2))
  have c := card_le_card hs
  rw [card_union_of_disjoint hd,card_powersetCard,card_compl] at c
  refine lt_of_lt_of_le (Nat.add_lt_add_left ?_ _) c
  rw [card_cone,forced]
  split
  · apply choose_strict <;> omega
  · exact Nat.choose_pos (by omega)

def score (a b x y : ℕ) := x*y + (a-x)*(b-y)

theorem score_diff {a b x y p q : ℕ} (hx : p ≤ x) (hy : q ≤ y)
    (ha : x+p < a) (hb : y+q < b) :
    score a b x y + (x-p)*(b-y-q) + (y-q)*(a-x-p) = score a b p q := by
  unfold score
  have e1 : a-p = (a-x) + (x-p) := by omega
  have e2 : b-q = (b-y) + (y-q) := by omega
  rw [e1,e2]
  generalize h : x - p = l
  generalize g : y - q = r
  generalize h' : a - x = i
  generalize g' : b - y = j
  have h1 : x = p + l := by omega
  have h2 : y = q + r := by omega
  have h3 : i = p + (i-p) := by omega
  have h4 : j = q + (j-q) := by omega
  conv_lhs => lhs; lhs; lhs; rw [h1,h2]
  generalize hv : i-p = v at h3 ⊢
  generalize hw : j-q = w at h4 ⊢
  rw [h3,h4]
  ring

#print axioms card_cone
#print axioms projection_cap
#print axioms score_diff
end TwoTraces
