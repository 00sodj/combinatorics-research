/-
Direct restatement of the question after Theorem 1.10 on page 5 of
Y. Li and Y. Wu, arXiv:2612.34910v1. It imports the accompanying
DeepShadows.lean. Only the four definitions of the question, the
one-based binomial candidate, the block predicate, and ordinary
mathematical primitives occur in the public theorem statements.

The dictionary uses Finset.Icc 1 n as [n]. It swaps labels 0 and n
instead of subtracting 1, thereby avoiding noninjective subtraction
on the ambient type of all natural numbers. All finite families use
sets, not multisets. The shadow is a union of powersets of fixed size.
-/
import DeepShadows

noncomputable section
open Finset
open scoped Classical

namespace LiWu

abbrev GroundSet := Finset ℕ
abbrev Family := Finset GroundSet

/-- Admissibility in Li and Wu's notation. Pairwise intersection is
only required for distinct members. The empty family is admissible. -/
def Admissible (n r : ℕ) (G : Family) : Prop :=
  (∀ A ∈ G, A ⊆ Icc 1 n ∧ A.card = r + 1) ∧
  (∀ A ∈ G, ∀ B ∈ G, A ≠ B → (A ∩ B).Nonempty)

/-- The b-element subsets of members, counted without multiplicity. -/
def delta (b : ℕ) (G : Family) : Family :=
  G.biUnion (fun A => powersetCard b A)

def value (r k : ℕ) (G : Family) : ℤ :=
  (G.card : ℤ) - ((delta (r - k + 1) G).card : ℤ)

def Best (n r k : ℕ) (G : Family) : Prop :=
  Admissible n r G ∧
  ∀ F : Family, Admissible n r F → value r k F ≤ value r k G

/-- One-based index j. The lower endpoint j-k of the second sum
is truncated to zero. The difference of the sums is in the integers. -/
def binomial (n r k j : ℕ) : ℤ :=
  ((∑ q ∈ Icc j (r+1),
      (2*j-1).choose q * (n-(2*j-1)).choose (r+1-q) : ℕ) : ℤ) -
  ((∑ q ∈ Icc (j-k) (r-k+1),
      (2*j-1).choose q * (n-(2*j-1)).choose (r-k+1-q) : ℕ) : ℤ)

/-- A block on arbitrary labels in {1,...,n}. -/
def Majority (n r j : ℕ) (G : Family) : Prop :=
  ∃ D : GroundSet, D ⊆ Icc 1 n ∧ D.card = 2*j-1 ∧
  ∀ A : GroundSet, A ∈ G ↔ A ⊆ Icc 1 n ∧ A.card = r+1 ∧ j ≤ (A ∩ D).card

namespace Dictionary

def flip (n : ℕ) (A : GroundSet) : GroundSet := A.image (Equiv.swap 0 n)
def rename (n : ℕ) (G : Family) : Family := G.image (flip n)

@[simp] lemma flip_twice (n : ℕ) (A : GroundSet) : flip n (flip n A) = A := by
  simp [flip, image_image, Function.comp_def]

lemma injective_flip (n : ℕ) : Function.Injective (flip n) :=
  Function.LeftInverse.injective (g := flip n) (flip_twice n)

lemma flip_sub (n : ℕ) {A B : GroundSet} :
    flip n A ⊆ flip n B ↔ A ⊆ B :=
  image_subset_image_iff (Equiv.swap 0 n).injective

@[simp] lemma card_flip (n : ℕ) (A : GroundSet) : (flip n A).card = A.card :=
  card_image_of_injective _ (Equiv.swap 0 n).injective

@[simp] lemma card_cap (n : ℕ) (A B : GroundSet) :
    (flip n A ∩ flip n B).card = (A ∩ B).card := by
  have hh : flip n (A ∩ B) = flip n A ∩ flip n B :=
    image_inter A B (Equiv.swap 0 n).injective
  rw [← hh, card_flip]

lemma flip_ground (n : ℕ) : flip n (Icc 1 n) = range n := by
  ext x
  have f : x ∈ flip n (Icc 1 n) ↔ Equiv.swap 0 n x ∈ Icc 1 n := by
    constructor
    · intro h
      obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      simpa using hy
    · intro h
      exact mem_image.mpr ⟨_,h,Equiv.swap_apply_self 0 n x⟩
  rw [f,mem_Icc,mem_range,Equiv.swap_apply_def]
  split_ifs <;> omega

lemma block_iff (n b : ℕ) (A : GroundSet) :
    A ⊆ Icc 1 n ∧ A.card = b ↔ flip n A ∈ Deep.layer n b := by
  rw [Deep.mem_layer,← flip_ground,flip_sub,card_flip]

@[simp] lemma rename_twice (n : ℕ) (G : Family) : rename n (rename n G) = G := by
  simp [rename,image_image,Function.comp_def]

@[simp] lemma card_rename (n : ℕ) (G : Family) : (rename n G).card = G.card :=
  card_image_of_injective _ (injective_flip n)

@[simp] lemma flip_mem (n : ℕ) (G : Family) (A : GroundSet) :
    flip n A ∈ rename n G ↔ A ∈ G := by
  constructor
  · intro h
    obtain ⟨B,hB,e⟩ := mem_image.mp h
    rwa [← injective_flip n e]
  · intro h
    exact mem_image.mpr ⟨A,h,rfl⟩

lemma cap_iff (n : ℕ) (A B : GroundSet) :
    (A ∩ B).Nonempty ↔ ¬ Disjoint (flip n A) (flip n B) := by
  rw [not_disjoint_iff_nonempty_inter,← card_pos,← card_pos,card_cap]

lemma admissible_iff (n r : ℕ) (G : Family) :
    Admissible n r G ↔ rename n G ⊆ Deep.layer n (r+1) ∧ Deep.Inter (rename n G) := by
  constructor
  · rintro ⟨hu,hi⟩
    constructor
    · intro A hA
      obtain ⟨X,hX,rfl⟩ := mem_image.mp hA
      exact (block_iff n (r+1) X).mp (hu X hX)
    · intro A hA B hB
      obtain ⟨X,hX,rfl⟩ := mem_image.mp hA
      obtain ⟨Y,hY,rfl⟩ := mem_image.mp hB
      apply (cap_iff n X Y).mp
      by_cases he : X = Y
      · subst Y
        rw [inter_self,← card_pos,(hu X hX).2]
        omega
      · exact hi X hX Y hY he
  · rintro ⟨hu,hi⟩
    constructor
    · exact fun A hA => (block_iff n (r+1) A).mpr (hu ((flip_mem n G A).mpr hA))
    · intro A hA B hB _
      exact (cap_iff n A B).mpr (hi _ ((flip_mem n G A).mpr hA)
        _ ((flip_mem n G B).mpr hB))

lemma rename_delta {n r : ℕ} {G : Family} (hg : Admissible n r G) (b : ℕ) :
    rename n (delta b G) = Deep.shad n b (rename n G) := by
  ext X
  constructor
  · intro h
    obtain ⟨A,ha,rfl⟩ := mem_image.mp h
    obtain ⟨B,hB,hs⟩ := mem_biUnion.mp ha
    obtain ⟨hs',hc⟩ := mem_powersetCard.mp hs
    exact Deep.mem_shad.mpr ⟨(block_iff n b A).mp ⟨hs'.trans (hg.1 B hB).1,hc⟩,
      _,(flip_mem n G B).mpr hB,(flip_sub n).mpr hs'⟩
  · intro h
    obtain ⟨hx,Y,hy,hxy⟩ := Deep.mem_shad.mp h
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hy
    refine mem_image.mpr ⟨flip n X,?_,flip_twice n X⟩
    refine mem_biUnion.mpr ⟨B,hB,mem_powersetCard.mpr ⟨?_,?_⟩⟩
    · apply (flip_sub n).mp
      rwa [flip_twice]
    · rw [card_flip]
      exact (Deep.mem_layer.mp hx).2

lemma value_eq {n r k : ℕ} {G : Family} (hk : k ≤ r) (hg : Admissible n r G) :
    value r k G = Deep.score n (r+1) k (rename n G) := by
  unfold value Deep.score
  rw [card_rename,show r+1-k = r-k+1 by omega,← rename_delta hg,card_rename]

lemma binomial_eq {n r k : ℕ} (hk : k ≤ r) (i : ℕ) :
    binomial n r k (i+1) = Deep.candidate n (r+1) k i := by
  unfold binomial Deep.candidate
  rw [show 2*(i+1)-1 = 2*i+1 by omega,show r+1-k = r-k+1 by omega]

lemma majority_iff (n r i : ℕ) (G : Family) :
    Majority n r (i+1) G ↔ Deep.IsBlockMaj n (r+1) i (rename n G) := by
  have hb : 2*(i+1)-1 = 2*i+1 := by omega
  constructor
  · rintro ⟨D,hD,hc,hm⟩
    rw [hb] at hc
    refine ⟨flip n D,(block_iff n (2*i+1) D).mp ⟨hD,hc⟩,?_⟩
    ext X
    obtain ⟨A,rfl⟩ : ∃ A, flip n A = X := ⟨_,flip_twice n X⟩
    unfold Deep.blockMaj
    rw [flip_mem,hm,mem_filter,← block_iff,card_cap]
    exact and_assoc.symm
  · rintro ⟨X,hX,hh⟩
    obtain ⟨D,rfl⟩ : ∃ D, flip n D = X := ⟨_,flip_twice n X⟩
    obtain ⟨hd,hc⟩ := (block_iff n (2*i+1) D).mpr hX
    rw [Majority,hb]
    refine ⟨D,hd,hc,?_⟩
    intro A
    rw [← flip_mem n G A,hh,Deep.blockMaj,mem_filter,← block_iff,card_cap]
    exact and_assoc

lemma unrename_ok {n r : ℕ} {F : Deep.Fam} (hl : F ⊆ Deep.layer n (r+1))
    (hi : Deep.Inter F) : Admissible n r (rename n F) := by
  rw [admissible_iff,rename_twice]
  exact ⟨hl,hi⟩

lemma image_values {n r k : ℕ} (hk : k ≤ r) :
    {z : ℤ | ∃ G : Family, Admissible n r G ∧ z = value r k G} =
      {z : ℤ | ∃ F : Deep.Fam, F ⊆ Deep.layer n (r+1) ∧ Deep.Inter F ∧
           z = Deep.score n (r+1) k F} := by
  ext z
  constructor
  · rintro ⟨G,hG,rfl⟩
    obtain ⟨hl,hi⟩ := (admissible_iff n r G).mp hG
    exact ⟨_,hl,hi,value_eq hk hG⟩
  · rintro ⟨F,hl,hi,rfl⟩
    have hG := unrename_ok hl hi
    refine ⟨_,hG,?_⟩
    rw [value_eq hk hG,rename_twice]

lemma indices {r j : ℕ} (hj : j ∈ Icc 1 (r+1)) :
    ∃ i < r+1, i+1 = j := by
  obtain ⟨_,_⟩ := mem_Icc.mp hj
  exact ⟨j-1,by omega,by omega⟩

lemma image_candidates {n r k : ℕ} (hk : k ≤ r) :
    {z : ℤ | ∃ j ∈ Icc 1 (r+1), z = binomial n r k j} =
      {z : ℤ | ∃ i < r+1, z = Deep.candidate n (r+1) k i} := by
  ext z
  constructor
  · rintro ⟨j,hj,rfl⟩
    obtain ⟨i,hi,rfl⟩ := indices hj
    exact ⟨i,hi,binomial_eq hk _⟩
  · rintro ⟨i,hi,rfl⟩
    exact ⟨i+1,mem_Icc.mpr ⟨by omega,by omega⟩,(binomial_eq hk _).symm⟩

lemma vote_eq {n r k i : ℕ} (hn : 2*(r+1) ≤ n) (hk : k ≤ r) (hi : i < r+1) :
    binomial n r k (i+1) =
      Deep.score n (r+1) k (Deep.majority n (r+1) i) := by
  rw [binomial_eq hk,Deep.score_majority hn hi (by omega)]

end Dictionary
open Dictionary

/-- The original maximization in Li and Wu's exact parameter range.
Both sets have the same greatest integer. -/
theorem exact_g {n r k : ℕ} (hn : 2*r+3 ≤ n) (hk : 2 ≤ k) (hkr : k < r) :
    ∃ M : ℤ,
      IsGreatest {z : ℤ | ∃ G : Family, Admissible n r G ∧ z = value r k G} M ∧
      IsGreatest {z : ℤ | ∃ j ∈ Icc 1 (r+1), z = binomial n r k j} M := by
  rw [image_values hkr.le,image_candidates hkr.le]
  exact Deep.explicit_shadow_maximum (by omega) (by omega) (by omega)

/-- Every extremizer, including ties, in the original one-based notation. -/
theorem best_iff {n r k : ℕ} (hn : 2*r+3 ≤ n) (hk : 2 ≤ k) (hkr : k < r) (G : Family) :
    Best n r k G ↔
      ∃ j ∈ Icc 1 (r+1), Majority n r j G ∧
        ∀ i ∈ Icc 1 (r+1), binomial n r k i ≤ binomial n r k j := by
  have hn' : 2*(r+1) < n := by omega
  have hk' : k ≤ r+1 := by omega
  constructor
  · rintro ⟨hG,hbest⟩
    obtain ⟨hl,hi⟩ := (admissible_iff n r G).mp hG
    have hm : ∀ i < r+1, Deep.score n (r+1) k (Deep.majority n (r+1) i) ≤
        Deep.score n (r+1) k (rename n G) := by
      intro i hi'
      have hg := Deep.majority_good hn'.le hi'
      have ha := unrename_ok hg.1 hg.2.1
      have h := hbest _ ha
      rwa [value_eq hkr.le ha,rename_twice,value_eq hkr.le hG] at h
    obtain ⟨j,hj,hb,he⟩ := Deep.all_extremizers hn' hk hk' hl hi hm
    refine ⟨j+1,mem_Icc.mpr ⟨by omega,by omega⟩,(majority_iff n r j G).mpr hb,?_⟩
    intro l hl'
    obtain ⟨i,hi',rfl⟩ := indices hl'
    rw [vote_eq hn'.le hkr.le hi',vote_eq hn'.le hkr.le hj,← he]
    exact hm i hi'
  · rintro ⟨l,hl,hb,hbest⟩
    obtain ⟨j,hj,rfl⟩ := indices hl
    obtain ⟨hL,hI,_,hc,hs⟩ := Deep.block_data hn'.le hj ((majority_iff n r j G).mp hb)
    have hG := (admissible_iff n r G).mpr ⟨hL,hI⟩
    refine ⟨hG,?_⟩
    intro F hF
    obtain ⟨hl',hi'⟩ := (admissible_iff n r F).mp hF
    obtain ⟨i,hi,h⟩ := Deep.shadow_bound hn'.le (by omega : 1 ≤ k) hk' _ hl' hi'
    have hmax := hbest (i+1) (mem_Icc.mpr ⟨by omega,by omega⟩)
    rw [vote_eq hn'.le hkr.le hi,vote_eq hn'.le hkr.le hj] at hmax
    rw [value_eq hkr.le hF,value_eq hkr.le hG]
    refine (h.trans hmax).trans_eq ?_
    unfold Deep.score
    rw [hc,hs]

end LiWu
end

#print axioms LiWu.exact_g
#print axioms LiWu.best_iff
