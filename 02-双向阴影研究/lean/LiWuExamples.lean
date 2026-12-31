/-
Finite examples in the original one-based language of LiWu.lean.
All concrete computations use kernel reduction. They also identify
all maximizing families, including ties, via the proved characterization.
-/
import LiWu

noncomputable section
open Finset
namespace LiWu

/-- Exact optimum and all optimal families on a labelled ground set. -/
def Solved (n r k : ℕ) (v : ℤ) (T : Finset ℕ) : Prop :=
  IsGreatest {z : ℤ | ∃ G : Family, Admissible n r G ∧ z = value r k G} v ∧
  ∀ G : Family, Best n r k G ↔ ∃ j ∈ T, Majority n r j G

/-- A reusable certificate. It only needs the finite list of scores,
not an enumeration of families of subsets. -/
theorem of_candidates {n r k : ℕ} {v : ℤ} {T : Finset ℕ}
    (hn : 2*r+3 ≤ n) (hk : 2 ≤ k) (hkr : k < r)
    (hne : T.Nonempty) (ht : T ⊆ Icc 1 (r+1))
    (hc : ∀ j ∈ Icc 1 (r+1), binomial n r k j ≤ v ∧
      (binomial n r k j = v ↔ j ∈ T)) :
    Solved n r k v T := by
  obtain ⟨i,hi⟩ := hne
  have hit := (hc i (ht hi)).2.mpr hi
  obtain ⟨M,hM,hmax⟩ := exact_g hn hk hkr
  have hv : IsGreatest {z : ℤ | ∃ j ∈ Icc 1 (r+1), z = binomial n r k j} v := by
    refine ⟨⟨i,ht hi,hit.symm⟩,?_⟩
    rintro _ ⟨j,hj,rfl⟩
    exact (hc j hj).1
  rw [hmax.unique hv] at hM
  refine ⟨hM,?_⟩
  intro G
  rw [best_iff hn hk hkr]
  constructor
  · rintro ⟨j,hj,hb,hbest⟩
    have eq := le_antisymm (hc j hj).1 (hit.symm.trans_le (hbest i (ht hi)))
    exact ⟨j,(hc j hj).2.mp eq,hb⟩
  · rintro ⟨j,hj,hb⟩
    refine ⟨j,ht hj,hb,?_⟩
    intro l hl
    rw [(hc j (ht hj)).2.mpr hj]
    exact (hc l hl).1

theorem example9 : Solved 9 3 2 20 {1} :=
  of_candidates (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel)

theorem example10 : Solved 10 3 2 39 {1} :=
  of_candidates (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel)

theorem example11 : Solved 11 3 2 65 {1} :=
  of_candidates (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
theorem example22 : Solved 22 9 2 19448 {9} :=
  of_candidates (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
theorem example27 : Solved 27 11 2 293930 {10,11} :=
  of_candidates (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel)

end LiWu
end

#print axioms LiWu.of_candidates
#print axioms LiWu.example9
#print axioms LiWu.example10
#print axioms LiWu.example11
#print axioms LiWu.example22
#print axioms LiWu.example27
