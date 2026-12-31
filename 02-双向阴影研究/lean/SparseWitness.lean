import SparsePin

/-! The original prefix certificates, their preservation by shifts, and
their relation to increasing intersecting rules on the selected marks. -/

noncomputable section
open Finset Deep Deep.Shift
open scoped Classical
namespace Mixed.Sparse

variable {n d m e a b R : ℕ} {I : Block} {F : Fam} {f : Block → Prop}

/-- The paper's condition (1), with marks indexed by 0,...,m-1. -/
def Witness (d : ℕ) (I : Block) (F : Fam) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, ∃ i ∈ I, tick d i + d < pref A (tick d i) + pref B (tick d i)

/-- Only the coordinates in I are used, on the actual Boolean cube. -/
def Depends (m : ℕ) (I : Block) (f : Block → Prop) : Prop :=
  ∀ S ⊆ range m, f S ↔ f (S ∩ I)

/-- Positive templates must be indexed in L, apart from template 0
which is always the empty family. Set L = range m to remove the restriction. -/
def Supported (m : ℕ) (L : Block) (w : ℕ → ℝ) : Prop :=
  ∀ j ≤ m, j ≠ 0 → j-1 ∉ L → w j = 0

lemma unrestricted (m : ℕ) (w : ℕ → ℝ) : Supported m (range m) w := by
  intro j hj h h'
  exact False.elim (h' (mem_range.mpr (by omega)))

theorem witness_meets (ht : Witness d I F) : meets (d+1) F := by
  intro A hA B hB
  obtain ⟨i,_,h⟩ := ht A hA B hB
  have hi := inter_bound A B (tick d i)
  omega

lemma prefix_gain (F : Fam) (X : Block) (hab : a < b) (t : ℕ) :
    pref X t ≤ pref (move a b F X) t := by
  unfold move
  split
  · rename_i h
    exact Compression.gain h.2.1
      (fun hh => hh.2 (mem_range.mpr (hab.trans (mem_range.mp hh.1))))
  exact le_rfl

lemma witness_shift (hab : a < b) (hi : Witness d I F) : Witness d I (shift a b F) := by
  intro X hX Y hY
  obtain ⟨A,hA,rfl⟩ := mem_image.mp hX
  obtain ⟨B,hB,rfl⟩ := mem_image.mp hY
  obtain ⟨i,hi',h⟩ := hi A hA B hB
  exact ⟨i,hi',lt_of_lt_of_le h (Nat.add_le_add (prefix_gain _ _ hab _) (prefix_gain _ _ hab _))⟩

theorem shift_all (hF : F ⊆ layer n R) (hi : Witness d I F) :
    ∃ G : Fam, G ⊆ layer n R ∧ G.card = F.card ∧ Witness d I G ∧ Shifted n R G ∧
      ∀ k l, (gamma n R k l G).card ≤ (gamma n R k l F).card := by
  let T := (layer n R).powerset.filter (fun G =>
    G.card = F.card ∧ Witness d I G ∧ ∀ k l, (gamma n R k l G).card ≤ (gamma n R k l F).card)
  have hT : T.Nonempty :=
    ⟨F, mem_filter.mpr ⟨mem_powerset.mpr hF, rfl, hi, fun _ _ => le_rfl⟩⟩
  obtain ⟨G, hG, hm⟩ := exists_min_image T totalWeight hT
  obtain ⟨hsub, hcard, hinter, hshadow⟩ := mem_filter.mp hG
  have hGL : G ⊆ layer n R := mem_powerset.mp hsub
  refine ⟨G, hGL, hcard, hinter, prefix_closed hGL ?_, hshadow⟩
  intro X hX a c hac hc ha
  by_contra hbad
  have hcn : c < n := mem_range.mp ((mem_layer.mp (hGL hX)).1 hc)
  have hnew : shift a c G ∈ T := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (layer_shift hGL hac),
      (size_shift a c G).trans hcard, witness_shift hac hinter, ?_⟩
    exact fun k l => (Compression.gamma_shift hGL hac hcn k l).trans (hshadow k l)
  exact (less_weight hac hX ⟨hc, ha, hbad⟩).not_ge (hm _ hnew)

theorem lift_witness (n d : ℕ) (hf : MonInt m f) (hi : Depends m I f) :
    Witness d I (liftFamily n d m f) := by
  intro A ha B hb
  have h : ¬Disjoint (obsSet d m 0 A ∩ I) (obsSet d m 0 B ∩ I) := by
    intro hd
    exact hf.2 _ _ (Subset.trans inter_subset_left (obsSet_sub ..))
      (Subset.trans inter_subset_left (obsSet_sub ..)) hd
      ((hi _ (obsSet_sub ..)).mp (mem_filter.mp ha).2)
      ((hi _ (obsSet_sub ..)).mp (mem_filter.mp hb).2)
  obtain ⟨i,hi',hj⟩ := not_disjoint_iff.mp h
  have h1 := (mem_filter.mp (mem_inter.mp hi').1).2
  have h2 := (mem_filter.mp (mem_inter.mp hj).1).2
  exact ⟨i,(mem_inter.mp hi').2,by unfold tick; omega⟩

def rule (n d : ℕ) (I : Block) (F : Fam) (x : Config) (S : Block) : Prop :=
  acceptsAt n d F (x (S ∩ I))

theorem rule_depends (n d m : ℕ) (I : Block) (F : Fam) (x : Config) :
    Depends m I (rule n d I F x) := by
  intro S _
  simp only [rule,inter_assoc,inter_self]

theorem rule_monInt (hn : n = d+2*m+e) (hI : I ⊆ range m)
    (ht : Witness d I F) (x : Config)
    (hmono : ∀ S U, S ⊆ U → U ⊆ I → x S ≤ x U)
    (hneg : ∀ S ⊆ I, ∀ i ∈ I, x S (tick d i) ≤ -x (I \ S) (tick d i)) :
    MonInt m (rule n d I F x) := by
  constructor
  · intro S U hsu _
    exact acceptsAt_mono (hmono _ _ (inter_subset_inter hsu (Subset.refl I)) inter_subset_right)
  rintro S U _ _ hd ⟨A,ha,hA⟩ ⟨B,hb,hB⟩
  obtain ⟨i,hi,h⟩ := ht A ha B hb
  have hus : U ∩ I ⊆ I \ (S ∩ I) := by
    intro j hj
    obtain ⟨hU,hI'⟩ := mem_inter.mp hj
    exact mem_sdiff.mpr ⟨hI',fun h' => disjoint_left.mp hd (mem_inter.mp h').1 hU⟩
  have hm : x (U ∩ I) (tick d i) ≤ x (I \ (S ∩ I)) (tick d i) :=
    hmono _ _ hus sdiff_subset (tick d i)
  have hc := hneg (S ∩ I) inter_subset_right i hi
  have h1 := hA (tick d i)
  have h2 := hB (tick d i)
  simp only [path,ite_eq_left (tick_le hn hI hi)] at h1 h2
  omega

#print axioms witness_meets
#print axioms shift_all
#print axioms lift_witness
#print axioms rule_monInt
end Mixed.Sparse
