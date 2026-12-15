module

public import HarmoniousTrees.Compact.PaletteGroups
public import HarmoniousTrees.Compact.ForestMarking
public import HarmoniousTrees.Compact.FlatCounts
public import HarmoniousTrees.Compact.MissingVertex

@[expose] public section

/-! The closed marked forest provides all four-parent groups at once. -/

namespace HarmoniousTrees.Compact

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem exists_marked_palette_groups (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsAcyclic)
    (parent : V → Option V) (H : Finset V) {p D : ℕ}
    (hD : 0 < D) (hp : 64 * D ≤ p) (hLow : p ≤ H.card + 1) (hHigh : H.card ≤ p) :
    ∃ S : Finset V, ∃ group : (Fin D × Fin (p / (32 * D)) × Fin 4) ↪ S,
      H ⊆ S ∧ S.card ≤ 2 * p ∧
      (∀ v ∉ S, (markedChildren parent S v).card ≤ 1) ∧
      (∀ j, (group j).val ∈ H ∧ (T.induce (S : Set V)).degree (group j) ≤ 8) ∧
      ∀ i j, ¬ T.Adj (group i).val (group j).val := by
  classical
  obtain ⟨S, hMark, hCard, hClosed, _⟩ := exists_closed_marks parent H
  let C := (univ : Finset S).filter (fun s => s.val ∈ H)
  have hC : (C.image Subtype.val : Finset V) = H := by
    ext x
    constructor
    · intro hx
      obtain ⟨s, hs, rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp hs).2
    · intro hx
      exact mem_image.mpr ⟨⟨x, hMark hx⟩, mem_filter.mpr ⟨mem_univ _, hx⟩, rfl⟩
  have hCC : C.card = H.card := ((card_image_of_injective C Subtype.val_injective).symm).trans
    (congrArg Finset.card hC)
  have hS : Fintype.card S ≤ 2 * p := by
    rw [Fintype.card_coe]
    exact hCard.trans (Nat.mul_le_mul_left _ hHigh)
  obtain ⟨group, hGroup, hIndep⟩ :=
    exists_palette_type_groups (hT.induce (S : Set V)) C hD hp hS (by rwa [hCC])
  refine ⟨S, group, hMark, by simpa only [Fintype.card_coe] using hS, hClosed, ?_, hIndep⟩
  intro j
  exact ⟨(mem_filter.mp (hGroup j).1).2, (hGroup j).2⟩

theorem skeleton_eq_nonleaves {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]
    (hT : T.Connected) (hn : 2 ≤ n) : skeletonVertices T = (ActiveMass.nonleaves T : Set (Fin n)) := by
  ext x
  change ¬ (T.neighborSet x).Subsingleton ↔ x ∈ ActiveMass.nonleaves T
  rw [ActiveMass.mem_nonleaves_iff_degree_ge_two T hT hn, ← Set.ncard_le_one_iff_subsingleton,
    T.ncard_neighborSet]
  omega

theorem exists_first_palette_parents {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]
    (hT : T.Connected) (hn : 3 ≤ n) {w : ℝ} (hw : 1 ≤ w)
    (hSparse : ((ActiveMass.nonleaves T).card : ℝ) ≤ n / w ^ 100)
    {j : ℕ} (hFlat : (n : ℝ) / w ≤ ((j + 1 : ℕ) : ℝ) * SortedQuotas.raw T j) :
    ∃ parent : Fin (j + 1) ↪ skeletonVertices T, ∀ i,
      w ^ 64 ≤ (leafNeighbourCount T (parent i).val : ℝ) ∧
      (n : ℝ) / w ≤ ((j + 1 : ℕ) : ℝ) * leafNeighbourCount T (parent i).val := by
  classical
  obtain ⟨hP, hActive⟩ := prefix_paletteActive T hT hn hw hSparse hFlat
  have hCut : j + 1 ≤ n := hP.trans (by simpa using card_le_univ (ActiveMass.nonleaves T))
  let index : Fin (j + 1) ↪ Fin n := Fin.castLEEmb hCut
  let v (i : Fin (j + 1)) := SortedQuotas.orderedVertex T (index i)
  have hv (i : Fin (j + 1)) : SortedQuotas.raw T i.val = leafNeighbourCount T (v i) :=
    SortedQuotas.raw_eq_vertex T (index i)
  have hLarge (i : Fin (j + 1)) : w ^ 64 ≤ (leafNeighbourCount T (v i) : ℝ) := by
    rw [← hv i]
    exact (mem_filter.mp (hActive (mem_range.mpr i.isLt))).2
  have hSkel (i : Fin (j + 1)) : v i ∈ skeletonVertices T := by
    have hPositive : 0 < (leafNeighbourCount T (v i) : ℝ) :=
      (pow_pos (zero_lt_one.trans_le hw) 64).trans_le (hLarge i)
    have hParent : v i ∈ ActiveMass.parents T := mem_filter.mpr ⟨mem_univ _, by exact_mod_cast hPositive⟩
    rw [skeleton_eq_nonleaves T hT (by omega)]
    exact ActiveMass.parents_subset_nonleaves T hT hn hParent
  let parent : Fin (j + 1) ↪ skeletonVertices T := ⟨fun i => ⟨v i, hSkel i⟩,
    fun _ _ h => index.injective ((SortedQuotas.orderedVertex_bijective T).1 (congrArg Subtype.val h))⟩
  refine ⟨parent, fun i => ⟨hLarge i, hFlat.trans ?_⟩⟩
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change (SortedQuotas.raw T j : ℝ) ≤ (leafNeighbourCount T (v i) : ℝ)
  rw [← hv i]
  exact_mod_cast SortedQuotas.raw_antitone T (Nat.le_of_lt_succ i.isLt)

end HarmoniousTrees.Compact
