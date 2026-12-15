module

public import HarmoniousTrees.Compact.FlatCounts

@[expose] public section

/-! The active quotas correspond exactly to physical pending leaves. -/

namespace HarmoniousTrees.Compact

open Finset ActiveMass SortedQuotas

set_option maxRecDepth 8192

variable {n : ℕ}

noncomputable def paletteParents (T : SimpleGraph (Fin n)) (w : ℝ) : Finset (Fin n) :=
  univ.filter (fun v => w ^ 64 ≤ (leafNeighbourCount T v : ℝ))

noncomputable def palettePending (T : SimpleGraph (Fin n)) (w : ℝ) : Finset (Fin n) :=
  (paletteParents T w).biUnion (leafSet T)

theorem palettePending_card (T : SimpleGraph (Fin n)) (w : ℝ) :
    (palettePending T w).card = ∑ i ∈ paletteActive T w, raw T i := by
  classical
  have hDisjoint : ((paletteParents T w : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint (leafSet T) := by
    intro p _ q _ hpq
    apply disjoint_left.mpr
    intro v hp hq
    exact hpq (((mem_leafSet T).mp hp).2 q ((mem_leafSet T).mp hq).1).symm
  rw [palettePending, card_biUnion hDisjoint]
  simp only [card_leafSet, paletteParents, paletteActive, sum_filter]
  rw [← Fin.sum_univ_eq_sum_range]
  exact (Fintype.sum_bijective (orderedVertex T) (orderedVertex_bijective T) _ _
    (fun i => by simp only [raw_eq_vertex])).symm

theorem paletteParents_subset_nonleaves (T : SimpleGraph (Fin n)) (hT : T.Connected)
    (hn : 3 ≤ n) {w : ℝ} (hw : 0 < w) : paletteParents T w ⊆ nonleaves T := by
  intro v hv
  have hLarge := (mem_filter.mp hv).2
  have hPos : 0 < (leafNeighbourCount T v : ℝ) := (pow_pos hw 64).trans_le hLarge
  have hnPos : 0 < leafNeighbourCount T v := by exact_mod_cast hPos
  have hOld : v ∈ parents T := mem_filter.mpr ⟨mem_univ _, hnPos⟩
  exact parents_subset_nonleaves T hT hn hOld

theorem exists_palette_pending_parent (T : SimpleGraph (Fin n)) (hT : T.Connected)
    (hn : 3 ≤ n) {w : ℝ} (hw : 0 < w) :
    ∃ (parent : palettePending T w → paletteParents T w),
      (∀ v, IsLeafAt T v.val (parent v).val) ∧
      (∀ v, (parent v).val ∈ nonleaves T) ∧
      ∀ p, Nat.card {v // parent v = p} = leafNeighbourCount T p.val := by
  classical
  have hEach (v : palettePending T w) : ∃ p : paletteParents T w, IsLeafAt T v.val p.val := by
    obtain ⟨p, hp, hv⟩ := mem_biUnion.mp v.property
    exact ⟨⟨p, hp⟩, (mem_leafSet T).mp hv⟩
  choose parent hLeaf using hEach
  refine ⟨parent, hLeaf, fun v => paletteParents_subset_nonleaves T hT hn hw (parent v).property, fun p => ?_⟩
  let forward (v : {v // parent v = p}) : leafSet T p.val := by
    refine ⟨v.val.val, (mem_leafSet T).mpr ?_⟩
    have he := hLeaf v.val
    rw [v.property] at he
    exact he
  let backward (v : leafSet T p.val) : {v // parent v = p} := by
    let l : palettePending T w := ⟨v.val, mem_biUnion.mpr ⟨p.val, p.property, v.property⟩⟩
    exact ⟨l, Subtype.ext (((mem_leafSet T).mp v.property).2 (parent l).val (hLeaf l).1)⟩
  let e : {v // parent v = p} ≃ leafSet T p.val := ⟨forward, backward, fun _ => rfl, fun _ => rfl⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, card_leafSet]

theorem palettePrelabelSites_card_le (T : SimpleGraph (Fin n)) (hT : T.Connected) (hn : 3 ≤ n)
    {w : ℝ} (hw : 1 ≤ w) (hSparse : ((nonleaves T).card : ℝ) ≤ n / w ^ 100) :
    (((univ \ palettePending T w).card : ℕ) : ℝ) ≤ 2 * n / w ^ 36 := by
  have hP : (palettePending T w).card ≤ n := by
    simpa using card_le_univ (palettePending T w)
  rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, Nat.cast_sub hP, palettePending_card, Nat.cast_sum]
  exact palette_prelabel_count_le T hT hn hw hSparse

end HarmoniousTrees.Compact
