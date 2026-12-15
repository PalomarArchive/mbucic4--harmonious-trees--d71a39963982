module

public import HarmoniousTrees.Compact.InitialOrdinaryTable
public import HarmoniousTrees.Compact.OrdinaryLightProfile

@[expose] public section

/-! The active vertex set omits just the paired heavy leaves and the
direct hub leaves. Every active vertex outside the light part is already
in the initial unmatched chain. -/

namespace HarmoniousTrees.Compact.HubProfile.InitialOrdinaryTable

open scoped Classical

variable {n : ℕ → ℕ} {G : ∀ i, SimpleGraph (Fin (n i))} {p : HubProfile n G}
  {i L : ℕ} {hT : (G i).IsTree} {j : Fin p.count} {fixed : Finset (Fin (n i))}
  {shift : Fin p.count → ℤ} {C E : ℤ}
  (tab : p.InitialOrdinaryTable i L hT j fixed shift C E)

noncomputable def active : Finset (Fin (n i)) := p.offHubVertices i \ tab.matched.toFinset

theorem active_subset : tab.active ⊆ p.offHubVertices i := Finset.sdiff_subset

theorem pairs_outside_light (hg : p.hubs i j ∈ skeletonVertices (G i)) {v : Fin (n i)}
    (hv : v ∈ tab.unmatched ++ tab.matched) :
    v ∉ p.lightAmbient i L (g := p.hubs i j) hT := by
  obtain ⟨u,hu,hl⟩ := (tab.pairInventory v).mp hv
  intro h
  rcases Finset.mem_union.mp h with h|h
  · exact leaf_outside_skeleton hl ((p.core_mem_iff i _).mp h)
  · have hp := (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).2).2
    rw [parent_of_direct_leaf i hT hg (mem_directLeavesFinset.mpr hl)] at hp
    exact hp (Finset.mem_union_right _ hu)

theorem light_active (hg : p.hubs i j ∈ skeletonVertices (G i)) :
    p.lightAmbient i L (g := p.hubs i j) hT ⊆ tab.active := by
  intro v hv
  exact Finset.mem_sdiff.mpr ⟨p.lightAmbient_subset_offHub i L hT hg hv,fun he =>
    tab.pairs_outside_light hg (List.mem_append_right _ (List.mem_toFinset.mp he)) hv⟩

theorem active_mem (hg : p.hubs i j ∈ skeletonVertices (G i)) {v : Fin (n i)} (hv : v ∈ tab.active) :
    v ∈ p.lightAmbient i L (g := p.hubs i j) hT ∨ v ∈ tab.unmatched := by
  by_cases hc : v ∈ p.coreVertices i
  · exact Or.inl (Finset.mem_union_left _ hc)
  obtain ⟨hl,hp⟩ := p.parent_leaf i hT hg hc
  let u := (ParentDepth.ofTree hT (p.hubs i j)).parent v
  by_cases h : u ∈ p.distinguished i L
  · rcases Finset.mem_union.mp h with h|h
    · obtain ⟨k,_,he⟩ := Finset.mem_map.mp h
      have hLeaf : IsLeafAt (G i) v (p.hubs i k) := he.symm ▸ (show IsLeafAt (G i) v u from hl)
      exact ((Finset.mem_sdiff.mp (tab.active_subset hv)).2 (Finset.mem_biUnion.mpr
        ⟨k,Finset.mem_univ _,mem_directLeavesFinset.mpr hLeaf⟩)).elim
    · have hPair := (tab.pairInventory v).mpr ⟨_,h,hl⟩
      exact Or.inr ((List.mem_append.mp hPair).resolve_right (fun hm =>
        (Finset.mem_sdiff.mp hv).2 (List.mem_toFinset.mpr hm)))
  · exact Or.inl (Finset.mem_union_right _ (Finset.mem_filter.mpr
      ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hc⟩,Finset.mem_sdiff.mpr ⟨hp,h⟩⟩))

theorem rows_active (hg : p.hubs i j ∈ skeletonVertices (G i))
    (hFixed : fixed ⊆ p.coreVertices i) : ∀ v ∈ tab.rows.used, v ∈ tab.active := by
  intro v hv
  rcases (tab.use v).mp hv with h|h
  · exact tab.light_active hg (Finset.mem_union_left _ (hFixed h))
  · obtain ⟨u,hu,hl⟩ := (tab.pairInventory _).mp (List.mem_append_left _ h)
    exact Finset.mem_sdiff.mpr ⟨p.heavy_leaf_offHub _ _ hu hl,fun he =>
      (List.nodup_append.mp tab.pairKeys).2.2 _ h _ (List.mem_toFinset.mp he) rfl⟩

theorem fresh_in_light (hg : p.hubs i j ∈ skeletonVertices (G i)) {v : Fin (n i)}
    (hv : v ∈ p.lightAmbient i L (g := p.hubs i j) hT \ fixed) : v ∉ tab.rows.used := by
  intro h
  obtain ⟨hl,hf⟩ := Finset.mem_sdiff.mp hv
  exact tab.pairs_outside_light hg (List.mem_append_left _ (((tab.use v).mp h).resolve_left hf)) hl

theorem active_parent (hg : p.hubs i j ∈ skeletonVertices (G i))
    {v : Fin (n i)} (hv : v ∈ tab.active) :
    (ParentDepth.ofTree hT (p.hubs i j)).parent v ∈ tab.active := by
  rcases tab.active_mem hg hv with hl|hu
  · exact tab.light_active hg (p.lightAmbient_parent _ _ hT hg hl)
  · obtain ⟨u,hh,hLeaf⟩ := (tab.pairInventory v).mp (List.mem_append_left _ hu)
    rw [parent_of_direct_leaf i hT hg (mem_directLeavesFinset.mpr hLeaf)]
    exact tab.light_active hg (Finset.mem_union_left _ (Finset.mem_sdiff.mp (Finset.mem_filter.mp hh).1).1)

theorem reserve_card :
    tab.requests.reserve.card ≤ fixed.card + 1 := by
  refine (List.toFinset_card_le _).trans ?_
  rw [List.length_map]
  exact tab.repairCount

theorem unrepaired_parent (hClosed : ∀ v ∈ fixed, v ≠ p.hubs i j →
      (ParentDepth.ofTree hT (p.hubs i j)).parent v ∈ fixed)
    {v : Fin (n i)} (h : v ∈ tab.rows.temporary ∧ ¬ ∃ A ∈ tab.requests.claims, v ∈ A.edges) :
    (ParentDepth.ofTree hT (p.hubs i j)).parent v = p.hubs i j := by
  rw [tab.temporary,Finset.mem_union,List.mem_toFinset,tab.restorations] at h
  have hu : v ∉ tab.unmatched := fun he => h.2 (.inr he)
  obtain ⟨hn,hf⟩ := Finset.mem_erase.mp (h.1.resolve_right hu)
  by_contra he
  exact h.2 (.inl (Finset.mem_filter.mpr ⟨hf,hn,hClosed v hf hn,he⟩))

end HarmoniousTrees.Compact.HubProfile.InitialOrdinaryTable
