module

public import HarmoniousTrees.Compact.LightBranches
public import HarmoniousTrees.Compact.HeldRegions

@[expose] public section

/-! Attach each off-trunk vertex to its closest point of the trunk.
The side forests of disjoint windows are then disjoint weighted pieces. -/

namespace HarmoniousTrees.Compact.ParentDepth

variable {V : Type*} [Fintype V] [DecidableEq V] (P : ParentDepth V) {D : Finset V}

noncomputable def anchor (hD : P.root ∈ D) (v : V) : V :=
  P.ancestor (P.layer hD v) v

theorem anchor_mem (hD : P.root ∈ D) (v : V) : P.anchor hD v ∈ D :=
  P.layer_spec hD v

theorem anchor_fixed (hD : P.root ∈ D) {v : V} (hv : v ∈ D) : P.anchor hD v = v := by
  rw [anchor,(P.layer_zero_iff hD v).mpr hv]
  rfl

theorem anchor_parent (hD : P.root ∈ D) {v : V} (hv : v ∉ D) :
    P.anchor hD (P.parent v) = P.anchor hD v := by
  rw [anchor,anchor,P.ancestor_parent,P.layer_parent hD hv]

noncomputable def sideHull (hD : P.root ∈ D) (window : Finset V) : Finset V :=
  Finset.univ.filter (fun v => P.anchor hD v ∈ window)

theorem sideHull_disjoint (hD : P.root ∈ D) {A B : Finset V} (h : Disjoint A B) :
    Disjoint (P.sideHull hD A) (P.sideHull hD B) :=
  Finset.disjoint_left.mpr fun _ ha hb =>
    Finset.disjoint_left.mp h (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2

theorem held_inside_sideHull (hD : P.root ∈ D) {window fixed starts : Finset V}
    (hClosed : ∀ v ∈ D, 0 < P.depth v → P.parent v ∈ D)
    (hStarts : starts ⊆ P.sideHull hD window)
    (hBoundary : ∀ v ∈ D, P.parent v ∈ window → v ∉ window → v ∈ fixed) :
    P.heldRegion fixed starts ⊆ (P.sideHull hD window : Set V) := by
  apply P.heldRegion_subset (fun v hv => hStarts hv)
  intro v hPos hf hp
  have hp' := (Finset.mem_filter.mp hp).2
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  by_cases h : v ∈ D
  · have hPar := hClosed v h hPos
    rw [P.anchor_fixed hD hPar] at hp'
    rw [P.anchor_fixed hD h]
    exact not_not.mp (fun hn => hf (hBoundary v h hp' hn))
  · rwa [← P.anchor_parent hD h]

theorem sideHull_in_lightPool (hD : P.root ∈ D) {core distinguished leaves window : Finset V}
    (hCore : D ⊆ core) (hDist : distinguished ⊆ D)
    (hWindow : Disjoint window distinguished)
    (hLeaf : ∀ v, v ∉ core → v ∈ leaves ∧ P.parent v ∈ core) :
    P.sideHull hD window ⊆ P.lightPool core distinguished leaves := by
  intro v hv
  by_cases hc : v ∈ core
  · exact Finset.mem_union_left _ hc
  · obtain ⟨hLv,hPc⟩ := hLeaf v hc
    have hd : v ∉ D := fun hd => hc (hCore hd)
    have hP : P.parent v ∉ distinguished := by
      intro hd'
      have hV := (Finset.mem_filter.mp hv).2
      rw [← P.anchor_parent hD hd,P.anchor_fixed hD (hDist hd')] at hV
      exact Finset.disjoint_left.mp hWindow hV hd'
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hLv,Finset.mem_sdiff.mpr ⟨hPc,hP⟩⟩)

theorem bounded_side_hulls {Site : Type*} (hD : P.root ∈ D)
    (sites : Finset Site) (window : Site → Finset V) (ambient : Finset V) (K : ℕ)
    (hDis : (sites : Set Site).PairwiseDisjoint window)
    (hAmbient : ∀ a ∈ sites, P.sideHull hD (window a) ⊆ ambient)
    (hSize : 2*ambient.card ≤ (K+1)*sites.card) :
    ∃ retained : Finset Site, retained ⊆ sites ∧ sites.card ≤ 2*retained.card ∧
      ∀ a ∈ retained, (P.sideHull hD (window a)).card ≤ K := by
  classical
  let retained := sites.filter (fun a => (P.sideHull hD (window a)).card ≤ K)
  have hHullDis : (sites : Set Site).PairwiseDisjoint (fun a => P.sideHull hD (window a)) := by
    intro a ha b hb hNe
    exact P.sideHull_disjoint hD (hDis ha hb hNe)
  exact ⟨retained,Finset.filter_subset _ _,
    card_small_pieces_in sites (fun a => P.sideHull hD (window a)) ambient K hHullDis hAmbient hSize,
    fun a ha => (Finset.mem_filter.mp ha).2⟩

end HarmoniousTrees.Compact.ParentDepth
