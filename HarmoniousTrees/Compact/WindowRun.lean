module

public import HarmoniousTrees.Compact.WindowExecution
public import HarmoniousTrees.Compact.BranchFromLayer

@[expose] public section

/-! A dominant trunk supplies the scheduled, repaired table and one
complete family of closing groups at every depth. -/

namespace HarmoniousTrees.Compact

theorem ParentDepth.short_subset {V : Type*} [Fintype V] [DecidableEq V] (Q : ParentDepth V)
    {D H : Finset V} (hs : Q.root ∈ Q.splitVertices D H)
    (hH : H ⊆ D) (hd : ∀ v ∈ D, 0 < Q.depth v → Q.parent v ∈ D) :
    Q.fixedShort hs ⊆ D := by
  apply Finset.union_subset
  · exact Finset.union_subset (Finset.union_subset hH (Finset.filter_subset _ _))
      (Finset.filter_subset _ _)
  · intro v hv
    obtain ⟨u,hu,hh⟩ := Finset.mem_biUnion.mp hv
    exact Finset.mem_of_mem_erase (Q.run_subset hs hd
      (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1 hh)

namespace HubProfile

open scoped Classical

attribute [local irreducible] ordinaryDepth ordinaryDenominator

variable {n : ℕ → ℕ} {G : ∀ i, SimpleGraph (Fin (n i))} (p : HubProfile n G)

structure WindowRun (i L : ℕ) (hT : (G i).IsTree) (j : Fin p.count)
    (shift : Fin p.count → ℤ) (B K s : ℕ) where
  hg : p.hubs i j ∈ skeletonVertices (G i)
  fixed : Finset (Fin (n i))
  trunk : Finset (Fin (n i))
  gTrunk : p.hubs i j ∈ trunk
  inCore : fixed ⊆ p.coreVertices i
  contains : p.distinguished i L ⊆ fixed
  depth : ∀ v, (ParentDepth.ofTree hT (p.hubs i j)).layer gTrunk v ≤ ordinaryDepth+1
  tab : p.InitialOrdinaryTable i L hT j fixed shift
    (((5*B)*(p.offHubVertices i).card+1 : ℕ):ℤ) ((B*(p.offHubVertices i).card : ℕ):ℤ)
  P : PartialRows (ParentDepth.ofTree hT (p.hubs i j)).parent (p.hubs i j)
  kept : RoundPiece.Keeps tab.rows P
  balanced : P.Balanced 0
  domain : ∀ v ∈ P.used, v ∈ tab.active
  bound : ∀ x ∈ P.rows.map Prod.snd, |x| ≤ windowCost K tab.active.card tab.requests.reserve.card
    (((5*B)*(p.offHubVertices i).card+1 : ℕ):ℤ)
  batches : ℕ
  cost : (ordinaryDepth+1)*batches ≤ (p.offHubVertices i).card
  capacity : (tab.active \ P.used.toFinset).card ≤ batches*ordinaryCapacity (windowRatio K) L
  ready : WindowReady (Fin (ordinaryDepth+1) × Fin batches)
    (ParentDepth.ofTree hT (p.hubs i j)) P tab.active trunk s K

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 8000 in
theorem prepare_window_run {i L : ℕ} {hT : (G i).IsTree} {j : Fin p.count}
    {shift : Fin p.count → ℤ} {B s : ℕ}
    (h : p.WindowAllocated i L hT j shift B s
      (batchesDivisor ordinaryDepth (windowRatio (ordinaryHullLimit L)))) :
    Nonempty (p.WindowRun i L hT j shift B (ordinaryHullLimit L) s) := by
  letI : Fintype (skeletonVertices (G i)) := Fintype.ofFinite _
  obtain ⟨hHub,H,ends,hH,hLayers,hCore,hLarge,ret,hs,tab,A,hSub,hMany,hHull,hDis⟩ := h
  let g := p.hubs i j
  let P := ParentDepth.ofTree hT g
  let closed := ParentDepth.ofTree_skeleton_closed hT (hHub j)
  let Q := ParentDepth.skeletonOrientation hT (hHub j)
  let D := Q.trunk H ends
  let K := ordinaryHullLimit L
  have hHD : H ⊆ D := fun _ hv => Q.terminals_in_trunk (Finset.mem_union_left _ hv)
  have hHg : Q.root ∈ H := (hH _).mpr (Finset.mem_union_left _ (Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩))
  have hD : Q.root ∈ D := hHD hHg
  have hDC (v) (hv : v ∈ D) (hd : 0 < Q.depth v) : Q.parent v ∈ D := Q.trunk_parent hv hd
  let trunk := D.image Subtype.val
  let fixed := (Q.fixedShort hs).image Subtype.val
  have hg : P.root ∈ trunk := Finset.mem_image_of_mem Subtype.val hD
  have hFixed : fixed ⊆ trunk := Finset.image_subset_image (Q.short_subset hs hHD hDC)
  have hTrunk : trunk ⊆ p.coreVertices i := by
    intro v hv
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hv
    exact (p.core_mem_iff i _).mpr x.property
  have hClosed (v) (hv : v ∈ trunk) (hd : 0 < P.depth v) : P.parent v ∈ trunk := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_image_of_mem Subtype.val (hDC x hx hd)
  have hDist : p.distinguished i L ⊆ fixed := by
    intro v hv
    let x : skeletonVertices (G i) := ⟨v,(p.core_mem_iff i _).mp
      (p.distinguished_subset_core i L hHub hv)⟩
    have hSplit : x ∈ Q.splitVertices D H :=
      Finset.mem_union_left _ (Finset.mem_union_left _ ((hH x).mpr hv))
    exact Finset.mem_image_of_mem Subtype.val (Finset.mem_union_left _ hSplit)
  have hSmall : D.card ≤ (p.offHubVertices i).card := by
    have hLe := Finset.card_le_card (hTrunk.trans (p.core_subset_offHub i))
    rwa [show trunk.card = D.card from Finset.card_image_of_injective _ Subtype.val_injective] at hLe
  obtain ⟨b,hCount,hCost,hCapacity⟩ := choose_window_batches
    (R := (L+1)*(2*ordinaryDenominator)) ordinaryDepth hLarge hMany
  let J := Fin (ordinaryDepth+1) × Fin b
  have hc : (K+1)*(Fintype.card (J × Fin 3)*3) ≤ A.remaining.card := by
    simpa only [J,Fintype.card_prod,Fintype.card_fin] using hCount
  let path := fun a : ret => P.fullPathPlace (hHub j) closed hs (hSub a.property)
  have hw (a) : (path a).windowSites = P.fullWindow (hHub j) closed a.val :=
    P.windowSites_eq_fullWindow (hHub j) closed hs (hSub a.property)
  have hd : Pairwise (fun a b => Disjoint (path a).windowSites (path b).windowSites) := by
    intro a b hab
    rw [hw,hw]
    exact hDis a.property b.property (fun he => hab (Subtype.ext he))
  have hSite (a) : WindowSite P hg (path a) :=
    P.plan_site (hHub j) closed hs hDC hD (ParentDepth.ofTree_root_parent hT) (hSub a.property)
  have hHulls (a) : (P.sideHull hg (path a).windowSites).card ≤ K ∧
      P.sideHull hg (path a).windowSites ⊆ p.lightAmbient i L (g := g) hT := by
    rw [hw]
    exact hHull _ a.property
  obtain ⟨w,e,cut,hLong,hB⟩ := A.select_windows path hd hSite (fun a => (hHulls a).1) hc
  obtain ⟨U,hU,gap,hGap⟩ := P.partition_plan (hHub j) closed hs hDC hHD hSub e cut
  letI : Fintype U := hU
  let m := fun a => (⟨path (e a),cut a⟩ : MarkedPath P.parent)
  obtain ⟨R,hKeep,hBal,hUse,hBound,⟨hReady⟩⟩ := tab.execute_windows (hHub j) hFixed hTrunk hg hClosed
    m hLong (fun j => Classical.choice (hB j)) gap hGap (fun a => hSite (e a)) (fun a => hHulls (e a))
  exact ⟨⟨hHub j,fixed,trunk,hg,hFixed.trans hTrunk,hDist,hLayers,tab,R,hKeep,hBal,hUse,hBound,
    b,hCost.trans hSmall,(tab.unassigned_bound (hHub j) hKeep hCore).trans hCapacity,hReady⟩⟩

end HubProfile
end HarmoniousTrees.Compact
