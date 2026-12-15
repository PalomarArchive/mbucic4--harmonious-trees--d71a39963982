module

public import HarmoniousTrees.Compact.BranchSizes
public import HarmoniousTrees.Compact.BranchCosts
public import HarmoniousTrees.Compact.BranchFinish
public import HarmoniousTrees.Compact.OrdinaryPairRestore

@[expose] public section

/-! The finite sibling-block case, with a common interface to its
single-hub and multi-hub conclusions. -/

namespace HarmoniousTrees.Compact.HubProfile

open scoped Classical

attribute [local irreducible] ordinaryDepth ordinaryDenominator

variable {n : ℕ → ℕ} {G : ∀ i, SimpleGraph (Fin (n i))} (p : HubProfile n G)

structure SiblingPlan (i L : ℕ) (hT : (G i).IsTree) (j : Fin p.count)
    (shift : Fin p.count → ℤ) (B K saved : ℕ) where
  hg : p.hubs i j ∈ skeletonVertices (G i)
  fixed : Finset (Fin (n i))
  trunk : Finset (Fin (n i))
  gTrunk : p.hubs i j ∈ trunk
  trunkFixed : trunk ⊆ fixed
  inCore : fixed ⊆ p.coreVertices i
  contains : p.distinguished i L ⊆ fixed
  closed : ∀ v ∈ fixed, v ≠ p.hubs i j → (ParentDepth.ofTree hT (p.hubs i j)).parent v ∈ fixed
  depth : ∀ v, (ParentDepth.ofTree hT (p.hubs i j)).layer gTrunk v ≤ ordinaryDepth+1
  tab : p.InitialOrdinaryTable i L hT j fixed shift
    (((5*B)*(p.offHubVertices i).card+1 : ℕ):ℤ) ((B*(p.offHubVertices i).card : ℕ):ℤ)
  retained : Finset (Fin (n i))
  blocks : SiblingBlocks retained (ParentDepth.ofTree hT (p.hubs i j)).parent 8
  A : ReservedPlaces blocks.blocks tab.requests.claims.length saved
  eligible : ∀ v ∈ retained, v ∈ skeletonVertices (G i) ∧ v ∉ fixed ∧
    (ParentDepth.ofTree hT (p.hubs i j)).parent v ∈ fixed ∧
    ((ParentDepth.ofTree hT (p.hubs i j)).descendantSet v).card ≤ K ∧
    (ParentDepth.ofTree hT (p.hubs i j)).descendantSet v ⊆ p.lightAmbient i L (g := p.hubs i j) hT
  disjoint : (retained : Set (Fin (n i))).PairwiseDisjoint (ParentDepth.ofTree hT (p.hubs i j)).descendantSet
  d : ℕ
  many : d ≤ 800*A.remaining.card
  large : batchesDivisor ordinaryDepth 800 ≤ d
  core : (p.coreVertices i).card ≤ 2*ordinaryDenominator*d
  small : d ≤ (p.offHubVertices i).card

namespace SiblingPlan

variable {p} {i L B K saved : ℕ} {hT : (G i).IsTree} {j : Fin p.count}
  {shift : Fin p.count → ℤ} (S : p.SiblingPlan i L hT j shift B K saved)

noncomputable def height : ℤ :=
  InitialOrdinaryTable.branchCost K S.tab.active.card S.tab.requests.reserve.card
    (((5*B)*(p.offHubVertices i).card+1 : ℕ):ℤ)

theorem height_nonneg : 0 ≤ S.height := InitialOrdinaryTable.branchCost_nonneg _ _ _ (by positivity)

include S in
theorem positive : 0 < (p.offHubVertices i).card :=
  Finset.card_pos.mpr ⟨_,p.core_subset_offHub i (S.inCore (S.trunkFixed S.gTrunk))⟩

theorem reserve_size : S.tab.requests.reserve.card ≤ (p.offHubVertices i).card+1 :=
  S.tab.reserve_card.trans (Nat.add_le_add_right
    (Finset.card_le_card (S.inCore.trans (p.core_subset_offHub i))) 1)

theorem heavy_fixed : p.heavy i L ⊆ S.fixed := fun _ hv => S.contains (Finset.mem_union_right _ hv)

theorem hub_fixed (a : Fin p.count) : p.hubs i a ∈ S.fixed :=
  S.contains (Finset.mem_union_left _ (Finset.mem_map.mpr ⟨a,Finset.mem_univ _,rfl⟩))

structure Repaired where
  branch : S.blocks.blocks → RetainedBranch (ParentDepth.ofTree hT (p.hubs i j))
  P : PartialRows (ParentDepth.ofTree hT (p.hubs i j)).parent (p.hubs i j)
  kept : RoundPiece.Keeps S.tab.rows P
  balanced : P.Balanced 0
  domain : ∀ v ∈ P.used, v ∈ S.tab.active
  actual : P.temporary = ∅
  bound : ∀ x ∈ P.rows.map Prod.snd, |x| ≤ S.height
  disjoint : Pairwise (fun a b => Disjoint (branch a).hull (branch b).hull)
  hull : ∀ a, (branch a).hull.card ≤ 8*K ∧ (branch a).hull ⊆ S.tab.active
  ready : ∀ a, a ∉ Set.range S.A.repairs → ∃ F : FreePacket P,
    F.temporary = ∅ ∧ F.spare ∉ P.used ∧ F.taken ⊆ (branch a).hull ∧
    ∀ x ∈ F.rows.map Prod.snd, x ∈ P.rows.map Prod.snd
  batches : ℕ
  count : (ordinaryDepth+1)*batches*3 ≤ S.A.remaining.card
  cost : (ordinaryDepth+1)*batches ≤ (p.offHubVertices i).card
  capacity : (S.tab.active \ P.used.toFinset).card ≤ batches*ordinaryCapacity 800 L

theorem repair : Nonempty S.Repaired := by
  obtain ⟨br,P,hKeep,hBal,hUse,hTemp,hBound,hPair,hHull,hReady⟩ := S.tab.repair_siblings S.hg
    (S.trunkFixed S.gTrunk) S.inCore S.closed S.retained K saved S.blocks S.A S.eligible S.disjoint
  obtain ⟨b,hCount,hCost,hCap⟩ := choose_batch_count (R := (L+1)*(2*ordinaryDenominator))
    ordinaryDepth (by decide : 0 < 800) S.large S.many
  exact ⟨⟨br,P,hKeep,hBal,hUse,hTemp,hBound,hPair,hHull,hReady,b,hCount,hCost.trans S.small,
    (S.tab.unassigned_bound S.hg hKeep S.core).trans hCap⟩⟩

end SiblingPlan
end HarmoniousTrees.Compact.HubProfile
