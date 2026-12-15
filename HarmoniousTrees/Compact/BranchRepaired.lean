module

public import HarmoniousTrees.Compact.BranchPreparation
public import HarmoniousTrees.Compact.OrdinaryDomain
public import HarmoniousTrees.Compact.BranchFamily
public import HarmoniousTrees.Compact.GenuineRows
public import HarmoniousTrees.Compact.PlaceSchedule

@[expose] public section

/-! Finish the repair phase of the positive-layer case on the original
tree. All virtual edges are restored and every unused packet remains
available in its own bounded descendant set. -/

namespace HarmoniousTrees.Compact.HubProfile.InitialOrdinaryTable

open scoped Classical

variable {n : ℕ → ℕ} {G : ∀ i, SimpleGraph (Fin (n i))} {p : HubProfile n G}
  {i L : ℕ} {hT : (G i).IsTree} {j : Fin p.count} {fixed : Finset (Fin (n i))}
  {shift : Fin p.count → ℤ} {C E : ℤ}
  (tab : p.InitialOrdinaryTable i L hT j fixed shift C E)

def branchCost (K h r : ℕ) (C : ℤ) : ℤ :=
  let E := 2*((22*(11+h+r)+1 : ℕ):ℤ)+5*C
  max E (packetRepairCost (8*K) h r E)

set_option maxHeartbeats 1200000 in
theorem repair_siblings (hg : p.hubs i j ∈ skeletonVertices (G i))
    (hRoot : p.hubs i j ∈ fixed) (hFixed : fixed ⊆ p.coreVertices i)
    (hClosed : ∀ v ∈ fixed, v ≠ p.hubs i j →
      (ParentDepth.ofTree hT (p.hubs i j)).parent v ∈ fixed)
    (retained : Finset (Fin (n i))) (K saved : ℕ)
    (blocks : SiblingBlocks retained (ParentDepth.ofTree hT (p.hubs i j)).parent 8)
    (A : ReservedPlaces blocks.blocks tab.requests.claims.length saved)
    (hRet : ∀ v ∈ retained, v ∈ skeletonVertices (G i) ∧ v ∉ fixed ∧
      (ParentDepth.ofTree hT (p.hubs i j)).parent v ∈ fixed ∧
      ((ParentDepth.ofTree hT (p.hubs i j)).descendantSet v).card ≤ K ∧
      (ParentDepth.ofTree hT (p.hubs i j)).descendantSet v ⊆ p.lightAmbient i L (g := p.hubs i j) hT)
    (hDis : (retained : Set (Fin (n i))).PairwiseDisjoint
      (ParentDepth.ofTree hT (p.hubs i j)).descendantSet) :
    let D := ParentDepth.ofTree hT (p.hubs i j)
    ∃ branch : blocks.blocks → RetainedBranch D,
    ∃ P : PartialRows D.parent D.root, RoundPiece.Keeps tab.rows P ∧ P.Balanced 0 ∧
      (∀ v ∈ P.used, v ∈ tab.active) ∧ P.temporary = ∅ ∧
      (∀ a ∈ P.rows.map Prod.snd, |a| ≤ branchCost K tab.active.card tab.requests.reserve.card C) ∧
      Pairwise (fun a b => Disjoint (branch a).hull (branch b).hull) ∧
      (∀ b, (branch b).hull.card ≤ 8*K ∧ (branch b).hull ⊆ tab.active) ∧
      ∀ b, b ∉ Set.range A.repairs → ∃ F : FreePacket P,
        F.temporary = ∅ ∧ F.spare ∉ P.used ∧ F.taken ⊆ (branch b).hull ∧
        ∀ a ∈ F.rows.map Prod.snd, a ∈ P.rows.map Prod.snd := by
  intro D
  have hDepth (v) (hv : v ∈ fixed) (h : 0 < D.depth v) : D.parent v ∈ fixed := by
    apply hClosed v hv
    intro he
    change v = D.root at he
    rw [he,D.root_depth] at h
    omega
  obtain ⟨branch,hPair,hBranch⟩ := SiblingBlocks.branch_family hT _ retained fixed _ K blocks
    hRoot hDepth hRet hDis
  have hIn (b) : (branch b).hull ⊆ tab.active :=
    (hBranch b).2.2.trans (Finset.sdiff_subset.trans (tab.light_active hg))
  have hSite (b) := (tab.use _).mpr (Or.inl (hBranch b).1)
  let e := 2*((22*(11+tab.active.card+tab.requests.reserve.card)+1 : ℕ):ℤ)+5*C
  have hc : 0 ≤ C := (abs_nonneg _).trans (tab.rowMagnitude _ (tab.rows.value_mem_rows tab.rows.root_used))
  have hCe : C ≤ e := by
    dsimp only [e]
    omega
  have hSum (b) : 2*((22*(11+tab.active.card+tab.requests.reserve.card)+1 : ℕ):ℤ)+
      5*|tab.rows.value (branch b).site| ≤ e :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (tab.rowMagnitude _ (tab.rows.value_mem_rows (hSite b))) (by decide))
  obtain ⟨P,hKeep,hBal,hUse,hTmp,hBound,hReady⟩ := RetainedBranch.prepare_all branch hPair
    tab.rows tab.balanced tab.requests A.repairs tab.active (8*K) e (hc.trans hCe)
    (tab.rows_active hg hFixed) hIn (fun b _ hv => tab.fresh_in_light hg ((hBranch b).2.2 hv))
    hSite (fun b => (hBranch b).2.1) (fun a ha => (tab.rowMagnitude a ha).trans hCe)
    (fun a ha => ⟨(tab.repairMagnitude a ha).1.trans hCe,(tab.repairMagnitude a ha).2.trans hCe⟩) hSum
  have hActual (v) (hv : v ∈ P.temporary) : D.parent v = D.root :=
    tab.unrepaired_parent hClosed ((hTmp v).mp hv)
  let R := P.genuine hActual
  refine ⟨branch,R,hKeep,P.genuine_balance hActual hBal,hUse,rfl,hBound,hPair,
    fun b => ⟨(hBranch b).2.1,hIn b⟩,?_⟩
  intro b hb
  obtain ⟨F,hF,hSpare,hSub,hO⟩ := hReady b hb
  exact ⟨F.rebase R (fun _ hv => ⟨hv,rfl⟩) F.fresh,hF,hSpare,hSub,hO⟩

end HarmoniousTrees.Compact.HubProfile.InitialOrdinaryTable
