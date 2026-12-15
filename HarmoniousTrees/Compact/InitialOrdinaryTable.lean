module

public import HarmoniousTrees.Compact.HeavyLeafPlan
public import HarmoniousTrees.Compact.FixedClaimTable

@[expose] public section

/-! Perform the first complete graph phase on any selected fixed trunk
set. Its rows consist of the fixed nonleaves and the unmatched heavy-leaf
chain, and it prepares every distinct repair request. -/

namespace HarmoniousTrees.Compact.HubProfile

open RankedAffine
open scoped BigOperators Classical

variable {n : ℕ → ℕ} {G : ∀ i, SimpleGraph (Fin (n i))} (p : HubProfile n G)

theorem heavy_disjoint_hubs (i L : ℕ) : Disjoint (p.heavy i L) (p.hubVertices i) :=
  Finset.disjoint_left.mpr (fun _ hv hh => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).2 hh)

theorem heavy_leaf_offHub (i L : ℕ) {v u : Fin (n i)} (hu : u ∈ p.heavy i L) (hv : IsLeafAt (G i) v u) :
    v ∈ p.offHubVertices i := by
  apply Finset.mem_sdiff.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  rintro h
  obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp h
  have hEq : p.hubs i j = u := hv.2 _ (mem_directLeavesFinset.mp hj).1
  exact Finset.disjoint_left.mp (p.heavy_disjoint_hubs i L) hu
    (hEq ▸ Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩)

theorem removed_heavy_leaves_bound (i L : ℕ) :
    (removedHubLeaves (G i) (p.heavy i L)).card ≤ (p.offHubVertices i).card :=
  Finset.card_le_card (fun _ h => by
    obtain ⟨u,hu,hv⟩ := Finset.mem_biUnion.mp h
    exact p.heavy_leaf_offHub i L hu (mem_directLeavesFinset.mp hv))

noncomputable def orientationChild (i : ℕ) (hT : (G i).IsTree) (g : Fin (n i)) :
    (G i).edgeSet → Fin (n i) :=
  fun e => ((RootedOrientation.ofTree hT g).edgeEquiv hT).symm e |>.val

theorem orientationChild_mem (i : ℕ) (hT : (G i).IsTree) (g : Fin (n i)) (e : (G i).edgeSet) :
    orientationChild i hT g e ∈ e.val := by
  let O := RootedOrientation.ofTree hT g
  let v := (O.edgeEquiv hT).symm e
  have h : O.edgeFromChild v = e := (O.edgeEquiv hT).apply_symm_apply e
  change v.val ∈ e.val
  rw [← h]
  exact Sym2.mem_iff.mpr (Or.inl rfl)

structure InitialOrdinaryTable (i L : ℕ) (hT : (G i).IsTree) (rootIndex : Fin p.count)
    (fixed : Finset (Fin (n i))) (hubShift : Fin p.count → ℤ) (bound pairBound : ℤ) where
  rows : PartialRows (ParentDepth.ofTree hT (p.hubs i rootIndex)).parent (p.hubs i rootIndex)
  requests : FixedRepair.Requests rows
  unmatched : List (Fin (n i))
  matched : List (Fin (n i))
  pairShifts : List ℤ
  balanced : rows.Balanced 0
  use : ∀ v, v ∈ rows.used ↔ v ∈ fixed ∨ v ∈ unmatched
  hubValues : ∀ j, rows.value (p.hubs i j) = hubShift j
  pairKeys : (unmatched ++ matched).Nodup
  pairInventory : ∀ v, v ∈ unmatched ++ matched ↔ ∃ u ∈ p.heavy i L, IsLeafAt (G i) v u
  pairValues : matched.map (rows.value ∘ (ParentDepth.ofTree hT (p.hubs i rootIndex)).parent) =
    (pairShifts.map (fun a => [a,-a])).flatten
  pairMagnitude : ∀ a ∈ pairShifts, 0 < a ∧ a ≤ pairBound
  repairCount : requests.claims.length ≤ fixed.card+1
  repairMagnitude : ∀ A ∈ requests.claims, |A.output| ≤ bound ∧ |A.input| ≤ bound
  rowMagnitude : ∀ a ∈ rows.rows.map Prod.snd, |a| ≤ bound
  temporary : rows.temporary = fixed.erase (p.hubs i rootIndex) ∪ unmatched.toFinset
  restorations : ∀ v, (∃ A ∈ requests.claims, v ∈ A.edges) ↔
    v ∈ FixedRepair.sites (ParentDepth.ofTree hT (p.hubs i rootIndex)).parent (p.hubs i rootIndex) fixed ∨
      v ∈ unmatched

theorem exists_initial_ordinary_table (i L : ℕ) (hT : (G i).IsTree) (j : Fin p.count)
    (hG : p.hubs i j ∈ skeletonVertices (G i)) (fixed : Finset (Fin (n i)))
    (hFixed : fixed ⊆ p.coreVertices i) (hContains : p.distinguished i L ⊆ fixed)
    (initial : RankedPartial (p.hubs i j) (orientationChild i hT (p.hubs i j))
      (p.hubVertices i) (p.hubVertices i) ∅)
    (C : ℕ) (hC : ∀ j', |initial.label (p.hubs i j')| ≤ (C:ℤ)) :
    let h := (p.offHubVertices i).card
    let B := (ordinaryMagnitudeBound p.count 0+C : ℕ)
    Nonempty (InitialOrdinaryTable p i L hT j fixed (initial.label ∘ p.hubs i)
      (((5*B)*h+1 : ℕ):ℤ) ((B*h : ℕ):ℤ)) := by
  classical
  intro h B
  let root := p.hubs i j
  let D := ParentDepth.ofTree hT root
  let O := RootedOrientation.ofTree hT root
  have hg : root ∈ p.hubVertices i := Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩
  have hHubs : p.hubVertices i ⊆ fixed := fun _ hv => hContains (Finset.mem_union_left _ hv)
  have hHeavy : p.heavy i L ⊆ fixed := fun _ hv => hContains (Finset.mem_union_right _ hv)
  have hRoot := hHubs hg
  have hSize : fixed.card ≤ h := Finset.card_le_card (hFixed.trans (p.core_subset_offHub i))
  have hPos : 1 ≤ h := Finset.card_pos.mpr ⟨root,p.core_subset_offHub i (hFixed hRoot)⟩
  obtain ⟨R,leaves,hKeep,hMagnitude,hPairMagnitude,hSum⟩ := exists_heavy_leaf_plan hT.isAcyclic hg
    hHubs hHeavy (p.heavy_disjoint_hubs i L) (orientationChild_mem i hT root)
    D.parent (fun u v hv _ => parent_of_direct_leaf i hT hG (mem_directLeavesFinset.mpr hv)) initial
  have hLeafShape (v : Fin (n i)) (hv : v ∈ leaves.unmatched ++ leaves.matched) :
      v ∉ fixed ∧ D.parent v ∈ fixed := by
    obtain ⟨u,hu,hv⟩ := (leaves.covers v).mp hv
    refine ⟨fun h => leaf_outside_skeleton hv ((p.core_mem_iff i v).mp (hFixed h)),?_⟩
    rw [parent_of_direct_leaf i hT hG (mem_directLeavesFinset.mpr hv)]
    exact hHeavy hu
  have hMag (v : Fin (n i)) (hv : v ∈ fixed) : |R.label v| ≤ (B*h : ℕ) := by
    by_cases hV : v ∈ p.hubVertices i
    · obtain ⟨j',_,rfl⟩ := Finset.mem_map.mp hV
      rw [hKeep _ hV]
      have hm : C ≤ B*h := (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_right _ hPos)
      exact (hC j').trans (Int.ofNat_le.mpr hm)
    · have hh := hMagnitude v hv hV
      rw [p.hubVertices_card] at hh
      exact hh.trans (by exact_mod_cast Nat.mul_le_mul (Nat.le_add_right _ _) hSize)
  let parent := D.parent
  let chainShifts := leaves.unmatched.map (R.label ∘ parent)
  obtain ⟨start,S,hInitial,hBal,hDom,hCount,hRestore,hBounds,hSpan,hTemp⟩ :=
    FixedRepair.prepare_claims R hRoot O (fun v => ParentDepth.ofTree_parent_eq hT v.property)
      leaves.unmatched (List.nodup_append.mp leaves.keys).1
      (fun v hv => (hLeafShape v (List.mem_append_left _ hv)).1)
      (fun v hv => (hLeafShape v (List.mem_append_left _ hv)).2)
      leaves.positiveUnmatched (B*h : ℕ) (by positivity) hMag
  have hChainBound : chainShifts.sum ≤ 3*((B*h:ℕ):ℤ) := by
    have hh := p.removed_heavy_leaves_bound i L
    rw [p.hubVertices_card] at hSum
    have hC' : (ordinaryMagnitudeBound p.count 0 : ℝ) ≤ B := by
      exact_mod_cast Nat.le_add_right (ordinaryMagnitudeBound p.count 0) C
    have hH : ((removedHubLeaves (G i) (p.heavy i L)).card : ℝ) ≤ h := by exact_mod_cast hh
    have hM := mul_le_mul hC' hH (by positivity) (by positivity)
    have hReal : (chainShifts.sum:ℝ) ≤ 3*((B*h:ℕ):ℝ) := by
      rw [Nat.cast_mul]
      change (chainShifts.sum:ℝ) ≤ _ at hSum
      linarith only [hSum,hM]
    exact_mod_cast hReal
  have hBound : 2*((B*h:ℕ):ℤ)+1+chainShifts.sum ≤ (((5*B)*h+1 : ℕ):ℤ) := by
    push_cast at hChainBound ⊢
    linarith
  have hPairB : leaves.magnitudeBound ≤ ((B*h:ℕ):ℤ) := by
    rw [hPairMagnitude,p.hubVertices_card]
    exact_mod_cast Nat.mul_le_mul (Nat.le_add_right _ _) hSize
  have hValue (v : Fin (n i)) (hv : v ∈ fixed) : start.value v = R.label v :=
    (hInitial _ ((fixedRows_used R hRoot parent v).mpr hv)).2.trans (fixedRows_value R hRoot parent hv)
  have hPairs : leaves.matched.map (start.value ∘ parent) = (leaves.magnitudes.map (fun a => [a,-a])).flatten := by
    rw [← leaves.matchedShifts]
    exact List.map_congr_left (fun v hv => hValue _ (hLeafShape v (List.mem_append_right _ hv)).2)
  refine ⟨⟨start,S,leaves.unmatched,leaves.matched,leaves.magnitudes,hBal,hDom,?_,leaves.keys,
    leaves.covers,hPairs,?_,hCount,?_,?_,hTemp,hRestore⟩⟩
  · intro j'
    have hIn : p.hubs i j' ∈ p.hubVertices i := Finset.mem_map.mpr ⟨j',Finset.mem_univ _,rfl⟩
    exact (hValue _ (hHubs hIn)).trans (hKeep _ hIn)
  · intro a ha
    exact ⟨(leaves.magnitudesBounds a ha).1,(leaves.magnitudesBounds a ha).2.trans hPairB⟩
  · intro A hA
    exact ⟨(hBounds A hA).1.trans hBound,(hBounds A hA).2.trans hBound⟩
  · intro a ha
    exact (hSpan a ha).trans hBound

end HarmoniousTrees.Compact.HubProfile
