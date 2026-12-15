module

public import HarmoniousTrees.Compact.ReservoirImmediate
public import HarmoniousTrees.Compact.ReservoirLeafSelection
public import HarmoniousTrees.Compact.ReservoirLeafInventory

@[expose] public section

/-! Remove the selected return leaves from the nonhub leaf inventory.
Matched leaf pairs stay intact, and the remaining reserve is taken at each
provider after subtracting the selected graph leaves. -/

namespace HarmoniousTrees.Compact.ReservoirCoreSetup.RequestSeed

open GroupedRankPairs ProviderLayout

variable {V U : Type*} [Fintype V] [DecidableEq V] [DecidableEq U] {G : SimpleGraph V}
  [Fintype G.edgeSet] [DecidableRel G.Adj] {g : V}
variable {O : RootedOrientation G g} {hTree : G.IsTree}
variable {hubs candidates : Finset V} {hubLabel : V → ℤ} {Q I B : ℕ}
variable {rank : {v : V // v ∉ hubs} ≃ Rank I}
variable (core : ReservoirCoreSetup O hTree hubs candidates hubLabel (Q : ℤ) I B rank)
variable {available : V → Finset U} (seed : core.RequestSeed available)
variable {M : ℕ} (layout : RequestLayout core seed M)

noncomputable def nonhubLeaves (_core : ReservoirCoreSetup O hTree hubs candidates hubLabel (Q : ℤ) I B rank) : List U :=
  (Finset.Icc 1 I : Finset ℕ).toList.flatMap (fun i => (rankedCoreChildLists O available rank i).leafChildren)

theorem nonhubLeaves_mem (w : U) : w ∈ nonhubLeaves core (available := available) ↔ ∃ v ∉ hubs, w ∈ available v := by
  classical
  constructor
  · intro hw
    obtain ⟨i, hi, hIn⟩ := List.mem_flatMap.mp hw
    let r : Rank I := ⟨i, Finset.mem_toList.mp hi⟩
    let v := rank.symm r
    refine ⟨v.val, v.property, ?_⟩
    have hi' : i ∈ Finset.Icc 1 I := Finset.mem_toList.mp hi
    rw [rankedCoreChildLists, dite_eq_left hi'] at hIn
    exact Finset.mem_toList.mp hIn
  · rintro ⟨v, hv, hw⟩
    let r := rank ⟨v, hv⟩
    refine List.mem_flatMap.mpr ⟨r.val, Finset.mem_toList.mpr r.property, ?_⟩
    rw [rankedCoreChildLists, dite_eq_left r.property]
    change w ∈ (available (rank.symm (rank ⟨v,hv⟩)).val).toList
    rwa [Equiv.symm_apply_apply, Finset.mem_toList]

theorem residual_nonhub_inventory (extended : Finset core.providers) (guardParent : V) (hGuardHub : guardParent ∈ hubs)
    (owner : U → V) (hOwner : ∀ v w, w ∈ available v → owner w = v) {nSpecial nGuards : ℕ}
    (chosen : RouteDemands core seed extended nSpecial nGuards ↪ U)
    (hDirect : ∀ d : directLeavesSet core seed, chosen (.inr d) = d.val)
    (hReserve : ∀ d : ProviderDemands core seed extended,
      chosen (.inl (.inl d)) ∈ reservedAt core (available := available) (providerDemandParent core seed layout extended d).val)
    (hChosen : ∀ d, chosen d ∈ available (routeDemandParent core seed layout extended guardParent owner d)) :
    let picked := (Finset.univ : Finset (RouteDemands core seed extended nSpecial nGuards)).map chosen
    let cycles := (matched core seed).flatMap MatchedChildren.cycleLeaves
    let rest := (unmatchedNonhubChildren core seed).filterMap MatchedChildren.leafVertex
    let reserves := (Finset.univ : Finset core.providers).toList.flatMap
      (fun v => (reservedAt core (available := available) v.val \ picked).toList)
    ((nonhubLeaves core (available := available)).filter (fun w => decide (w ∉ picked))).Perm
      (cycles ++ rest.filter (fun w => decide (w ∉ picked)) ++ reserves) := by
  classical
  intro picked cycles rest reserves
  let valid (w : U) := decide (w ∉ picked)
  let direct := (matched core seed).flatMap MatchedChildren.directLeaves
  let reserveBefore := (Finset.univ : Finset core.providers).toList.flatMap (fun v => (reservedAt core (available := available) v.val).toList)
  have hInventory := separated_nonhub_leaf_inventory core seed owner hOwner
  change (nonhubLeaves core (available := available)).Perm (direct ++ cycles ++
    (core.partition.grouped.pairs.attach.toList.flatMap (fun p => (seed.packing p).leftRest.filterMap MatchedChildren.leafVertex ++
      (seed.packing p).rightRest.filterMap MatchedChildren.leafVertex)) ++ reserveBefore) at hInventory
  have hRest : rest = core.partition.grouped.pairs.attach.toList.flatMap
      (fun p => (seed.packing p).leftRest.filterMap MatchedChildren.leafVertex ++ (seed.packing p).rightRest.filterMap MatchedChildren.leafVertex) := by
    simp only [rest, unmatchedNonhubChildren, List.filterMap_flatMap, List.filterMap_append]
  rw [← hRest] at hInventory
  have hDirectFilter : direct.filter valid = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro w hw
    let d : directLeavesSet core seed := ⟨w, List.mem_toFinset.mpr hw⟩
    have he : w ∈ picked := Finset.mem_map.mpr ⟨.inr d, Finset.mem_univ _, hDirect d⟩
    simp [valid, he]
  have hCycleFilter : cycles.filter valid = cycles := by
    apply List.filter_eq_self.mpr
    intro w hw
    apply decide_eq_true
    intro hp
    obtain ⟨m, hm, hmw⟩ := List.mem_flatMap.mp hw
    have hRole : m.left = .inr w ∨ m.right = .inr w := by
      cases m <;> simp [MatchedChildren.cycleLeaves, MatchedChildren.left, MatchedChildren.right] at hmw ⊢ <;> grind only
    have hNoReserve := matched_leaf_not_reserved core seed owner hOwner m hm w hRole
    have hAway := matched_owner_away_from_high_hubs core seed owner hOwner m hm
    have hAwayW : owner w ∉ insert core.high hubs := by rcases hRole with h | h <;> rw [h] at hAway <;> tauto
    obtain ⟨d, _, rfl⟩ := Finset.mem_map.mp hp
    rcases d with (d | d) | d
    · have he := hOwner _ _ (hChosen (.inl (.inl d)))
      exact hNoReserve (he.symm ▸ hReserve d)
    · apply hAwayW
      have he := hOwner _ _ (hChosen (.inl (.inr d)))
      rw [he]
      cases d with
      | inl d => exact Finset.mem_insert_self _ _
      | inr d => exact Finset.mem_insert_of_mem hGuardHub
    · rw [hDirect d] at hw
      exact (List.nodup_append.mp (matched_leaf_lists_nodup core seed owner hOwner)).2.2 d.val
        (List.mem_toFinset.mp d.property) d.val hw rfl
  have hReserveFilter : (reserveBefore.filter valid).Perm reserves := by
    rw [List.filter_flatMap]
    apply List.Perm.flatMap_left
    intro v _
    refine (List.perm_ext_iff_of_nodup ((Finset.nodup_toList _).filter _) (Finset.nodup_toList _)).mpr ?_
    intro w
    simp [valid, Finset.mem_sdiff]
  have hp := hInventory.filter valid
  simp only [List.filter_append, hDirectFilter, hCycleFilter, List.nil_append] at hp
  exact hp.trans (hReserveFilter.append_left _)

end HarmoniousTrees.Compact.ReservoirCoreSetup.RequestSeed
