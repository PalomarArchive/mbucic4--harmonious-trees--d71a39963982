module

public import HarmoniousTrees.Compact.ReservoirPreparedPaths
public import HarmoniousTrees.Compact.BatchLeaves

@[expose] public section

/-! An exact inventory of the eight leaves requested by each pair of
prepared two-digit paths. -/

namespace HarmoniousTrees.Compact.ReservoirCoreSetup.RequestSeed

open GroupedRankPairs ProviderLayout

variable {V Leaf : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [Fintype G.edgeSet] [DecidableRel G.Adj] {g : V}
variable {O : RootedOrientation G g} {hTree : G.IsTree}
variable {hubs candidates : Finset V} {hubLabel : V → ℤ} {Q I B : ℕ}
variable {rank : {v : V // v ∉ hubs} ≃ Rank I}
variable (core : ReservoirCoreSetup O hTree hubs candidates hubLabel (Q : ℤ) I B rank)
variable {available : V → Finset Leaf} (seed : core.RequestSeed available)

noncomputable abbrev AllocatedRequest := (Finset.univ : Finset (RequestIndex core seed))

noncomputable def allocatedRequests : List (AllocatedRequest core seed) := (Finset.univ : Finset (AllocatedRequest core seed)).toList

theorem allocatedRequests_exact : (allocatedRequests core seed).Nodup ∧ ∀ r, r ∈ allocatedRequests core seed :=
  ⟨Finset.nodup_toList _, fun r => Finset.mem_toList.mpr (Finset.mem_univ r)⟩

theorem prepared_digit_requests {M : ℕ} (layout : RequestLayout core seed M) [Nonempty (Batch core layout)]
    {guard initial : ℤ} (paths : PreparedPaths core seed layout guard initial) (values : Batch core layout → ℤ) :
    let keys := allocatedRequests core seed
    let demands := keys.flatMap ProviderAllocation.requestLeafDemands
    let label := integerLabel core layout values
    let slot := vertexSlots core layout
    let byRequest := fun r : AllocatedRequest core seed =>
      ((paths.path r.val true).leafRoute values).arrows ++ ((paths.path r.val false).leafRoute values).arrows
    demands.Nodup ∧ (∀ d, d ∈ demands) ∧
      ((keys.flatMap byRequest).map (fun a => a.2 - a.1)).Perm
        (demands.map (fun d => label (layout.allocation.batchLeafParent slot d).val)) := by
  intro keys demands label slot byRequest
  have hKeys := allocatedRequests_exact core seed
  have hDemands := ProviderAllocation.all_requestLeafDemands keys hKeys.1 hKeys.2
  refine ⟨hDemands.1, hDemands.2, ?_⟩
  unfold label
  rw [integerLabel_eq_coreLabel core layout values]
  exact layout.allocation.all_return_pairs_use_reserved_leaves slot core.fixed.label values keys
    (fun r => paths.path r.val) (fun r s => paths.firstBatch r.val s) (fun r s => paths.secondBatch r.val s)
    (fun r => paths.opposite r.val)

end HarmoniousTrees.Compact.ReservoirCoreSetup.RequestSeed
