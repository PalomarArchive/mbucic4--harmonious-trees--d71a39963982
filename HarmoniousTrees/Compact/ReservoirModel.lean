module

public import HarmoniousTrees.Compact.ReservoirPreparedPaths
public import HarmoniousTrees.Compact.ReservoirScales

@[expose] public section

/-! Instantiate the ranked core, child matches, digit allocation and
prepared returns at the reservoir's eventual choice of scales. -/

namespace HarmoniousTrees.Compact

open RankedAffine GroupedRankPairs ReservoirCoreSetup ReservoirCoreSetup.RequestSeed

variable {V Leaf : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [Fintype G.edgeSet] [DecidableRel G.Adj] {g : V}

structure PreparedReservoirModel (O : RootedOrientation G g) (hTree : G.IsTree)
    (hubs candidates : Finset V) (hubLabel : V → ℤ) (available : V → Finset Leaf)
    (I B Q M : ℕ) (guard : ℤ) where
  rank : {v : V // v ∉ hubs} ≃ Rank I
  antitone : Antitone (rankedCoreWeights O available rank)
  core : ReservoirCoreSetup O hTree hubs candidates hubLabel (Q : ℤ) I B rank
  seed : core.RequestSeed available
  layout : RequestLayout core seed M
  paths : PreparedPaths core seed layout guard (-50 * Q)
  shiftsAllowed : ∀ d ∈ unmatchedShifts core seed, AllowedShift guard d

theorem exists_prepared_reservoir_model (O : RootedOrientation G g) (hTree : G.IsTree)
    (hubs candidates : Finset V) (hubLabel : V → ℤ) (available : V → Finset Leaf)
    (hg : g ∈ hubs) (hZero : hubLabel g = 0)
    (hHubInj : Set.InjOn (keyValue hubLabel) (keys hubs (rankedEdges G g hubs) : Set (V ⊕ G.edgeSet)))
    {I B Q M : ℕ} (hI : Fintype.card {v : V // v ∉ hubs} = I)
    (hCoreCard : Fintype.card V ≤ I + hubs.card) (hB : 100 ≤ B) (hLarge : 4 + 2 * hubs.card ≤ I / B)
    (hCandidateCount : 100 * (I / B) ≤ candidates.card) (hCandidateDisjoint : Disjoint hubs candidates)
    (hLeaves : ∀ v ∈ candidates, 4 * B ≤ (available v).card)
    (hQ : 0 < Q) (hHubSmall : ∀ v ∈ hubs, |10 * hubLabel v| ≤ Q)
    (hScale : 10 * (ordinaryMagnitudeBound hubs.card 0 * I) ≤ Q) (hM : 0 < M) (hMQ : M ≤ Q)
    (hMargin : 12 + 12 * hubs.card + 2 * (2 * Q / M + 1 + M) + 4 * batchCapacity B ≤ I / B)
    {guard : ℤ} (hGuard : 0 < guard) (hHubGuard : ∀ v ∈ hubs, v ≠ g → -guard < hubLabel v) :
    Nonempty (PreparedReservoirModel O hTree hubs candidates hubLabel available I B Q M guard) := by
  let weight (v : V) := (children O v).card + (available v).card
  obtain ⟨rank, hSorted⟩ := exists_nonhub_weight_rank hubs weight hI
  have hAnti := rankedCoreWeights_antitone O available rank hSorted
  obtain ⟨core⟩ := exists_reservoir_core_setup O hTree hubs candidates hubLabel hg hZero hHubInj rank hCoreCard
    (by omega) hLarge hCandidateCount hCandidateDisjoint Q (by exact_mod_cast hQ) hHubSmall (by exact_mod_cast hScale)
  obtain ⟨seed⟩ := exists_request_seed core available hLeaves
  obtain ⟨layout⟩ := exists_digit_layout core seed hg hQ hB hM hCoreCard hMargin
  have hFixedGuard (v : V) (hv : v ∈ hubs) (hne : v ≠ g) : -guard < core.fixed.label v := by
    rw [core.hubValues v hv]; exact hHubGuard v hv hne
  obtain ⟨paths⟩ := exists_prepared_paths core seed layout hg hQ hM hMQ hGuard (-50 * Q) hFixedGuard hAnti
  exact ⟨⟨rank, hAnti, core, seed, layout, paths, unmatchedShifts_allowed core seed hg hQ hGuard hFixedGuard hAnti⟩⟩

end HarmoniousTrees.Compact
