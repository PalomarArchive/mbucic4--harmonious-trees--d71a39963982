module

public import HarmoniousTrees.Compact.ReservoirModel
public import HarmoniousTrees.Compact.ReservoirAffineBudget
public import HarmoniousTrees.Compact.ReservoirFootprint
public import HarmoniousTrees.Compact.ReservoirNetworkBounds
public import HarmoniousTrees.Compact.ReservoirDemandLedger

@[expose] public section

/-! Label the core and every leaf used by the reservoir route network.
The sole missing colour is the physical auxiliary walk's least label. -/

namespace HarmoniousTrees.Compact.PreparedReservoirModel

open GroupedRankPairs ReservoirCoreSetup ReservoirCoreSetup.RequestSeed ProviderLayout

variable {V U : Type*} [Fintype V] [DecidableEq V] [DecidableEq U] {G : SimpleGraph V} {T : SimpleGraph U}
  [Fintype G.edgeSet] [DecidableRel G.Adj] {g : V}
variable {O : RootedOrientation G g} {hTree : G.IsTree}
variable {hubs candidates : Finset V} {hubLabel : V → ℤ} {Q I B M : ℕ} {guard : ℤ}
variable {available : V → Finset U}
variable (model : PreparedReservoirModel O hTree hubs candidates hubLabel available I B Q M guard)

theorem reservoir_exception_count (hB : 100 ≤ B) : (routedExceptional model.core model.seed).card ≤ 3 * B := by
  classical
  refine (Finset.card_le_card_of_injOn Subtype.val (fun v hv => (Finset.mem_filter.mp hv).2) Subtype.val_injective.injOn).trans ?_
  exact exceptionalParents_card Finset.univ model.core.providers O.totalParent (by omega : 0 < B) model.core.providerCount.le

noncomputable def guardDemands : ℕ := 2 * (unmatchedShifts model.core model.seed).countP (fun d => decide (d < 0))

noncomputable abbrev Demand := RouteDemands model.core model.seed (extendedProviders model.core model.seed)
  (routedExceptional model.core model.seed).card (guardDemands model)

theorem exists_preliminary_reservoir_labelling {skeleton : Set U} (iso : G ≃g T.induce skeleton)
    (hg : g ∈ hubs) (hQ : 0 < Q) (hB : 100 ≤ B) (hM : 0 < M) (hMQ : M ≤ Q) (hGuard : 0 < guard)
    (h₁ : hubs.card ≤ I) (h₂ : 3 * B + 70 ≤ I) (hMass : 0 < I / B)
    (hSize : 2 * (16 * B + 24) * 27 * I ≤ Q) {K : ℕ} (hScale : Q = K * I)
    (ambientAvailable : U → Finset U) (hAmbient : ∀ v, ambientAvailable (iso v).val = available v)
    (hGraphLeaves : ∀ u w, w ∈ ambientAvailable u → IsLeafAt T w u)
    (hOutside : ∀ v w, w ∈ available v → w ∉ skeleton)
    (owner : U → V) (hOwner : ∀ v w, w ∈ available v → owner w = v)
    (guardParent : V) (hGuardHub : guardParent ∈ hubs)
    (hGuardLabel : ∀ _ : Fin (guardDemands model), hubLabel guardParent = guard)
    (hLeaves : ∀ v ∈ candidates, 4 * B ≤ (available v).card) (hGuards : guardDemands model ≤ (available guardParent).card) :
    let parent := routeDemandParent model.core model.seed model.layout (extendedProviders model.core model.seed)
      guardParent owner (nSpecial := (routedExceptional model.core model.seed).card) (nGuards := guardDemands model)
    let W := reservoirWalkLeast Q guard (unmatchedShifts model.core model.seed)
    ∃ values : Batch model.core model.layout → ℤ, ∃ selected : Demand model ↪ U,
      (∀ b, values b ∈ Set.Icc (8 * (Q : ℤ)) (9 * (Q : ℤ))) ∧
      (∀ d : directLeavesSet model.core model.seed, selected (.inr d) = d.val) ∧
      (∀ d : ProviderDemands model.core model.seed (extendedProviders model.core model.seed),
        selected (.inl (.inl d)) ∈ reservedAt model.core (available := available)
          (providerDemandParent model.core model.seed model.layout (extendedProviders model.core model.seed) d).val) ∧
      (∀ d, selected d ∈ available (parent d) ∧ IsLeafAt T (selected d) (iso (parent d)).val) ∧
      (∀ v : model.core.providers,
        (reservedAt model.core (available := available) v.val \ Finset.univ.map selected).card =
          (reservedAt model.core (available := available)
            (ProviderOpposite.opposite (vertexSlots model.core model.layout) v).val \ Finset.univ.map selected).card) ∧
      ∃ label : (skeleton ∪ Set.range selected : Set U) → ℤ,
        Function.Injective label ∧ HasDistinctEdgeSums (T.induce (skeleton ∪ Set.range selected)) label ∧
        (∀ v : V, label ⟨(iso v).val, Or.inl (iso v).property⟩ = integerLabel model.core model.layout values v) ∧
        (∀ v, label v ∈ Set.Icc W (45 * (Q : ℤ))) ∧ W ∈ Set.range label ∧
        Set.range (fun e : (T.induce (skeleton ∪ Set.range selected)).edgeSet => edgeSum label e.val) = Set.range label \ {W} := by
  classical
  intro parent W
  let c := model.core
  let seed := model.seed
  let layout := model.layout
  let paths := model.paths
  letI : Nonempty (Batch c layout) := batch_nonempty c layout hMass
  obtain ⟨values, hValues, hVal⟩ := choose_prepared_reservoir_values c seed layout hg hQ hB hM hMQ hGuard
    model.shiftsAllowed h₁ h₂ hSize paths
  obtain ⟨inside, hInside⟩ := exists_auxiliary_inside c seed layout hGuard model.shiftsAllowed paths values
  let embed : V ↪ U := iso.toEquiv.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  have hD (d : directLeavesSet c seed) : owner d.val ∉ insert c.high hubs := by
    obtain ⟨m, hm, hd⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp d.property)
    have hAway := matched_owner_away_from_high_hubs c seed owner hOwner m hm
    cases m with
    | coreCore _ _ => simp [MatchedChildren.directLeaves] at hd
    | leafLeaf _ _ => simp [MatchedChildren.directLeaves] at hd
    | coreLeaf a w =>
      have he : d.val = w := by simpa [MatchedChildren.directLeaves] using hd
      rw [he]
      exact hAway.2
    | leafCore w a =>
      have he : d.val = w := by simpa [MatchedChildren.directLeaves] using hd
      rw [he]
      exact hAway.1
  have hN := reservoir_exception_count model hB
  obtain ⟨selected, hDirect, hReserve, hSelected, hRemaining⟩ := choose_reservoir_route_leaves c seed layout hB (extendedProviders c seed) embed ambientAvailable hAmbient
    hGraphLeaves owner hOwner hD guardParent hGuardHub hLeaves (nSpecial := (routedExceptional model.core model.seed).card) (by omega) hGuards
  have hGuardValue (i : Fin (guardDemands model)) : integerLabel c layout values guardParent = guard := by
    have hn : guardParent ∉ c.providers := fun h => Finset.disjoint_left.mp c.hubsDisjoint hGuardHub h
    rw [integerLabel, dite_eq_right hn, c.hubValues _ hGuardHub, hGuardLabel i]
  have hEarlier : Function.Injective (fun k => ((actualEarlier c seed layout guard k).form layout.allocation.batchDigit).eval values) :=
    hVal.comp Sum.inl_injective
  have hOpp := matched_integer_shifts c seed layout owner hOwner values hg hQ (by omega) hM hMQ hValues hScale
  have hRouteShifts := reservoir_network_shift_inventory c seed layout paths values hg owner hOpp inside hInside
  have hDemands := reservoirDemandKeys_values c seed layout hg owner hOwner guardParent values guard (guardDemands model) hGuardValue
  have hKeys := reservoirDemandKeys_exact c seed (guardDemands model)
  have hLeavesAt (d : Demand model) : IsLeafAt T (selected d) (iso (parent d)).val := (hSelected d).2
  have hChosen (d : Demand model) : selected d ∉ skeleton := hOutside (parent d) _ (hSelected d).1
  have hFootprint := reservoir_footprint_nodup c seed layout hg paths values hVal inside hInside
  have hFootBounds := reservoir_network_bounds c seed layout hg hQ hM hMQ hGuard model.shiftsAllowed paths values hValues inside hInside
  obtain ⟨label, hInj, hSums, hKeep, hInterval, hLeast, hBalance⟩ :=
    complete_reservoir_network_from_shifts c seed layout paths values iso hg hEarlier inside (45 * (Q : ℤ)) selected
      (iso ∘ parent) hChosen hLeavesAt (reservoirDemandKeys c seed (guardDemands model)) hKeys.1 hKeys.2
      hFootprint hFootBounds (by simpa [guardDemands, parent, Function.comp_def] using hDemands.trans hRouteShifts.symm)
  exact ⟨values, selected, hValues, hDirect, hReserve, hSelected, hRemaining, label, hInj, hSums,
    fun v => (hKeep (iso v)).trans (congrArg (integerLabel c layout values) (iso.toEquiv.symm_apply_apply v)), hInterval, hLeast, hBalance⟩

end HarmoniousTrees.Compact.PreparedReservoirModel
