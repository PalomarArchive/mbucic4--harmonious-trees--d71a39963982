module

public import HarmoniousTrees.Compact.CoreEndpointKeys
public import HarmoniousTrees.Compact.ReservoirPathOwners
public import HarmoniousTrees.Compact.ReservoirWalk

@[expose] public section

/-! Attach the starts and ends of all prepared returns to their distinct
earlier affine sites. -/

namespace HarmoniousTrees.Compact.ReservoirCoreSetup.RequestSeed

open GroupedRankPairs ProviderLayout

variable {V Leaf : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [Fintype G.edgeSet] [DecidableRel G.Adj] {g : V}
variable {O : RootedOrientation G g} {hTree : G.IsTree}
variable {hubs candidates : Finset V} {hubLabel : V → ℤ} {Q I B : ℕ}
variable {rank : {v : V // v ∉ hubs} ≃ Rank I}
variable (core : ReservoirCoreSetup O hTree hubs candidates hubLabel (Q : ℤ) I B rank)
variable {available : V → Finset Leaf} (seed : core.RequestSeed available)

noncomputable def routedChildren : Finset {v : V // v ≠ g} :=
  ((requests core seed).flatMap CoreReturnRequest.coreChildren).toFinset

noncomputable def routedExceptional : Finset {v : V // v ≠ g} :=
  (routedChildren core seed).filter (fun v => v.val ∈ core.exceptionalVertices)

noncomputable def routedDoubled : Finset {v : V // v ≠ g} :=
  (routedChildren core seed).filter (fun v => v.val ∈ core.providers)

noncomputable def coreReturnIndex (v : routedChildren core seed) : PathIndex core seed :=
  (pathOwner_core_covers core seed v.val (List.mem_toFinset.mp v.property)).choose

theorem coreReturnIndex_owner (v : routedChildren core seed) :
    pathOwner core seed (coreReturnIndex core seed v) = .inl v.val :=
  (pathOwner_core_covers core seed v.val (List.mem_toFinset.mp v.property)).choose_spec

theorem return_index_bijective (hg : g ∈ hubs) :
    Function.Bijective (Sum.elim (coreReturnIndex core seed)
      (fun j : AuxIndex core seed => (auxiliaryRequest core seed j, false))) := by
  let f := Sum.elim (coreReturnIndex core seed) (fun j : AuxIndex core seed => (auxiliaryRequest core seed j, false))
  have hOwner (a) : pathOwner core seed (f a) = Sum.map Subtype.val id a := by
    cases a with
    | inl v => exact coreReturnIndex_owner core seed v
    | inr j => exact pathOwner_auxiliary core seed j
  refine ⟨?_, ?_⟩
  · intro a b he
    have h := (hOwner a).symm.trans ((congrArg (pathOwner core seed) he).trans (hOwner b))
    rcases a with a | a <;> rcases b with b | b
    · exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj h))
    · cases h
    · cases h
    · exact congrArg Sum.inr (Sum.inr.inj h)
  · intro i
    cases h : pathOwner core seed i with
    | inl v =>
      let x : routedChildren core seed := ⟨v, List.mem_toFinset.mpr (pathOwner_child core seed hg i v h).1⟩
      exact ⟨.inl x, pathOwner_injective core seed hg ((coreReturnIndex_owner core seed x).trans h.symm)⟩
    | inr j => exact ⟨.inr j, pathOwner_injective core seed hg ((pathOwner_auxiliary core seed j).trans h.symm)⟩

noncomputable def earlierWalk (guard : ℤ) : List ℤ :=
  reservoirWalkLeast Q guard (unmatchedShifts core seed) :: reservoirWalkSites Q guard (unmatchedShifts core seed)

noncomputable def blockAt (guard : ℤ) (j : AuxIndex core seed) : AuxiliaryBlock :=
  let e := auxiliaryEntry core seed guard (-50 * Q) j
  walkBlock guard e.1 e.2

noncomputable def auxEndpoint (guard : ℤ) (j : AuxIndex core seed) (finish : Bool) : ℤ :=
  if finish then (blockAt core seed guard j).target else (blockAt core seed guard j).source

set_option maxHeartbeats 600000 in
theorem auxiliaryEndpoint_inventory {guard : ℤ} (hGuard : 0 < guard)
    (hShifts : ∀ d ∈ unmatchedShifts core seed, AllowedShift guard d) (finish : Bool) :
    Function.Injective (fun j : AuxIndex core seed => auxEndpoint core seed guard j finish) ∧
      ∀ j, auxEndpoint core seed guard j finish ∈ earlierWalk core seed guard ∧
        reservoirWalkLeast Q guard (unmatchedShifts core seed) + 20 * Q ≤ auxEndpoint core seed guard j finish ∧
        auxEndpoint core seed guard j finish ≤ -50 * Q := by
  let entries := auxiliaryEntries guard (-50 * (Q : ℤ)) (unmatchedShifts core seed)
  have hLength : (unmatched core seed).length = entries.length := by
    have h := congrArg List.length (auxiliaryEntries_shifts guard (-50 * (Q : ℤ)) (unmatchedShifts core seed))
    simpa only [entries, List.length_map, unmatchedShifts] using h.symm
  let toEntry : AuxIndex core seed ↪ Fin entries.length :=
    ⟨fun j => ⟨j.val, hLength ▸ j.isLt⟩,
      fun _ _ he => Fin.ext (congrArg (fun t : Fin entries.length => t.val) he)⟩
  let block (i : Fin entries.length) := walkBlock guard entries[i.val].1 entries[i.val].2
  have hBlocks : Function.Injective (fun i => (block i).source) ∧ Function.Injective (fun i => (block i).target) ∧
      ∀ i, let b := block i
        (b.source ∈ reservoirWalkSites Q guard (unmatchedShifts core seed) ∧
          b.target ∈ reservoirWalkSites Q guard (unmatchedShifts core seed)) ∧
        reservoirWalkLeast Q guard (unmatchedShifts core seed) + 20 * Q ≤ b.source ∧
        reservoirWalkLeast Q guard (unmatchedShifts core seed) + 20 * Q ≤ b.target ∧
        b.source ≤ -50 * (Q : ℤ) ∧ b.target ≤ -50 * (Q : ℤ) :=
    reservoirWalkBlock_indices (Q := (Q : ℤ)) hGuard (unmatchedShifts core seed) hShifts
  have hBlock (j : AuxIndex core seed) : block (toEntry j) = blockAt core seed guard j := by
    simp only [block, toEntry, blockAt, auxiliaryEntry, entries]
    rfl
  cases finish
  · refine ⟨?_, fun j => ?_⟩
    · intro j k h
      apply toEntry.injective
      apply hBlocks.1
      change (block (toEntry j)).source = (block (toEntry k)).source
      rw [hBlock, hBlock]
      exact h
    · have h := hBlocks.2.2 (toEntry j)
      dsimp only at h
      rw [hBlock] at h
      exact ⟨List.mem_cons_of_mem _ h.1.1, h.2.1, h.2.2.2.1⟩
  · refine ⟨?_, fun j => ?_⟩
    · intro j k h
      apply toEntry.injective
      apply hBlocks.2.1
      change (block (toEntry j)).target = (block (toEntry k)).target
      rw [hBlock, hBlock]
      exact h
    · have h := hBlocks.2.2 (toEntry j)
      dsimp only at h
      rw [hBlock] at h
      exact ⟨List.mem_cons_of_mem _ h.1.2, h.2.2.1, h.2.2.2.2⟩

noncomputable abbrev ActualOldKey (guard : ℤ) := EarlierKey (G := G) (routedExceptional core seed) (routedDoubled core seed)
  (earlierWalk core seed guard)

noncomputable def actualEarlier {M : ℕ} (layout : RequestLayout core seed M) [Nonempty (Batch core layout)]
    (guard : ℤ) : ActualOldKey core seed guard → EarlierSite (Batch core layout) :=
  core.graphEarlier (routedExceptional core seed) (routedDoubled core seed) (earlierWalk core seed guard) (placement core layout)

theorem actualEarlier_valid_injective {M : ℕ} (layout : RequestLayout core seed M) [Nonempty (Batch core layout)]
    (hg : g ∈ hubs) (hQ : 0 < Q) {guard : ℤ} (hGuard : 0 < guard)
    (hShifts : ∀ d ∈ unmatchedShifts core seed, AllowedShift guard d) :
    Function.Injective (actualEarlier core seed layout guard) ∧ ∀ k, (actualEarlier core seed layout guard k).valid Q := by
  have hQi : 0 < (Q : ℤ) := by exact_mod_cast hQ
  have hWalk := reservoirWalkSites_distinct hQi hGuard (unmatchedShifts core seed) hShifts
  refine core.graphEarlier_valid_injective hg hQi _ _ _ _ (ProviderTags.fromSlots_signature_injective _) ?_ ?_ ?_ hWalk.1 ?_
  · intro v hv
    exact ProviderTags.fromSlots_sign_unit _ hv
  · intro v h
    exact (Finset.mem_filter.mp h).2
  · intro v h
    obtain ⟨hv, hp⟩ := Finset.mem_filter.mp h
    exact ⟨hp, (parent_fixed core seed hg (List.mem_toFinset.mp hv)).2⟩
  · intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact Or.inl (by have h := reservoirWalkLeast_le (Q := (Q : ℤ)) hGuard (unmatchedShifts core seed) hShifts; omega)
    · rcases (hWalk.2 _ hz).2 with h | ⟨i, hi, _, h⟩
      · exact Or.inl (by omega)
      · by_cases hOne : i = 1
        · exact Or.inr (by simp [h, hOne])
        · have hLow : (2 : ℤ) ≤ i := by exact_mod_cast (show 2 ≤ i by omega)
          exact Or.inl (by rw [h]; exact mul_le_mul_of_nonneg_right (neg_le_neg hLow) hQi.le)

theorem actualEarlier_core_labelled {M : ℕ} (layout : RequestLayout core seed M) [Nonempty (Batch core layout)]
    (hg : g ∈ hubs) (guard : ℤ) (values : Batch core layout → ℤ)
    (hVal : Function.Injective (fun k => ((actualEarlier core seed layout guard k).form layout.allocation.batchDigit).eval values)) :
    let label := integerLabel core layout values
    let shared := O.rootChildren.map (label ∘ Subtype.val)
    let sources := O.otherChildren.map (label ∘ Subtype.val)
    let targets := O.otherChildren.map (O.childColour label)
    label g = 0 ∧ (∀ v ∉ core.providers, label v = core.fixed.label v) ∧
      Function.Injective label ∧ HasDistinctEdgeSums G label ∧
      Set.range label = {x | x ∈ 0 :: shared ++ sources} ∧
      Set.range (fun e : G.edgeSet => edgeSum label e.val) = {x | x ∈ shared ++ targets} ∧
      (0 :: shared ++ (sources ++ targets)).Nodup := by
  have hOld : Set.InjOn (fun k : V ⊕ G.edgeSet =>
    ((coreEarlierSite core.providers (placement core layout) core.fixed.label k).form layout.allocation.batchDigit).eval values)
    (RankedAffine.keys Finset.univ (RankedAffine.rankedEdges G g Finset.univ) : Set (V ⊕ G.edgeSet)) := by
    intro a ha b hb he
    have hab := Sum.inl.inj (@hVal (.inl ⟨a, ha⟩) (.inl ⟨b, hb⟩) he)
    exact congrArg Subtype.val hab
  have hLab := core.complete_core_labelled hg (placement core layout) layout.allocation.batchDigit values hOld
  rw [← integerLabel_eq_coreLabel core layout values] at hLab
  exact ⟨hLab.1, hLab.2.1, O.core_inventory hTree _ hLab.1 hLab.2.2⟩

theorem exists_actual_endpoints {M : ℕ} (layout : RequestLayout core seed M) [Nonempty (Batch core layout)]
    (hg : g ∈ hubs) {guard : ℤ} (hGuard : 0 < guard)
    (hShifts : ∀ d ∈ unmatchedShifts core seed, AllowedShift guard d)
    (paths : PreparedPaths core seed layout guard (-50 * Q)) (finish : Bool) :
    ∃ key : PathIndex core seed ↪ ActualOldKey core seed guard,
      ∀ a, (if finish then (paths.path a.1 a.2).finish else (paths.path a.1 a.2).start) =
        (actualEarlier core seed layout guard (key a)).form layout.allocation.batchDigit := by
  classical
  let walk := earlierWalk core seed guard
  have hAux := auxiliaryEndpoint_inventory core seed hGuard hShifts finish
  have hWithin (j : AuxIndex core seed) : ∃ i : Fin walk.length, walk[i.val] = auxEndpoint core seed guard j finish := by
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp (hAux.2 j).1
    exact ⟨⟨i, hi⟩, he⟩
  choose index hIndex using hWithin
  let domain (v : routedChildren core seed) : EndpointDomain core (routedExceptional core seed) (routedDoubled core seed) :=
    ⟨v.val, (parent_fixed core seed hg (List.mem_toFinset.mp v.property)).2,
      fun he => Finset.mem_filter.mpr ⟨v.property, he⟩, fun hv => Finset.mem_filter.mpr ⟨v.property, hv⟩⟩
  let byOwner : (routedChildren core seed) ⊕ AuxIndex core seed → ActualOldKey core seed guard :=
    Sum.elim (fun v => coreEndpointKey core walk (domain v) finish) (fun j => .inr (.walk (index j)))
  have hOwners : Function.Injective byOwner := by
    rintro (a | a) (b | b) he
    · apply congrArg Sum.inl
      exact Subtype.ext (congrArg EndpointDomain.child (coreEndpointKey_injective core walk finish he))
    · exact (coreEndpointKey_ne_walk core walk (domain a) finish (index b) he).elim
    · exact (coreEndpointKey_ne_walk core walk (domain b) finish (index a) he.symm).elim
    · have hSame := ExtraSite.walk.inj (Sum.inr.inj he)
      exact congrArg Sum.inr (hAux.1 ((hIndex a).symm.trans ((congrArg (fun i : Fin walk.length => walk[i.val]) hSame).trans (hIndex b))))
  let owner (a : PathIndex core seed) : (routedChildren core seed) ⊕ AuxIndex core seed :=
    match h : pathOwner core seed a with
    | .inl v => .inl ⟨v, List.mem_toFinset.mpr (pathOwner_child core seed hg a v h).1⟩
    | .inr j => .inr j
  let plain : (routedChildren core seed) ⊕ AuxIndex core seed → ReturnOwner core seed := Sum.map Subtype.val id
  have hPlain (a) : plain (owner a) = pathOwner core seed a := by
    unfold owner
    split <;> rename_i _ he <;> exact he.symm
  have hInj : Function.Injective owner := fun a b he => pathOwner_injective core seed hg <|
    (hPlain a).symm.trans ((congrArg plain he).trans (hPlain b))
  refine ⟨⟨byOwner ∘ owner, hOwners.comp hInj⟩, ?_⟩
  intro a
  change _ = (actualEarlier core seed layout guard (byOwner (owner a))).form _
  have hr := (hPlain a).symm
  cases ho : owner a with
  | inl v =>
    rw [ho] at hr
    have hs := pathOwner_child core seed hg a v.val hr
    rw [show byOwner (.inl v) = coreEndpointKey core walk (domain v) finish from rfl, actualEarlier,
      coreEndpointKey_agrees core layout walk (domain v) hs.2.1 finish]
    have he := core_child_endpoint_forms core layout v.val (decide (v.val.val ∈ core.exceptionalVertices)) hs.2.1
      (paths.path a.1 a.2) (preparedPath_coreEndpoints core seed layout paths a v.val hr)
    cases finish
    · exact he.1
    · exact he.2
  | inr j =>
    rw [ho] at hr
    have hs := preparedPath_auxiliaryEndpoints core seed layout paths a j hr
    apply AffineForm.eq_of_eval_eq
    intro values
    change (if finish then (paths.path a.1 a.2).finish else (paths.path a.1 a.2).start).eval values =
      ((EarlierSite.constant walk[(index j).val]).form layout.allocation.batchDigit).eval values
    rw [hIndex]
    cases finish
    · simpa [auxEndpoint, blockAt, EarlierSite.form, AffineForm.eval] using (hs values).1
    · simpa [auxEndpoint, blockAt, EarlierSite.form, AffineForm.eval] using (hs values).2

end HarmoniousTrees.Compact.ReservoirCoreSetup.RequestSeed
