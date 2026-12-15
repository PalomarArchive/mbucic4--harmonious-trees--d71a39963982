module

public import HarmoniousTrees.Compact.ReservoirAffineLayout
public import HarmoniousTrees.Compact.CoreSupport

@[expose] public section

/-! Bound the number of actual sites and the occurrences of each batch
variable in the reservoir layout. -/

namespace HarmoniousTrees.Compact.ReservoirCoreSetup.RequestSeed

open GroupedRankPairs ProviderLayout RankedAffine
open scoped Classical

variable {V Leaf : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [Fintype G.edgeSet] [DecidableRel G.Adj] {g : V}
variable {O : RootedOrientation G g} {hTree : G.IsTree}
variable {hubs candidates : Finset V} {hubLabel : V → ℤ} {Q I B : ℕ}
variable {rank : {v : V // v ∉ hubs} ≃ Rank I}
variable (core : ReservoirCoreSetup O hTree hubs candidates hubLabel (Q : ℤ) I B rank)
variable {available : V → Finset Leaf} (seed : core.RequestSeed available)

theorem core_vertex_count (rank : {v : V // v ∉ hubs} ≃ Rank I) : Fintype.card V = I + hubs.card := by
  classical
  let used := (Finset.univ : Finset V) \ hubs
  have hCount : used.card = I := by
    let e : used ≃ Rank I := (Equiv.subtypeEquivRight (p := fun v => v ∈ used) (q := fun v => v ∉ hubs)
      (fun _ => by simp [used])).trans rank
    simpa [Fintype.card_coe, Rank, Nat.card_Icc] using Fintype.card_congr e
  rw [show Fintype.card V = (Finset.univ : Finset V).card from Finset.card_univ.symm]
  have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ hubs)
  change used.card + hubs.card = (Finset.univ : Finset V).card at h
  omega

theorem reservoirLayoutCard_le {guard : ℤ} (hg : g ∈ hubs) (hB : 100 ≤ B)
    (h₁ : hubs.card ≤ I) (h₂ : 3 * B + 70 ≤ I) :
    Fintype.card (ActualOldKey core seed guard ⊕ (PathIndex core seed × Interior)) ≤ 27 * I := by
  classical
  let k := hubs.card
  have hVertices := core_vertex_count rank
  have hLength := O.otherChildren_length_add_one
  have hReq : (requests core seed).length ≤ I + k := by
    have h := (request_inventory core seed hg).2.2
    omega
  have hAway : (unmatched core seed).length ≤ I + k := by
    refine le_trans ?_ hReq
    simp only [requests, CoreReturnRequest.gather, List.length_append, List.length_map]
    omega
  have hCore : Fintype.card (CoreSites G g) ≤ 2 * (I + k) := by
    have hEdge := hTree.ncard_edgeSet_add_one
    change Nat.card G.edgeSet + 1 = Nat.card V at hEdge
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hEdge
    have hSub : (keys Finset.univ (rankedEdges G g Finset.univ)).card ≤ Fintype.card (V ⊕ G.edgeSet) :=
      Finset.card_le_univ _
    rw [Fintype.card_sum] at hSub
    rw [Fintype.card_coe]
    exact hSub.trans (by omega)
  have hExc : (routedExceptional core seed).card ≤ 3 * B := by
    refine (Finset.card_le_card_of_injOn Subtype.val (fun v hv => (Finset.mem_filter.mp hv).2) Subtype.val_injective.injOn).trans ?_
    exact exceptionalParents_card Finset.univ core.providers O.totalParent (by omega : 0 < B) core.providerCount.le
  have hDouble : 2 * (routedDoubled core seed).card ≤ 2 * (I + k) := by
    have hSub : (routedDoubled core seed).card ≤ (routedChildren core seed).card := Finset.card_filter_le _ _
    have h := (request_inventory core seed hg).2.1.length_eq
    have hn := List.toFinset_card_le ((requests core seed).flatMap CoreReturnRequest.coreChildren)
    change (routedChildren core seed).card ≤ _ at hn
    simp only [List.length_append] at h
    omega
  have hWalk : (earlierWalk core seed guard).length ≤ 70 + 3 * (I + k) :=
    (reservoirWalkSites_length_le Q guard (unmatchedShifts core seed)).trans
      (by simpa only [unmatchedShifts, List.length_map] using Nat.add_le_add_left (Nat.mul_le_mul_left 3 hAway) 70)
  have hAll := reservoir_layout_total_bound h₁ h₂ hCore hExc hDouble hWalk hReq
  have hExtra := Fintype.card_congr (ExtraSite.equiv (routedExceptional core seed) (routedDoubled core seed)
    (Fin (earlierWalk core seed guard).length))
  have hInterior : Fintype.card Interior = 3 := by decide
  change Fintype.card ((CoreSites G g ⊕ ExtraSite (routedExceptional core seed) (routedDoubled core seed)
    (Fin (earlierWalk core seed guard).length)) ⊕ ((Fin (requests core seed).length × Bool) × Interior)) ≤ _
  simp only [Fintype.card_sum, Fintype.card_prod, hExtra, Fintype.card_coe, Fintype.card_bool,
    Fintype.card_fin, hInterior]
  rw [Fintype.card_coe] at hAll
  omega

set_option maxHeartbeats 600000 in
theorem graphEarlierSupport_le {M : ℕ} (layout : RequestLayout core seed M) [Nonempty (Batch core layout)]
    (guard : ℤ) (b : Batch core layout) :
    ((Finset.univ : Finset (ActualOldKey core seed guard)).filter (fun k =>
      b ∈ ((actualEarlier core seed layout guard k).form layout.allocation.batchDigit).support)).card ≤ 4 * (B + 1) + 8 := by
  classical
  let tag := placement core layout
  let digit := layout.allocation.batchDigit (m := 12 * (I / B))
  let ex := routedExceptional core seed
  let ds := routedDoubled core seed
  let walk := earlierWalk core seed guard
  let A := Finset.univ.filter (fun k : CoreSites G g => b ∈ ((coreEarlierSite core.providers tag core.fixed.label k.val).form digit).support)
  let T := restrictedProviderTags ds tag
  let E := Finset.univ.filter (fun k : ExtraSite ex ds (Fin walk.length) => b ∈ ((extraEarlierForm (Q : ℤ)
    (fun v : ex => core.fixed.label v.val.val) T (fun v : ds => core.fixed.label (O.parent v.val)) (fun i => walk[i.val]) k).form digit).support)
  have hSub : (Finset.univ.filter (fun k : ActualOldKey core seed guard =>
      b ∈ ((actualEarlier core seed layout guard k).form digit).support)) ⊆ A.disjSum E := by
    intro k hk
    cases k with
    | inl k => exact Finset.inl_mem_disjSum.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩)
    | inr k => exact Finset.inr_mem_disjSum.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩)
  have hFour := ProviderTags.fromSlots_at_most_four (vertexSlots core layout) b
  have hA : A.card ≤ 4 * (B + 1) := by
    have hBudget := coreEarlierSite_support_card (G := G) core.providers Finset.univ g tag digit core.fixed.label b hFour
      (fun v hv => (core.marked v (Finset.mem_insert_of_mem hv)).2.2)
    rw [Finset.union_eq_left.mpr (Finset.subset_univ core.providers)] at hBudget
    have hInject : A.card ≤ ((keys Finset.univ (rankedEdges G g Finset.univ)).filter
        (fun k => b ∈ ((coreEarlierSite core.providers tag core.fixed.label k).form digit).support)).card :=
      Finset.card_le_card_of_injOn Subtype.val (fun k hk => Finset.mem_filter.mpr ⟨k.property, (Finset.mem_filter.mp hk).2⟩)
        Subtype.val_injective.injOn
    apply hInject.trans
    convert hBudget using 1
    congr 2 <;> exact Subsingleton.elim _ _
  have hE : E.card ≤ 8 := by
    have hd := extraEarlier_support Q (fun v : ex => core.fixed.label v.val.val) T
      (fun v : ds => core.fixed.label (O.parent v.val)) (fun i : Fin walk.length => walk[i.val]) digit b
    have hCount : ((Finset.univ : Finset ds).filter (fun x => T.batch x = b)).card ≤
        (core.providers.filter (fun x => tag.batch x = b)).card := by
      apply Finset.card_le_card_of_injOn (fun v : ds => v.val.val)
      · intro v hv
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp v.property).2, (Finset.mem_filter.mp hv).2⟩
      · exact (Subtype.val_injective.comp Subtype.val_injective).injOn
    have hDs : ((Finset.univ : Finset ds).filter (fun x => T.batch x = b)).card ≤ 4 := hCount.trans hFour
    refine le_trans ?_ (Nat.mul_le_mul_left 2 hDs)
    convert hd using 1 <;> congr 1 <;> ext z <;> simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] <;> rfl
  exact (Finset.card_le_card hSub).trans (by rw [Finset.card_disjSum]; exact Nat.add_le_add hA hE)

theorem graphStartSupport_le {M : ℕ} (layout : RequestLayout core seed M) [Nonempty (Batch core layout)]
    (hg : g ∈ hubs) {guard : ℤ} (paths : PreparedPaths core seed layout guard (-50 * Q)) (b : Batch core layout) :
    ((Finset.univ : Finset (PathIndex core seed)).filter
      (fun a : PathIndex core seed => b ∈ (paths.path a.1 a.2).start.support)).card ≤ 4 := by
  classical
  let active := (Finset.univ : Finset (PathIndex core seed)).filter (fun a => b ∈ (paths.path a.1 a.2).start.support)
  have hEntry (a : active) : ∃ v : {w : V // w ≠ g}, pathOwner core seed a.val = .inl v ∧
      v.val ∈ core.providers ∧ (placement core layout).batch v.val = b := by
    have hs := (AffineForm.mem_support _ _).mp (Finset.mem_filter.mp a.property).2
    cases h : pathOwner core seed a.val with
    | inr j =>
      have ha := preparedPath_auxiliaryEndpoints core seed layout paths a.val j h
      have hEq : (paths.path a.val.1 a.val.2).start = ⟨0, auxEndpoint core seed guard j false⟩ := by
        apply AffineForm.eq_of_eval_eq
        intro values
        simpa [AffineForm.eval, auxEndpoint, blockAt] using (ha values).1
      exact (hs (by rw [hEq]; rfl)).elim
    | inl v =>
      have hv := pathOwner_child core seed hg a.val v h
      have he := (core_child_endpoint_forms core layout v (decide (v.val ∈ core.exceptionalVertices)) hv.2.1 _
        (preparedPath_coreEndpoints core seed layout paths a.val v h)).1
      rw [he, earlierCoreEndpoint] at hs
      by_cases hp : v.val ∈ core.providers
      · refine ⟨v, rfl, hp, ?_⟩
        by_contra hNe
        have hBatch : b ≠ (vertexSlots core layout ⟨v.val, hp⟩).1.1 := fun he => hNe (by
          simpa [placement, ProviderTags.fromSlots, hp] using he.symm)
        exact hs (by rw [dite_eq_left hp]; simp [EarlierSite.form, providerForm, singleAxis, hBatch])
      · exact (hs (by rw [dite_eq_right hp]; rfl)).elim
  choose v hv using hEntry
  let tag := placement core layout
  have hInj : Function.Injective (fun a : active => (v a).val) := by
    intro a c he
    have hChild : v a = v c := Subtype.ext he
    exact Subtype.ext (pathOwner_injective core seed hg ((hv a).1.trans ((congrArg Sum.inl hChild).trans (hv c).1.symm)))
  let into (a : active) : (core.providers.filter (fun v => tag.batch v = b)) :=
    ⟨(v a).val, Finset.mem_filter.mpr (hv a).2⟩
  have h := Fintype.card_le_of_injective into (fun a c he => hInj
    (congrArg (fun z : core.providers.filter (fun v => tag.batch v = b) => z.val) he))
  simp only [Fintype.card_coe] at h
  exact h.trans (ProviderTags.fromSlots_at_most_four _ _)

theorem reservoirLayoutSupport_le {M : ℕ} (layout : RequestLayout core seed M) [Nonempty (Batch core layout)]
    (hg : g ∈ hubs) (hB : 100 ≤ B) {guard : ℤ} (paths : PreparedPaths core seed layout guard (-50 * Q))
    (b : Batch core layout) :
    ((Finset.univ : Finset (ActualOldKey core seed guard ⊕ (PathIndex core seed × Interior))).filter
      (fun s => b ∈ (layoutForm (actualEarlier core seed layout guard) (fun a : PathIndex core seed => paths.path a.1 a.2) s).support)).card
      ≤ 16 * B + 24 := by
  classical
  let path (a : PathIndex core seed) := paths.path a.1 a.2
  have hBudget := layoutSupport_card_le (actualEarlier core seed layout guard) path b
  have hOld := graphEarlierSupport_le core seed layout guard b
  have hStart := graphStartSupport_le core seed layout hg paths b
  have hBatchSide (side : Bool) : ((Finset.univ : Finset (PathIndex core seed)).filter
      (fun a => layout.allocation.batchFor ⟨a.1, Finset.mem_univ _⟩ side = b)).card ≤ 2 * B := by
    have h := layout.allocation.batchFor_return_load b side hB
    refine (Finset.card_le_card_of_injOn (fun (a : PathIndex core seed) => (⟨a.1, Finset.mem_univ _⟩, a.2))
      (fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩) ?_).trans h
    intro a _ c _ he
    exact Prod.ext (congrArg (fun (s : ↥(Finset.univ : Finset (RequestIndex core seed)) × Bool) => s.1.val) he)
      (congrArg (fun (s : ↥(Finset.univ : Finset (RequestIndex core seed)) × Bool) => s.2) he)
  have hFirst : ((Finset.univ : Finset (PathIndex core seed)).filter (fun a => (path a).first = b)).card ≤ 2 * B := by
    simpa only [path, paths.firstBatch] using hBatchSide true
  have hSecond : ((Finset.univ : Finset (PathIndex core seed)).filter (fun a => (path a).second = b)).card ≤ 2 * B := by
    simpa only [path, paths.secondBatch] using hBatchSide false
  dsimp only at hBudget
  have hS : ((Finset.univ : Finset (PathIndex core seed)).filter (fun r => b ∈ (path r).start.support)).card ≤ 4 := hStart
  have hs := Nat.add_le_add hOld (Nat.mul_le_mul_left 3
    (Nat.add_le_add (Nat.add_le_add hS hFirst) hSecond))
  have hMid := hs.trans (show 4 * (B + 1) + 8 + 3 * (4 + 2*B + 2*B) ≤ 16 * B + 24 by omega)
  have hFinal := hBudget.trans (c := 16 * B + 24) (by
    convert hMid using 1 <;> congr 7 <;> exact Subsingleton.elim _ _)
  convert hFinal using 1 <;> congr 4 <;> exact Subsingleton.elim _ _

theorem choose_prepared_reservoir_values {M : ℕ} (layout : RequestLayout core seed M) [Nonempty (Batch core layout)]
    (hg : g ∈ hubs) (hQ : 0 < Q) (hB : 100 ≤ B) (hM : 0 < M) (hMQ : M ≤ Q) {guard : ℤ} (hGuard : 0 < guard)
    (hShifts : ∀ d ∈ unmatchedShifts core seed, AllowedShift guard d)
    (h₁ : hubs.card ≤ I) (h₂ : 3 * B + 70 ≤ I) (hSize : 2 * (16 * B + 24) * 27 * I ≤ Q)
    (paths : PreparedPaths core seed layout guard (-50 * Q)) :
    ∃ values : Batch core layout → ℤ, (∀ b, values b ∈ Set.Icc (8 * (Q : ℤ)) (9 * (Q : ℤ))) ∧
      Function.Injective (fun s => (layoutForm (actualEarlier core seed layout guard)
        (fun a : PathIndex core seed => paths.path a.1 a.2) s).eval values) := by
  refine choose_layout_values (show 0 < (Q : ℤ) by exact_mod_cast hQ) _ _
    (prepared_paths_forms_injective core seed layout hg hQ hM hMQ hGuard hShifts paths) (fun b => ?_)
  rw [Int.toNat_natCast]
  have hSites := reservoirLayoutCard_le core seed (guard := guard) hg hB h₁ h₂
  have hSupport := reservoirLayoutSupport_le core seed layout hg hB paths b
  have hEstimate := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hSupport) hSites
  rw [← Nat.mul_assoc] at hEstimate
  apply Nat.lt_succ_of_le
  convert hEstimate.trans hSize using 1
  congr 4 <;> exact Subsingleton.elim _ _

end HarmoniousTrees.Compact.ReservoirCoreSetup.RequestSeed
