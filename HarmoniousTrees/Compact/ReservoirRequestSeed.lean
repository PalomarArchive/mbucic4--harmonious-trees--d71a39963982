module

public import HarmoniousTrees.Compact.ReservoirUnmatched
public import HarmoniousTrees.Compact.ReservoirRequestLayout

@[expose] public section

/-! Combine the actual per-parent child packs, the request inventory, and
the available digit allocation on the rooted core. -/

namespace HarmoniousTrees.Compact.ReservoirCoreSetup

open GroupedRankPairs

variable {V Leaf : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [Fintype G.edgeSet] [DecidableRel G.Adj] {g : V}
variable {O : RootedOrientation G g} {hTree : G.IsTree}
variable {hubs candidates : Finset V} {hubLabel : V → ℤ} {Q I B : ℕ}
variable {rank : {v : V // v ∉ hubs} ≃ Rank I}
variable (core : ReservoirCoreSetup O hTree hubs candidates hubLabel (Q : ℤ) I B rank)

noncomputable def pairReserve (p : core.partition.grouped.pairs) : ℕ :=
  if p.val.1 ∈ core.partition.classes none then B else 0

structure RequestSeed (available : V → Finset Leaf) where
  plan : ∀ p : core.partition.grouped.pairs,
    ReservedChildPacking ({v : V // v ≠ g} ⊕ Leaf) (rankedCoreWeights O available rank) p.val
  packing : ∀ p : core.partition.grouped.pairs, ChildPacking
    ((rankedCoreChildLists O available rank p.val.1).afterReserve (core.pairReserve p))
    ((rankedCoreChildLists O available rank p.val.2).afterReserve (core.pairReserve p))
  agrees : ∀ p, (plan p).reserve = core.pairReserve p ∧ (packing p).pairs = (plan p).packing.pairs ∧
    (packing p).leftRest = (plan p).packing.leftRest ∧ (packing p).rightRest = (plan p).packing.rightRest
  providersPaired : ∀ p, p.val.1 ∈ core.partition.classes none →
    (∀ x ∈ (rankedCoreChildLists O available rank p.val.1).coreChildren,
      ∃ l : Leaf, (Sum.inl x, Sum.inr l) ∈ (packing p).pairs) ∧
    (∀ x ∈ (rankedCoreChildLists O available rank p.val.2).coreChildren,
      ∃ l : Leaf, (Sum.inr l, Sum.inl x) ∈ (packing p).pairs)

theorem exists_request_seed (available : V → Finset Leaf)
    (hLeaves : ∀ v ∈ candidates, 4 * B ≤ (available v).card) : Nonempty (core.RequestSeed available) := by
  have hEven : core.providers.card % 2 = 0 := by rw [core.providerCount]; omega
  have hDegree (v : V) (hv : v ∈ core.providers) : G.degree v ≤ B := (core.marked v (Finset.mem_insert_of_mem hv)).2.2
  have hMany (v : V) (hv : v ∈ core.providers) : 4 * B ≤ (available v).card :=
    hLeaves v (core.marked v (Finset.mem_insert_of_mem hv)).1
  obtain ⟨plan, packing, hAgree, hProvider⟩ := exists_core_packing_family O available core.partition core.hubsDisjoint hEven hDegree hMany
  exact ⟨⟨plan, packing, hAgree, hProvider⟩⟩

namespace RequestSeed

variable {available : V → Finset Leaf} (seed : core.RequestSeed available)

noncomputable def matched : List (MatchedChildren {v : V // v ≠ g} Leaf) :=
  core.partition.grouped.pairs.attach.toList.flatMap (fun p => (seed.packing p).pairs.map MatchedChildren.classify)

noncomputable def unmatched : List {v : V // v ≠ g} :=
  (core.partition.grouped.pairs.attach.toList.flatMap (fun p =>
    (seed.packing p).leftRest.filterMap MatchedChildren.coreVertex ++ (seed.packing p).rightRest.filterMap MatchedChildren.coreVertex)) ++
      hubChildrenAway O hubs

noncomputable def requests : List (CoreReturnRequest {v : V // v ≠ g}) :=
  CoreReturnRequest.gather (matched core seed) (unmatched core seed)

noncomputable abbrev RequestIndex := Fin (requests core seed).length

noncomputable abbrev RequestLayout (M : ℕ) :=
  core.ProviderLayout (Finset.univ : Finset (RequestIndex core seed))
    (core.actualRequestShifts (requests core seed)) M (core.actualRequestStarts (requests core seed))

theorem request_inventory (hg : g ∈ hubs) :
    ((requests core seed).flatMap CoreReturnRequest.coreChildren ++ (matched core seed).flatMap CoreReturnRequest.immediate).Nodup ∧
      ((requests core seed).flatMap CoreReturnRequest.coreChildren ++ (matched core seed).flatMap CoreReturnRequest.immediate).Perm
        O.otherChildren ∧ (requests core seed).length ≤ O.otherChildren.length :=
  grouped_requests_inventory O hg available core.partition core.pairReserve seed.packing

theorem parent_fixed (hg : g ∈ hubs) {v : {v : V // v ≠ g}}
    (hv : v ∈ (requests core seed).flatMap CoreReturnRequest.coreChildren) :
    O.parent v ∉ core.providers ∧ O.parent v ≠ g :=
  requested_core_child_has_fixed_parent O hg available core.partition core.hubsDisjoint core.pairReserve seed.packing
    seed.providersPaired v hv

theorem first_parent_fixed (hg : g ∈ hubs) (i : Fin (requests core seed).length) :
    O.parent (requests core seed)[i.val].first ∉ core.providers ∧ O.parent (requests core seed)[i.val].first ≠ g :=
  parent_fixed core seed hg (List.mem_flatMap.mpr ⟨_, List.getElem_mem _, List.mem_cons_self ..⟩)

theorem actualRequestShift_le (hg : g ∈ hubs) (hQ : 0 < Q) (i : RequestIndex core seed) :
    core.actualRequestShifts (requests core seed) i ≤ 2 * Q :=
  (ProviderLayout.fixed_parent_displacement core hg hQ (requests core seed)[i.val].first
    (first_parent_fixed core seed hg i).1 (first_parent_fixed core seed hg i).2 _).2.1

theorem unmatched_shift_allowed (hg : g ∈ hubs) (hQ : 0 < Q) {guard : ℤ} (hGuard : 0 < guard)
    (hHub : ∀ v ∈ hubs, v ≠ g → -guard < core.fixed.label v)
    (hSort : Antitone (rankedCoreWeights O available rank)) {v : {v : V // v ≠ g}} (hv : v ∈ unmatched core seed) :
    AllowedShift guard (ProviderLayout.childDisplacement core v (decide (v.val ∈ core.exceptionalVertices))) := by
  have hRight (p : core.partition.grouped.pairs) : (seed.packing p).rightRest = [] :=
    (seed.agrees p).2.2.2.trans (right_rest_empty_of_ranked_weights core available seed.plan hSort p)
  refine unmatched_adjusted_shifts_allowed core available core.pairReserve seed.packing hRight hg hQ hGuard hHub ?_ v hv
  intro w hw
  apply parent_fixed core seed hg
  refine List.mem_flatMap.mpr ⟨⟨w, none⟩, ?_, List.mem_cons_self ..⟩
  apply List.mem_append_right
  exact List.mem_map_of_mem hw

theorem secondary_opposite (hg : g ∈ hubs) (i : Fin (requests core seed).length) (v : {v : V // v ≠ g})
    (hv : (requests core seed)[i.val].second = some v) :
    O.parent v ∉ core.providers ∧ O.parent v ≠ g ∧
      ProviderLayout.childDisplacement core v (decide (v.val ∈ core.exceptionalVertices)) =
        -ProviderLayout.childDisplacement core (requests core seed)[i.val].first
          (decide ((requests core seed)[i.val].first.val ∈ core.exceptionalVertices)) := by
  let r := (requests core seed)[i.val]
  have hv' : r.second = some v := hv
  have hr : r ∈ requests core seed := List.getElem_mem _
  have hMem : v ∈ (requests core seed).flatMap CoreReturnRequest.coreChildren :=
    List.mem_flatMap.mpr ⟨r, hr, by simp [CoreReturnRequest.coreChildren, hv']⟩
  have hV := parent_fixed core seed hg hMem
  have hPaired : MatchedChildren.coreCore r.first v ∈ matched core seed :=
    CoreReturnRequest.paired_of_second (matched core seed) (unmatched core seed) hr hv
  have hU := first_parent_fixed core seed hg i
  obtain ⟨hOpp, hFirst, hSecond⟩ := matched_core_arrows_opposite core available core.pairReserve seed.packing
    r.first v hPaired hU.1 hV.1
  refine ⟨hV.1, hV.2, ?_⟩
  change ProviderLayout.childDisplacement core v (decide (v.val ∈ core.exceptionalVertices)) =
    -ProviderLayout.childDisplacement core r.first (decide (r.first.val ∈ core.exceptionalVertices))
  have hF : decide (r.first.val ∈ core.exceptionalVertices) = false := decide_eq_false hFirst
  have hS : decide (v.val ∈ core.exceptionalVertices) = false := decide_eq_false hSecond
  rw [hF, hS]
  simpa only [ProviderLayout.childDisplacement, adjustedShift, Bool.false_eq_true, ite_false, add_zero] using hOpp

theorem exists_digit_layout (hg : g ∈ hubs) (hQ : 0 < Q) (hB : 100 ≤ B) {k M : ℕ}
    (hM : 0 < M) (hCard : Fintype.card V ≤ I + k)
    (hMargin : 12 + 12 * k + 2 * (2 * Q / M + 1 + M) + 4 * batchCapacity B ≤ I / B) :
    Nonempty (core.ProviderLayout (Finset.univ : Finset (Fin (requests core seed).length))
      (core.actualRequestShifts (requests core seed)) M (core.actualRequestStarts (requests core seed))) := by
  have hCount := (request_inventory core seed hg).2.2
  have hAway := O.otherChildren_length_add_one
  exact core.exists_actual_request_layout (requests core seed) hg hQ hB hM (by omega)
    (first_parent_fixed core seed hg) hMargin

noncomputable def unmatchedShifts : List ℤ :=
  (unmatched core seed).map (fun v => ProviderLayout.childDisplacement core v (decide (v.val ∈ core.exceptionalVertices)))

noncomputable def auxiliaryRequest (i : Fin (unmatched core seed).length) : Fin (requests core seed).length :=
  (CoreReturnRequest.auxiliaryRequestEquiv (matched core seed) (unmatched core seed) i).val

noncomputable def auxiliaryEntry (guard initial : ℤ) (i : Fin (unmatched core seed).length) : ℤ × ℤ :=
  (auxiliaryEntries guard initial (unmatchedShifts core seed))[i.val]'(by
    have h := congrArg List.length (auxiliaryEntries_shifts guard initial (unmatchedShifts core seed))
    simp only [List.length_map, unmatchedShifts] at h
    exact h.symm ▸ i.isLt)

theorem auxiliaryEntry_shift (guard initial : ℤ) (i : Fin (unmatched core seed).length) :
    (auxiliaryEntry core seed guard initial i).2 =
      ProviderLayout.childDisplacement core (unmatched core seed)[i.val]
        (decide ((unmatched core seed)[i.val].val ∈ core.exceptionalVertices)) := by
  have hLeft : i.val < ((auxiliaryEntries guard initial (unmatchedShifts core seed)).map Prod.snd).length := by
    rw [auxiliaryEntries_shifts, unmatchedShifts, List.length_map]
    exact i.isLt
  have hRight : i.val < (unmatchedShifts core seed).length := by simpa only [unmatchedShifts, List.length_map] using i.isLt
  have h := congrArg (fun xs : List ℤ => xs[i.val]?) (auxiliaryEntries_shifts guard initial (unmatchedShifts core seed))
  rw [List.getElem?_eq_getElem hLeft, List.getElem?_eq_getElem hRight, List.getElem_map] at h
  have hv := Option.some.inj h
  simpa only [auxiliaryEntry, unmatchedShifts, List.getElem_map] using hv

theorem unmatchedShifts_allowed (hg : g ∈ hubs) (hQ : 0 < Q) {guard : ℤ} (hGuard : 0 < guard)
    (hHub : ∀ v ∈ hubs, v ≠ g → -guard < core.fixed.label v)
    (hSort : Antitone (rankedCoreWeights O available rank)) :
    ∀ d ∈ unmatchedShifts core seed, AllowedShift guard d := by
  intro d hd
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hd
  exact unmatched_shift_allowed core seed hg hQ hGuard hHub hSort (v := v) hv

theorem single_hub_no_guards (hg : g ∈ hubs) (hOnly : ∀ v ∈ hubs, v = g) (hQ : 0 < Q)
    (hSort : Antitone (rankedCoreWeights O available rank)) :
    (unmatchedShifts core seed).countP (fun d => decide (d < 0)) = 0 := by
  have hPos (d : ℤ) (hd : d ∈ unmatchedShifts core seed) : ¬d < 0 := by
    obtain ⟨_, h⟩ := unmatchedShifts_allowed core seed hg hQ (guard := 1) (by decide)
      (fun v hv hne => (hne (hOnly v hv)).elim) hSort d hd
    omega
  generalize unmatchedShifts core seed = shifts at hPos ⊢
  induction shifts with
  | nil => rfl
  | cons d ds ih =>
    have h := hPos d (List.mem_cons_self ..)
    simp [h, ih (fun z hz => hPos z (List.mem_cons_of_mem _ hz))]

theorem exists_auxiliary_request_path (hg : g ∈ hubs) (hQ : 0 < Q) {M : ℕ}
    (layout : core.ProviderLayout (Finset.univ : Finset (Fin (requests core seed).length))
      (core.actualRequestShifts (requests core seed)) M (core.actualRequestStarts (requests core seed)))
    (hM : 0 < M) (hMQ : M ≤ Q) {guard : ℤ} (hGuard : 0 < guard) (initial : ℤ)
    (hHub : ∀ v ∈ hubs, v ≠ g → -guard < core.fixed.label v)
    (hSort : Antitone (rankedCoreWeights O available rank)) (i : Fin (unmatched core seed).length) :
    let req := (⟨auxiliaryRequest core seed i, Finset.mem_univ _⟩ :
      (Finset.univ : Finset (Fin (requests core seed).length)))
    let entry := auxiliaryEntry core seed guard initial i
    let block := walkBlock guard entry.1 entry.2
    ∃ path : TwoDigitPath (layout.allocation.batchDigit (m := 12 * (I / B))),
      path.first = layout.allocation.batchFor req true ∧ path.second = layout.allocation.batchFor req false ∧
      path.orientation = -entry.2.sign ∧
      ∀ values : ProviderLayout.Batch core layout → ℤ,
        path.start.eval values = block.source ∧ path.finish.eval values = block.target := by
  let j := auxiliaryRequest core seed i
  let req := (⟨j, Finset.mem_univ j⟩ : (Finset.univ : Finset (Fin (requests core seed).length)))
  let entry := auxiliaryEntry core seed guard initial i
  let v := (unmatched core seed)[i.val]
  have hEntry : entry.2 = ProviderLayout.childDisplacement core v (decide (v.val ∈ core.exceptionalVertices)) :=
    auxiliaryEntry_shift core seed guard initial i
  have hAllowed : AllowedShift guard entry.2 := hEntry.symm ▸
    unmatched_shift_allowed core seed hg hQ hGuard hHub hSort (List.getElem_mem _)
  have hChild : (requests core seed)[j.val].first = v :=
    CoreReturnRequest.auxiliaryRequestEquiv_child (matched core seed) (unmatched core seed) i
  have hParents := first_parent_fixed core seed hg j
  rw [hChild] at hParents
  have hBound := ProviderLayout.fixed_parent_displacement core hg hQ v hParents.1 hParents.2
    (decide (v.val ∈ core.exceptionalVertices))
  have hMag : core.actualRequestShifts (requests core seed) req.val = entry.2.natAbs := by
    unfold actualRequestShifts
    rw [show req.val = j from rfl, hChild, hEntry]
  exact ProviderLayout.exists_auxiliary_step_return core layout req hGuard hAllowed hM hMQ
    (hMag.trans_le (hEntry.symm ▸ hBound.2.1)) hMag

end RequestSeed

end HarmoniousTrees.Compact.ReservoirCoreSetup
