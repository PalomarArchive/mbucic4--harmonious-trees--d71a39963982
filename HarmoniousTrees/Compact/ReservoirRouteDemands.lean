module

public import HarmoniousTrees.Compact.ReservoirRouteNetwork
public import HarmoniousTrees.Compact.ReservoirImmediate
public import HarmoniousTrees.Compact.ReservoirDigitInventory

@[expose] public section

/-! Sum the shift inventories of the core and auxiliary returns. The
ordinary digit demand is independent of the extra extension and guard leaves. -/

namespace HarmoniousTrees.Compact.ReservoirCoreSetup.RequestSeed

open GroupedRankPairs ProviderLayout
open scoped List

variable {V Leaf : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [Fintype G.edgeSet] [DecidableRel G.Adj] {g : V}
variable {O : RootedOrientation G g} {hTree : G.IsTree}
variable {hubs candidates : Finset V} {hubLabel : V → ℤ} {Q I B : ℕ}
variable {rank : {v : V // v ∉ hubs} ≃ Rank I}
variable (core : ReservoirCoreSetup O hTree hubs candidates hubLabel (Q : ℤ) I B rank)
variable {available : V → Finset Leaf} (seed : core.RequestSeed available)
variable {M : ℕ} (layout : RequestLayout core seed M) {guard : ℤ}
variable (paths : PreparedPaths core seed layout guard (-50 * Q)) (values : Batch core layout → ℤ)

def shifts (route : LeafRoute) : List ℤ := route.arrows.map (fun a => a.2 - a.1)

noncomputable def childCorrections (label : V → ℤ) (v : {w : V // w ≠ g}) : List ℤ :=
  if v.val ∈ core.providers then [label v.val, -label v.val]
  else if v.val ∈ core.exceptionalVertices then [(Q : ℤ)] else []

theorem routed_core_shift_inventory :
    let label := integerLabel core layout values
    let vs := (routedChildren core seed).attach.toList
    let actual := vs.map (fun v => routeByChild core seed layout paths values v.val)
    let pure := vs.map (fun v => (coreReturnPath core seed layout paths v).leafRoute values)
    (actual.flatMap shifts).Perm (pure.flatMap shifts ++ vs.flatMap (fun v => childCorrections core label v.val)) := by
  intro label vs actual pure
  have hByChild : (actual.flatMap shifts).Perm
      (vs.flatMap (fun v => shifts ((coreReturnPath core seed layout paths v).leafRoute values) ++ childCorrections core label v.val)) := by
    change ((vs.map (fun v => routeByChild core seed layout paths values v.val)).flatMap shifts).Perm _
    rw [List.flatMap_map]
    apply List.Perm.flatMap_left
    intro v _
    exact (routeByChild_prepared core seed layout paths values v).2.2.2
  refine hByChild.trans ?_
  change _ ~ ((vs.map (fun v => (coreReturnPath core seed layout paths v).leafRoute values)).flatMap shifts) ++ _
  rw [List.flatMap_map]
  exact (List.flatMap_append_perm vs _ _).symm

theorem immediate_core_shift_inventory (hg : g ∈ hubs) (owner : Leaf → V)
    (hOpposite : ∀ m ∈ matched core seed,
      Sum.elim (MatchedChildren.coreArrowShift (integerCoreArrow (O := O) (integerLabel core layout values)))
          (integerLabel core layout values ∘ owner) m.left +
        Sum.elim (MatchedChildren.coreArrowShift (integerCoreArrow (O := O) (integerLabel core layout values)))
          (integerLabel core layout values ∘ owner) m.right = 0) :
    ((((matched core seed).flatMap CoreReturnRequest.immediate).map (routeByChild core seed layout paths values)).flatMap shifts) =
      ((matched core seed).flatMap MatchedChildren.directLeaves).map (integerLabel core layout values ∘ owner) := by
  let label := integerLabel core layout values
  let arrow := integerCoreArrow (O := O) label
  have hRoutes : ((matched core seed).flatMap CoreReturnRequest.immediate).map (routeByChild core seed layout paths values) =
      (matched core seed).flatMap (MatchedChildren.immediateRoutes arrow) := by
    rw [List.map_flatMap]
    apply List.flatMap_congr
    intro m hm
    cases m with
    | coreCore _ _ => rfl
    | leafLeaf _ _ => rfl
    | coreLeaf c l =>
      have hc := immediate_child_not_routed core seed hg (.coreLeaf c l) hm List.mem_cons_self
      simp [CoreReturnRequest.immediate, MatchedChildren.immediateRoutes, routeByChild, hc, arrow, integerCoreArrow, label]
    | leafCore l c =>
      have hc := immediate_child_not_routed core seed hg (.leafCore l c) hm List.mem_cons_self
      simp [CoreReturnRequest.immediate, MatchedChildren.immediateRoutes, routeByChild, hc, arrow, integerCoreArrow, label]
  rw [hRoutes]
  have h := matched_immediate_shifts core seed label owner hOpposite
  rw [List.map_flatMap] at h
  exact h

theorem reservoir_network_shift_inventory [Nonempty (Batch core layout)] (hg : g ∈ hubs) (owner : Leaf → V)
    (hOpposite : ∀ m ∈ matched core seed,
      Sum.elim (MatchedChildren.coreArrowShift (integerCoreArrow (O := O) (integerLabel core layout values)))
          (integerLabel core layout values ∘ owner) m.left +
        Sum.elim (MatchedChildren.coreArrowShift (integerCoreArrow (O := O) (integerLabel core layout values)))
          (integerLabel core layout values ∘ owner) m.right = 0)
    (inside : ℤ → ℤ → List ℤ) (hInside : ∀ j : AuxIndex core seed,
      let e := auxiliaryEntry core seed guard (-50 * Q) j
      inside e.1 e.2 = ((paths.path (auxiliaryRequest core seed j) false).leafRoute values).interior) :
    let label := integerLabel core layout values
    let routes := reservoirReturnNetwork core seed layout paths values inside
    let digit := (allocatedRequests core seed).flatMap ProviderAllocation.requestLeafDemands
    let digitShifts := digit.map (fun d => label (layout.allocation.batchLeafParent (vertexSlots core layout) d).val)
    let extra := (routedChildren core seed).attach.toList.flatMap (fun v => childCorrections core label v.val)
    let qShifts := List.replicate 70 (Q : ℤ)
    let guardShifts := List.replicate (2 * (unmatchedShifts core seed).countP (fun d => decide (d < 0))) guard
    let immediate := ((matched core seed).flatMap MatchedChildren.directLeaves).map (label ∘ owner)
    ((routes.flatMap LeafRoute.arrows).map (fun a => a.2 - a.1)).Perm
      (digitShifts ++ extra ++ qShifts ++ guardShifts ++ immediate) := by
  intro label routes digit digitShifts extra qShifts guardShifts immediate
  let aux := List.ofFn (fun j : AuxIndex core seed => (paths.path (auxiliaryRequest core seed j) false).leafRoute values)
  let pureCore := (routedChildren core seed).attach.toList.map (fun v => (coreReturnPath core seed layout paths v).leafRoute values)
  let coreRoutes := O.otherChildren.map (routeByChild core seed layout paths values)
  let W := reservoirWalkReturn Q guard (unmatchedShifts core seed) inside
  have hAux : (shifts W).Perm (qShifts ++ (aux.flatMap shifts ++ guardShifts)) := by
    have h := (reservoir_walk_prepared_inventory core seed layout paths values inside hInside).2
    simp only [List.map_flatMap] at h
    exact h
  have hCore : (coreRoutes.flatMap shifts).Perm (pureCore.flatMap shifts ++ extra ++ immediate) := by
    have hCover := (core_return_coverage core seed layout paths values hg).symm.flatMap_right shifts
    have hActive : (((routedChildren core seed).toList.map (routeByChild core seed layout paths values)).flatMap shifts).Perm
        (pureCore.flatMap shifts ++ extra) := by
      have hAttach : ((routedChildren core seed).attach.toList.map Subtype.val).Perm (routedChildren core seed).toList := by
        refine (List.perm_ext_iff_of_nodup ((Finset.nodup_toList _).map Subtype.val_injective) (Finset.nodup_toList _)).mpr ?_
        intro v
        simp only [Finset.mem_toList, List.mem_map, Finset.mem_attach, true_and]
        exact ⟨fun ⟨w, hw⟩ => hw ▸ w.property, fun hv => ⟨⟨v, hv⟩, rfl⟩⟩
      have h := (hAttach.map (routeByChild core seed layout paths values)).flatMap_right shifts
      refine h.symm.trans ?_
      simpa only [List.map_map, Function.comp_def, pureCore, extra] using routed_core_shift_inventory core seed layout paths values
    rw [List.flatMap_append, immediate_core_shift_inventory core seed layout paths values hg owner hOpposite] at hCover
    exact hCover.trans (hActive.append_right _)
  have hDigit : ((pureCore ++ aux).flatMap shifts).Perm digitShifts := by
    have hParts := (prepared_routes_partition core seed layout paths values hg).flatMap_right shifts
    have hRequests : ((allocatedRequests core seed).map Subtype.val).Perm (Finset.univ : Finset (RequestIndex core seed)).toList := by
      apply (List.perm_ext_iff_of_nodup ((allocatedRequests_exact core seed).1.map Subtype.val_injective) (Finset.nodup_toList _)).mpr
      intro i
      refine iff_of_true ?_ (Finset.mem_toList.mpr (Finset.mem_univ _))
      exact List.mem_map.mpr ⟨⟨i, Finset.mem_univ _⟩, (allocatedRequests_exact core seed).2 _, rfl⟩
    have hRel := hRequests.symm.flatMap_right (fun i => [((paths.path i true).leafRoute values), ((paths.path i false).leafRoute values)])
    have hRoute := hParts.trans (hRel.flatMap_right shifts)
    refine hRoute.trans ?_
    have hDigit := (prepared_digit_requests core seed layout paths values).2.2
    simpa only [List.flatMap_map, List.flatMap_assoc, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.map_flatMap, List.map_append, shifts, digitShifts, digit, label] using hDigit
  rw [List.map_flatMap]
  change ((shifts W) ++ coreRoutes.flatMap shifts).Perm _
  refine (hAux.append hCore).trans ?_
  rw [List.flatMap_append] at hDigit
  have hSwap : (qShifts ++ (aux.flatMap shifts ++ guardShifts) ++ (pureCore.flatMap shifts ++ extra ++ immediate)).Perm
      ((pureCore.flatMap shifts ++ aux.flatMap shifts) ++ extra ++ qShifts ++ guardShifts ++ immediate) := by
    apply Multiset.coe_eq_coe.mp
    simp only [← Multiset.coe_add]
    ac_rfl
  exact hSwap.trans ((((hDigit.append_right extra).append_right qShifts).append_right guardShifts).append_right immediate)

end HarmoniousTrees.Compact.ReservoirCoreSetup.RequestSeed
