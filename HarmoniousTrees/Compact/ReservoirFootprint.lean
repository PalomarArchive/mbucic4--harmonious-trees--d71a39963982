module

public import HarmoniousTrees.Compact.ReservoirFootprintKeys
public import HarmoniousTrees.Compact.ReservoirRouteNetwork
public import HarmoniousTrees.Compact.LayoutSites

@[expose] public section

/-! Compare the network's actual label/colour footprint to the affine site
table, including every extension, physical walk site and return interior. -/

namespace HarmoniousTrees.Compact.ReservoirCoreSetup.RequestSeed

open GroupedRankPairs ProviderLayout RankedAffine

variable {V Leaf : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [Fintype G.edgeSet] [DecidableRel G.Adj] {g : V}
variable {O : RootedOrientation G g} {hTree : G.IsTree}
variable {hubs candidates : Finset V} {hubLabel : V → ℤ} {Q I B : ℕ}
variable {rank : {v : V // v ∉ hubs} ≃ Rank I}
variable (core : ReservoirCoreSetup O hTree hubs candidates hubLabel (Q : ℤ) I B rank)
variable {available : V → Finset Leaf} (seed : core.RequestSeed available)
variable {M : ℕ} (layout : RequestLayout core seed M) [Nonempty (Batch core layout)]

theorem reservoir_footprint_nodup (hg : g ∈ hubs) {guard : ℤ}
    (paths : PreparedPaths core seed layout guard (-50 * Q)) (values : Batch core layout → ℤ)
    (hVal : Function.Injective (fun s =>
      (layoutForm (actualEarlier core seed layout guard) (fun a : PathIndex core seed => paths.path a.1 a.2) s).eval values))
    (inside : ℤ → ℤ → List ℤ) (hInside : ∀ j : AuxIndex core seed,
      let e := auxiliaryEntry core seed guard (-50 * Q) j
      inside e.1 e.2 = ((paths.path (auxiliaryRequest core seed j) false).leafRoute values).interior) :
    let label := integerLabel core layout values
    let routes := reservoirReturnNetwork core seed layout paths values inside
    let W := reservoirWalkLeast Q guard (unmatchedShifts core seed)
    (W :: 0 :: (O.rootChildren.map (label ∘ Subtype.val) ++
      (O.otherChildren.map (label ∘ Subtype.val) ++ (O.otherChildren.map (O.childColour label) ++ routes.flatMap LeafRoute.interior)))).Nodup := by
  classical
  intro label routes W
  let earlier := actualEarlier core seed layout guard
  let eval (k : ActualOldKey core seed guard) := ((earlier k).form layout.allocation.batchDigit).eval values
  let requests := (Finset.univ : Finset (RequestIndex core seed)).toList
  let path (a : PathIndex core seed) := paths.path a.1 a.2
  let pathKeys := List.product requests [true, false]
  let pure := pathKeys.flatMap (fun a => ((path a).leafRoute values).interior)
  let vs := (routedChildren core seed).attach.toList
  let base := 0 :: (O.rootChildren.map (label ∘ Subtype.val) ++ (O.otherChildren.map (label ∘ Subtype.val) ++
    O.otherChildren.map (O.childColour label)))
  let walk := reservoirWalkSites Q guard (unmatchedShifts core seed)
  let aux := (List.ofFn (fun j : AuxIndex core seed => (paths.path (auxiliaryRequest core seed j) false).leafRoute values)).flatMap LeafRoute.interior
  let pureCore := vs.flatMap (fun v => ((coreReturnPath core seed layout paths v).leafRoute values).interior)
  let extra (v : routedChildren core seed) : List ℤ :=
    let p := coreReturnPath core seed layout paths v
    if v.val.val ∈ core.providers then [p.finish.eval values, p.start.eval values]
    else if v.val.val ∈ core.exceptionalVertices then [p.start.eval values] else []
  have hOld : Function.Injective eval := hVal.comp Sum.inl_injective
  have hCore := actualEarlier_core_labelled core seed layout hg guard values hOld
  have hPathKeys : pathKeys.Nodup := (Finset.nodup_toList _).product (by decide)
  have hNo := layout_sites_nodup earlier path values hVal (earlierFootprintKeys core seed guard) pathKeys
    (earlierFootprintKeys_nodup core seed layout hg guard values hOld) hPathKeys
  have hBase := baseFootprint_values core seed layout hg guard values hCore.1
  have hWalk := walkFootprint_values core seed layout guard values
  have hExtra := correctionFootprint_values core seed layout hg paths values
  have hSites : (earlierFootprintKeys core seed guard).map eval = base ++ (W :: walk) ++ vs.flatMap extra := by
    have hExtras : ((vs.flatMap (correctionFootprintKeys core seed guard)).map (eval ∘ Sum.inr)) = vs.flatMap extra := by
      rw [List.map_flatMap]
      exact List.flatMap_congr (fun v _ => hExtra v)
    change (List.map eval (List.map Sum.inl (baseFootprintKeys core) ++
      List.map Sum.inr (walkFootprintKeys core seed guard ++ vs.flatMap (correctionFootprintKeys core seed guard)))) = _
    rw [List.map_append, List.map_map, List.map_map, List.map_append, hExtras]
    change (baseFootprintKeys core).map (eval ∘ Sum.inl) = base at hBase
    change (walkFootprintKeys core seed guard).map (eval ∘ Sum.inr) = W :: walk at hWalk
    rw [hBase, hWalk, List.append_assoc]
  have hPure : (pureCore ++ aux).Perm pure := by
    have h := (prepared_routes_partition core seed layout paths values hg).flatMap_right LeafRoute.interior
    simpa only [pureCore, aux, pure, pathKeys, path, requests, vs, List.product, List.flatMap_append,
      List.flatMap_map, List.flatMap_assoc, List.flatMap_cons, List.flatMap_nil, List.append_nil] using h
  have hAux : (reservoirWalkReturn Q guard (unmatchedShifts core seed) inside).interior.Perm (walk ++ aux) :=
    (reservoir_walk_prepared_inventory core seed layout paths values inside hInside).1
  have hCoreReturns : ((O.otherChildren.map (routeByChild core seed layout paths values)).flatMap LeafRoute.interior).Perm
      (pureCore ++ vs.flatMap extra) := by
    have hActive : (vs.flatMap (fun v => (routeByChild core seed layout paths values v.val).interior)).Perm
        (pureCore ++ vs.flatMap extra) := by
      refine (List.Perm.flatMap_left vs (fun v _ => (routeByChild_prepared core seed layout paths values v).2.2.1)).trans ?_
      exact (List.flatMap_append_perm vs _ _).symm
    have hAttach : (vs.map Subtype.val).Perm (routedChildren core seed).toList := by
      refine (List.perm_ext_iff_of_nodup ((Finset.nodup_toList _).map Subtype.val_injective) (Finset.nodup_toList _)).mpr ?_
      intro v
      simp only [vs, Finset.mem_toList, List.mem_map, Finset.mem_attach, true_and]
      exact ⟨fun ⟨w, hw⟩ => hw ▸ w.property, fun hv => ⟨⟨v, hv⟩, rfl⟩⟩
    have hEmpty : (((matched core seed).flatMap CoreReturnRequest.immediate).map (routeByChild core seed layout paths values)).flatMap
        LeafRoute.interior = [] := by
      rw [List.flatMap_map]
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro z hz
      obtain ⟨v,hv,he⟩ := List.mem_flatMap.mp hz
      obtain ⟨m, hm, hvm⟩ := List.mem_flatMap.mp hv
      simp [routeByChild, immediate_child_not_routed core seed hg m hm hvm, LeafRoute.direct] at he
    have hPart := (core_return_coverage core seed layout paths values hg).symm.flatMap_right LeafRoute.interior
    rw [List.flatMap_append, hEmpty, List.append_nil] at hPart
    have hFirst := hAttach.symm.flatMap_right (fun v => (routeByChild core seed layout paths values v).interior)
    simp only [List.flatMap_map] at hFirst hPart ⊢
    exact hPart.trans (hFirst.trans hActive)
  have hFull : (routes.flatMap LeafRoute.interior).Perm ((walk ++ aux) ++ (pureCore ++ vs.flatMap extra)) :=
    hAux.append hCoreReturns
  change ((earlierFootprintKeys core seed guard).map eval ++ pure).Nodup at hNo
  rw [hSites] at hNo
  suffices h : ([W] ++ base ++ routes.flatMap LeafRoute.interior).Perm (base ++ (W :: walk) ++ vs.flatMap extra ++ pure) by
    simpa only [base, List.singleton_append, List.cons_append, List.nil_append, List.append_assoc] using h.nodup_iff.mpr hNo
  refine (((hFull.append_left base).append_left [W])).trans ?_
  refine List.Perm.trans ?_ (hPure.append_left (base ++ (W :: walk) ++ vs.flatMap extra))
  apply Multiset.coe_eq_coe.mp
  rw [show W :: walk = [W] ++ walk from rfl]
  simp only [← Multiset.coe_add]
  ac_rfl

end HarmoniousTrees.Compact.ReservoirCoreSetup.RequestSeed
