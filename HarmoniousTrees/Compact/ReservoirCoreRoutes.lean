module

public import HarmoniousTrees.Compact.ReservoirEndpointTable
public import Mathlib.Data.List.FinRange

@[expose] public section

/-! At every actual core edge, the return route goes from its old colour
to its old child label. Leaf matches are the one-edge routes. -/

namespace HarmoniousTrees.Compact.ReservoirCoreSetup.RequestSeed

open GroupedRankPairs ProviderLayout

variable {V Leaf : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [Fintype G.edgeSet] [DecidableRel G.Adj] {g : V}
variable {O : RootedOrientation G g} {hTree : G.IsTree}
variable {hubs candidates : Finset V} {hubLabel : V → ℤ} {Q I B : ℕ}
variable {rank : {v : V // v ∉ hubs} ≃ Rank I}
variable (core : ReservoirCoreSetup O hTree hubs candidates hubLabel (Q : ℤ) I B rank)
variable {available : V → Finset Leaf} (seed : core.RequestSeed available)

variable {M : ℕ} (layout : RequestLayout core seed M) {guard : ℤ}
variable (paths : PreparedPaths core seed layout guard (-50 * Q)) (values : Batch core layout → ℤ)

noncomputable def coreReturnPath (v : routedChildren core seed) : Path core seed layout :=
  let a := coreReturnIndex core seed v
  paths.path a.1 a.2

noncomputable def routeByChild (v : {w : V // w ≠ g}) : LeafRoute :=
  if hv : v ∈ routedChildren core seed then
    coreChildRoute core layout v (decide (v.val ∈ core.exceptionalVertices))
      (coreReturnPath core seed layout paths ⟨v, hv⟩) values
  else
    let label := integerLabel core layout values
    LeafRoute.direct (label v.val + label (O.parent v)) (label v.val)

theorem routeByChild_prepared (v : routedChildren core seed) :
    let label := integerLabel core layout values
    let route := routeByChild core seed layout paths values v.val
    let p := coreReturnPath core seed layout paths v
    let extraSites := if v.val.val ∈ core.providers then [p.finish.eval values, p.start.eval values]
      else if v.val.val ∈ core.exceptionalVertices then [p.start.eval values] else []
    let extraShifts := if v.val.val ∈ core.providers then [label v.val.val, -label v.val.val]
      else if v.val.val ∈ core.exceptionalVertices then [(Q : ℤ)] else []
    route.source = label v.val.val + label (O.parent v.val) ∧ route.target = label v.val.val ∧
      route.interior.Perm ((p.leafRoute values).interior ++ extraSites) ∧
      (route.arrows.map (fun a => a.2 - a.1)).Perm ((p.leafRoute values).arrows.map (fun a => a.2 - a.1) ++ extraShifts) := by
  intro label route p es ed
  have he := preparedPath_coreEndpoints core seed layout paths (coreReturnIndex core seed v) v.val (coreReturnIndex_owner core seed v)
  unfold route routeByChild
  rw [dite_eq_left v.property]
  simpa only [p, es, ed, decide_eq_true_eq] using coreChildRoute_inventory core layout v.val
    (decide (v.val.val ∈ core.exceptionalVertices)) p values (he values)

theorem routeByChild_endpoints (v : {w : V // w ≠ g}) :
    let label := integerLabel core layout values
    let route := routeByChild core seed layout paths values v
    route.source = label v.val + label (O.parent v) ∧ route.target = label v.val := by
  intro label route
  by_cases hv : v ∈ routedChildren core seed
  · exact ⟨(routeByChild_prepared core seed layout paths values ⟨v, hv⟩).1,
      (routeByChild_prepared core seed layout paths values ⟨v, hv⟩).2.1⟩
  · exact ⟨by simp [route, routeByChild, hv, LeafRoute.direct, label], by simp [route, routeByChild, hv, LeafRoute.direct, label]⟩

theorem immediate_child_not_routed (hg : g ∈ hubs) (m : MatchedChildren {v : V // v ≠ g} Leaf)
    (hm : m ∈ matched core seed) {v : {w : V // w ≠ g}} (hv : v ∈ CoreReturnRequest.immediate m) :
    v ∉ routedChildren core seed := by
  have hNo := List.nodup_append.mp (request_inventory core seed hg).1
  intro h
  exact hNo.2.2 v (List.mem_toFinset.mp h) v (List.mem_flatMap.mpr ⟨m, hm, hv⟩) rfl

theorem core_return_coverage (hg : g ∈ hubs) :
    (((routedChildren core seed).toList.map (routeByChild core seed layout paths values)) ++
      ((matched core seed).flatMap CoreReturnRequest.immediate).map (routeByChild core seed layout paths values)).Perm
      (O.otherChildren.map (routeByChild core seed layout paths values)) := by
  classical
  let active := (requests core seed).flatMap CoreReturnRequest.coreChildren
  have hInv := request_inventory core seed hg
  have hPerm : (routedChildren core seed).toList.Perm active := by
    refine (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (List.nodup_append.mp hInv.1).1).mpr ?_
    intro v
    exact Finset.mem_toList.trans List.mem_toFinset
  rw [← List.map_append]
  exact (((hPerm.append_right _).trans hInv.2.1).map _)

theorem prepared_routes_partition (hg : g ∈ hubs) :
    let rs := (Finset.univ : Finset (RequestIndex core seed)).toList
    let route (a : PathIndex core seed) := (paths.path a.1 a.2).leafRoute values
    (((routedChildren core seed).attach.toList.map (fun v => (coreReturnPath core seed layout paths v).leafRoute values)) ++
      List.ofFn (fun j : AuxIndex core seed => (paths.path (auxiliaryRequest core seed j) false).leafRoute values)).Perm
      (rs.flatMap (fun i => [route (i, true), route (i, false)])) := by
  classical
  intro rs route
  let f := Sum.elim (coreReturnIndex core seed) (fun j : AuxIndex core seed => (auxiliaryRequest core seed j, false))
  have hF := return_index_bijective core seed hg
  let L := (routedChildren core seed).attach.toList.map (fun v => (Sum.inl v : (routedChildren core seed) ⊕ AuxIndex core seed))
  let R := List.ofFn (fun j : AuxIndex core seed => (Sum.inr j : (routedChildren core seed) ⊕ AuxIndex core seed))
  have hLR : (L ++ R).Nodup := by
    refine List.nodup_append.mpr ⟨(Finset.nodup_toList _).map Sum.inl_injective,
      List.nodup_ofFn_ofInjective Sum.inr_injective, ?_⟩
    intro x hx y hy he
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hy
    cases he
  have hExact (x : (routedChildren core seed) ⊕ AuxIndex core seed) : x ∈ L ++ R := by
    cases x with
    | inl v => exact List.mem_append_left _ (List.mem_map_of_mem (Finset.mem_toList.mpr (Finset.mem_attach _ _)))
    | inr j => exact List.mem_append_right _ (List.mem_ofFn.mpr ⟨j, rfl⟩)
  let paired := rs.flatMap (fun i => [(i, true), (i, false)])
  have hPaired : paired.Nodup := by
    change (List.product rs [true, false]).Nodup
    exact (Finset.nodup_toList _).product (by decide)
  have hAll (a : PathIndex core seed) : a ∈ paired := by
    apply List.mem_flatMap.mpr
    refine ⟨a.1, Finset.mem_toList.mpr (Finset.mem_univ _), ?_⟩
    rcases a with ⟨a, s⟩
    cases s <;> simp
  have hp : ((L ++ R).map f).Perm paired := by
    apply (List.perm_ext_iff_of_nodup (hLR.map hF.1) hPaired).mpr
    intro a
    refine iff_of_true ?_ (hAll a)
    obtain ⟨x, rfl⟩ := hF.2 a
    exact List.mem_map_of_mem (hExact x)
  have hFin := hp.map route
  simpa [L, R, f, route, paired, coreReturnPath, List.map_flatMap, List.map_append, List.map_map,
    List.map_ofFn, Function.comp_def] using hFin

end HarmoniousTrees.Compact.ReservoirCoreSetup.RequestSeed
