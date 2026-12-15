module

public import HarmoniousTrees.Compact.ReservoirCoreRoutes
public import HarmoniousTrees.Compact.ReservoirAuxiliaryRoutes
public import HarmoniousTrees.Compact.SelectedRoutes

@[expose] public section

/-! The reservoir's route network has one return for each nonroot core
colour and one return from the physical walk's least label to the root. -/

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

noncomputable def reservoirReturnNetwork (inside : ℤ → ℤ → List ℤ) : List LeafRoute :=
  reservoirWalkReturn Q guard (unmatchedShifts core seed) inside ::
    O.otherChildren.map (routeByChild core seed layout paths values)

theorem reservoirReturnNetwork_endpoints (inside : ℤ → ℤ → List ℤ) :
    let routes := reservoirReturnNetwork core seed layout paths values inside
    let label := integerLabel core layout values
    let W := reservoirWalkLeast Q guard (unmatchedShifts core seed)
    routes.map LeafRoute.source = W :: O.otherChildren.map (O.childColour label) ∧
    routes.map LeafRoute.target = 0 :: O.otherChildren.map (label ∘ Subtype.val) := by
  intro routes label W
  simp only [routes, reservoirReturnNetwork, List.map_cons, reservoirWalkReturn_source, reservoirWalkReturn_target, List.map_map]
  refine ⟨congrArg (List.cons W) ?_, congrArg (List.cons 0) ?_⟩ <;> apply List.map_congr_left
  · intro v _
    exact (routeByChild_endpoints core seed layout paths values v).1
  · intro v _
    exact (routeByChild_endpoints core seed layout paths values v).2

theorem complete_reservoir_network_from_shifts {U Demand : Type*} {T : SimpleGraph U} {skeleton : Set U}
    (iso : G ≃g T.induce skeleton) [Nonempty (Batch core layout)] (hg : g ∈ hubs)
    (hVal : Function.Injective (fun k => ((actualEarlier core seed layout guard k).form layout.allocation.batchDigit).eval values))
    (inside : ℤ → ℤ → List ℤ) (upper : ℤ) (chosen : Demand ↪ U) (parent : Demand → skeleton)
    (hChosen : ∀ d, chosen d ∉ skeleton) (hLeaf : ∀ d, IsLeafAt T (chosen d) (parent d).val)
    (keys : List Demand) (hKeys : keys.Nodup) (hCover : ∀ d, d ∈ keys) :
    let label := integerLabel core layout values
    let old := label ∘ iso.symm
    let routes := reservoirReturnNetwork core seed layout paths values inside
    let W := reservoirWalkLeast Q guard (unmatchedShifts core seed)
    let footprint := W :: 0 :: (O.rootChildren.map (label ∘ Subtype.val) ++
      (O.otherChildren.map (label ∘ Subtype.val) ++ (O.otherChildren.map (O.childColour label) ++ routes.flatMap LeafRoute.interior)))
    footprint.Nodup → (∀ x ∈ footprint, x ∈ Set.Icc W upper) →
    (keys.map (old ∘ parent)).Perm ((routes.flatMap LeafRoute.arrows).map (fun a => a.2 - a.1)) →
      ∃ label : (skeleton ∪ Set.range chosen : Set U) → ℤ,
        Function.Injective label ∧ HasDistinctEdgeSums (T.induce (skeleton ∪ Set.range chosen)) label ∧
        (∀ v : skeleton, label ⟨v.val, Or.inl v.property⟩ = old v) ∧
        (∀ v, label v ∈ Set.Icc W upper) ∧ W ∈ Set.range label ∧
        Set.range (fun e : (T.induce (skeleton ∪ Set.range chosen)).edgeSet => edgeSum label e.val) = Set.range label \ {W} := by
  classical
  intro label old routes W footprint hSites hBounds hShift
  have hCore := actualEarlier_core_labelled core seed layout hg guard values hVal
  have hEndpoints := reservoirReturnNetwork_endpoints core seed layout paths values inside
  have hRows : Set.range old = Set.range label := iso.symm.surjective.range_comp _
  have hColours : Set.range (fun e : (T.induce skeleton).edgeSet => edgeSum old e.val) =
      Set.range (fun e : G.edgeSet => edgeSum label e.val) := by
    have he (e : (T.induce skeleton).edgeSet) : edgeSum old e.val = edgeSum label (iso.symm.mapEdgeSet e).val :=
      edgeSum_comp iso.symm label e.val
    rw [show (fun e : (T.induce skeleton).edgeSet => edgeSum old e.val) =
      (fun e : G.edgeSet => edgeSum label e.val) ∘ iso.symm.mapEdgeSet from funext he]
    exact iso.symm.mapEdgeSet.surjective.range_comp _
  exact complete_selected_routes_from_shifts skeleton old (hCore.2.2.1.comp iso.symm.injective)
    (hCore.2.2.2.1.comp_iso iso.symm) routes _ _ _ W upper (hRows.trans hCore.2.2.2.2.1)
    (hColours.trans hCore.2.2.2.2.2.1) (.of_eq hEndpoints.1) (.of_eq hEndpoints.2) hSites hBounds chosen parent
    hChosen hLeaf keys hKeys hCover hShift

end HarmoniousTrees.Compact.ReservoirCoreSetup.RequestSeed
