module

public import HarmoniousTrees.Compact.ReservoirRouteNetwork
public import HarmoniousTrees.Compact.ReservoirSiteBounds

@[expose] public section

/-! Verify the integer interval for the full route footprint, with the
physical walk's last site giving the least label. -/

namespace HarmoniousTrees.Compact.ReservoirCoreSetup.RequestSeed

open GroupedRankPairs ProviderLayout

variable {V Leaf : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [Fintype G.edgeSet] [DecidableRel G.Adj] {g : V}
variable {O : RootedOrientation G g} {hTree : G.IsTree}
variable {hubs candidates : Finset V} {hubLabel : V → ℤ} {Q I B : ℕ}
variable {rank : {v : V // v ∉ hubs} ≃ Rank I}
variable (core : ReservoirCoreSetup O hTree hubs candidates hubLabel (Q : ℤ) I B rank)
variable {available : V → Finset Leaf} (seed : core.RequestSeed available)
variable {M : ℕ} (layout : RequestLayout core seed M)

theorem reservoir_network_bounds (hg : g ∈ hubs) (hQ : 0 < Q) (hM : 0 < M) (hMQ : M ≤ Q)
    {guard : ℤ} (hGuard : 0 < guard) (hShifts : ∀ d ∈ unmatchedShifts core seed, AllowedShift guard d)
    (paths : PreparedPaths core seed layout guard (-50 * Q)) (values : Batch core layout → ℤ)
    (hValues : ∀ b, values b ∈ Set.Icc (8 * (Q : ℤ)) (9 * (Q : ℤ)))
    (inside : ℤ → ℤ → List ℤ) (hInside : ∀ j : AuxIndex core seed,
      let e := auxiliaryEntry core seed guard (-50 * Q) j
      inside e.1 e.2 = ((paths.path (auxiliaryRequest core seed j) false).leafRoute values).interior) :
    let label := integerLabel core layout values
    let routes := reservoirReturnNetwork core seed layout paths values inside
    let W := reservoirWalkLeast Q guard (unmatchedShifts core seed)
    let footprint := W :: 0 :: (O.rootChildren.map (label ∘ Subtype.val) ++
      (O.otherChildren.map (label ∘ Subtype.val) ++ (O.otherChildren.map (O.childColour label) ++ routes.flatMap LeafRoute.interior)))
    ∀ x ∈ footprint, x ∈ Set.Icc W (45 * (Q : ℤ)) := by
  classical
  intro label routes W footprint x hx
  have hQi : 0 < (Q : ℤ) := by exact_mod_cast hQ
  have hW : W ≤ -70 * (Q : ℤ) := reservoirWalkLeast_le hGuard (unmatchedShifts core seed) hShifts
  have hShift (i) (_ : i ∈ (Finset.univ : Finset (RequestIndex core seed))) := actualRequestShift_le core seed hg hQ i
  have hAbs (v : V) : -(13 * (Q : ℤ)) ≤ label v ∧ label v ≤ 13 * Q :=
    abs_le.mp (integerLabel_abs_le core layout values hM hMQ hShift hValues v)
  have hLabel (v : V) : label v ∈ Set.Icc W (45 * (Q : ℤ)) := by
    have h := hAbs v
    exact ⟨by omega, by omega⟩
  have hPure (a : PathIndex core seed) := preparedPath_interiors_bounded core seed layout hg hQ hM hMQ hGuard hShifts paths values hValues a
  have hPureInterior (a : PathIndex core seed) (y : ℤ) (hy : y ∈ ((paths.path a.1 a.2).leafRoute values).interior) :
      y ∈ Set.Icc W (45 * (Q : ℤ)) := by
    obtain ⟨hyL, hyU⟩ := (hPure a).2.2 y hy
    exact ⟨by omega, hyU⟩
  simp only [footprint, List.mem_cons, List.mem_append] at hx
  rcases hx with rfl | rfl | h | h | h | h
  · exact ⟨le_rfl, by omega⟩
  · exact ⟨by omega, by omega⟩
  · obtain ⟨v, _, rfl⟩ := List.mem_map.mp h
    exact hLabel v.val
  · obtain ⟨v, _, rfl⟩ := List.mem_map.mp h
    exact hLabel v.val
  · obtain ⟨v, _, rfl⟩ := List.mem_map.mp h
    have hV := hAbs v.val
    have hP := hAbs (O.parent v)
    change label v.val + label (O.parent v) ∈ Set.Icc W _
    exact ⟨by omega, by omega⟩
  · let walk := reservoirWalkReturn Q guard (unmatchedShifts core seed) inside
    change x ∈ walk.interior ++ (O.otherChildren.map (routeByChild core seed layout paths values)).flatMap LeafRoute.interior at h
    rcases List.mem_append.mp h with hWalk | hCore
    · have hp := (reservoir_walk_prepared_inventory core seed layout paths values inside hInside).1
      rcases List.mem_append.mp (hp.mem_iff.mp hWalk) with hPhysical | hReturn
      · obtain ⟨hxLow, hxUp⟩ := (reservoirWalkSites_distinct hQi hGuard (unmatchedShifts core seed) hShifts).2 _ hPhysical
        refine ⟨hxLow.le, ?_⟩
        rcases hxUp with hxNeg | ⟨n, _, _, hn⟩
        · omega
        · rw [hn]
          exact (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Int.natCast_nonneg n)) hQi.le).trans (by omega)
      · obtain ⟨r, hr, hxIn⟩ := List.mem_flatMap.mp hReturn
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
        exact hPureInterior (auxiliaryRequest core seed j, false) x hxIn
    · rw [List.flatMap_map] at hCore
      obtain ⟨v, _, hxIn⟩ := List.mem_flatMap.mp hCore
      by_cases hv : v ∈ routedChildren core seed
      · let rv : routedChildren core seed := ⟨v, hv⟩
        let a := coreReturnIndex core seed rv
        let p := paths.path a.1 a.2
        have hInv := (routeByChild_prepared core seed layout paths values rv).2.2.1
        rcases List.mem_append.mp (hInv.mem_iff.mp hxIn) with hReturn | hExtra
        · exact hPureInterior a x hReturn
        · have hEnd : p.finish.eval values ∈ Set.Icc W (45 * (Q : ℤ)) :=
            ⟨by have h := (hPure a).2.1.1; unfold p; omega, by have h := (hPure a).2.1.2; unfold p; omega⟩
          have hStart : p.start.eval values ∈ Set.Icc W (45 * (Q : ℤ)) :=
            ⟨by have h := (hPure a).1.1; unfold p; omega, by have h := (hPure a).1.2; unfold p; omega⟩
          change x ∈ (if v.val ∈ core.providers then [p.finish.eval values, p.start.eval values]
              else if v.val ∈ core.exceptionalVertices then [p.start.eval values] else []) at hExtra
          split at hExtra
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hExtra
            rcases hExtra with rfl | rfl
            · exact hEnd
            · exact hStart
          · split at hExtra
            · simp only [List.mem_singleton] at hExtra
              exact hExtra.symm ▸ hStart
            · simp at hExtra
      · simp [routeByChild, hv, LeafRoute.direct] at hxIn

end HarmoniousTrees.Compact.ReservoirCoreSetup.RequestSeed
