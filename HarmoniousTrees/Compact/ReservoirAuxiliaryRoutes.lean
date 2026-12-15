module

public import HarmoniousTrees.Compact.ReservoirPathOwners
public import HarmoniousTrees.Compact.ReservoirWalk

@[expose] public section

/-! Replace each auxiliary step by the corresponding prepared secondary
return path and retain the exact inventory of shifts and sites. -/

namespace HarmoniousTrees.Compact.ReservoirCoreSetup.RequestSeed

open GroupedRankPairs ProviderLayout

variable {V Leaf : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [Fintype G.edgeSet] [DecidableRel G.Adj] {g : V}
variable {O : RootedOrientation G g} {hTree : G.IsTree}
variable {hubs candidates : Finset V} {hubLabel : V → ℤ} {Q I B : ℕ}
variable {rank : {v : V // v ∉ hubs} ≃ Rank I}
variable (core : ReservoirCoreSetup O hTree hubs candidates hubLabel (Q : ℤ) I B rank)
variable {available : V → Finset Leaf} (seed : core.RequestSeed available)

theorem exists_auxiliary_inside {M : ℕ} (layout : RequestLayout core seed M) {guard : ℤ}
    (hGuard : 0 < guard) (hShifts : ∀ d ∈ unmatchedShifts core seed, AllowedShift guard d)
    (paths : PreparedPaths core seed layout guard (-50 * Q)) (values : Batch core layout → ℤ) :
    ∃ inside : ℤ → ℤ → List ℤ, ∀ j : AuxIndex core seed,
      let e := auxiliaryEntry core seed guard (-50 * Q) j
      inside e.1 e.2 = ((paths.path (auxiliaryRequest core seed j) false).leafRoute values).interior := by
  classical
  let initial : ℤ := -50 * Q
  let entries := auxiliaryEntries guard initial (unmatchedShifts core seed)
  let entry := auxiliaryEntry core seed guard initial
  have hNo := (auxiliaryEntries_distinct hGuard initial (unmatchedShifts core seed) hShifts).1
  have hLen : entries.length = (unmatched core seed).length := by
    have h := congrArg List.length (auxiliaryEntries_shifts guard initial (unmatchedShifts core seed))
    simpa only [entries, unmatchedShifts, List.length_map] using h
  have hInj : Function.Injective entry := by
    intro i j he
    have hI : i.val < (entries.map Prod.fst).length := by simpa [hLen] using i.isLt
    have hJ : j.val < (entries.map Prod.fst).length := by simpa [hLen] using j.isLt
    apply Fin.ext
    exact hNo.getElem_inj_iff.mp (show (entries.map Prod.fst)[i.val]'hI = (entries.map Prod.fst)[j.val]'hJ from by
      simp only [List.getElem_map]
      exact congrArg Prod.fst he)
  let inside (current shift : ℤ) : List ℤ :=
    if h : ∃ j, entry j = (current, shift) then
      ((paths.path (auxiliaryRequest core seed h.choose) false).leafRoute values).interior
    else []
  refine ⟨inside, fun j => ?_⟩
  have h : ∃ k, entry k = ((entry j).1, (entry j).2) := ⟨j, rfl⟩
  change inside (entry j).1 (entry j).2 = _
  simp only [inside, dif_pos h]
  rw [hInj (show entry h.choose = entry j from h.choose_spec)]

theorem reservoir_walk_prepared_inventory {M : ℕ} (layout : RequestLayout core seed M) {guard : ℤ}
    (paths : PreparedPaths core seed layout guard (-50 * Q)) (values : Batch core layout → ℤ)
    (inside : ℤ → ℤ → List ℤ) (hInside : ∀ j : AuxIndex core seed,
      let e := auxiliaryEntry core seed guard (-50 * Q) j
      inside e.1 e.2 = ((paths.path (auxiliaryRequest core seed j) false).leafRoute values).interior) :
    let walk := reservoirWalkReturn Q guard (unmatchedShifts core seed) inside
    let returns := List.ofFn (fun j : AuxIndex core seed => (paths.path (auxiliaryRequest core seed j) false).leafRoute values)
    walk.interior.Perm (reservoirWalkSites Q guard (unmatchedShifts core seed) ++ returns.flatMap LeafRoute.interior) ∧
    (walk.arrows.map (fun a => a.2 - a.1)).Perm
      (List.replicate 70 (Q : ℤ) ++ ((returns.flatMap LeafRoute.arrows).map (fun a => a.2 - a.1) ++
        List.replicate (2 * (unmatchedShifts core seed).countP (fun d => decide (d < 0))) guard)) := by
  intro walk returns
  let initial : ℤ := -50 * Q
  let shifts := unmatchedShifts core seed
  let entries := auxiliaryEntries guard initial shifts
  let make (e : ℤ × ℤ) : LeafRoute :=
    let b := walkBlock guard e.1 e.2
    ⟨b.target, b.source, inside e.1 e.2⟩
  have hLength : (unmatched core seed).length = entries.length := by
    have h := congrArg List.length (auxiliaryEntries_shifts guard initial shifts)
    simpa only [entries, shifts, unmatchedShifts, List.length_map] using h.symm
  have hRoutes : entries.map make = returns := by
    apply List.ext_getElem
    · simp only [returns, List.length_map, List.length_ofFn]
      exact hLength.symm
    · intro i hi hj
      let j : AuxIndex core seed := ⟨i, by simpa only [returns, List.length_ofFn] using hj⟩
      have he := paths.auxiliary j values
      simp only [returns, List.getElem_map, List.getElem_ofFn]
      change (make (auxiliaryEntry core seed guard initial j)) = (paths.path (auxiliaryRequest core seed j) false).leafRoute values
      let p := paths.path (auxiliaryRequest core seed j) false
      let e := auxiliaryEntry core seed guard initial j
      let b := walkBlock guard e.1 e.2
      change LeafRoute.mk b.target b.source (inside e.1 e.2) = LeafRoute.mk (p.finish.eval values) (p.start.eval values) (p.leafRoute values).interior
      rw [he.2, he.1, hInside j]
  have hSites : auxiliaryReturnSites guard inside initial shifts = returns.flatMap LeafRoute.interior := by
    rw [auxiliaryReturnSites_eq_flatMap, ← hRoutes, List.flatMap_map]
  have hDemand : auxiliaryPureReturnDemand guard inside initial shifts =
      (returns.flatMap LeafRoute.arrows).map (fun a => a.2 - a.1) := by
    rw [auxiliaryPureReturnDemand_eq_flatMap, ← hRoutes, List.flatMap_map, List.map_flatMap]
  constructor
  · rw [← hSites]
    exact reservoirWalkReturn_inventory Q guard shifts inside
  · rw [← hDemand]
    exact reservoirWalkReturn_shifts Q guard shifts inside

end HarmoniousTrees.Compact.ReservoirCoreSetup.RequestSeed
