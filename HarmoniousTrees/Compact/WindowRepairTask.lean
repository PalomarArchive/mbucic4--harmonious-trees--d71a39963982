module

public import HarmoniousTrees.Compact.MarkedPaths
public import HarmoniousTrees.Compact.BareGeometry
public import HarmoniousTrees.Compact.FixedClaimTable

@[expose] public section

/-! Interpret a pair of reserved long windows as one repair job.
Its support consists of all internal positions and its additional
restorations are exactly the two lower endpoints. -/

namespace HarmoniousTrees.Compact

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V}

namespace MarkedPath

theorem long_inside (s : MarkedPath parent) (h : s.slice = PathSlice.long) :
    s.inside = s.path.bareInternal.toFinset := by
  ext x
  rw [s.inside_iff,List.mem_toFinset,PathPlace.mem_bareInternal,h]
  exact exists_congr fun i => and_congr (by simp only [PathSlice.long]; omega)
    (and_congr (by simp only [PathSlice.long]; omega) Iff.rfl)

theorem upper_of_long (s : MarkedPath parent) (h : s.slice = PathSlice.long) :
    s.upper = s.path.atPos 1 := by rw [upper,h]; rfl

theorem lower_of_long (s : MarkedPath parent) (h : s.slice = PathSlice.long) :
    s.lower = s.path.atPos 24 := by rw [lower,h]; rfl

end MarkedPath

def windowRepairCost (n r : ℕ) (H : ℤ) :=
  let E : ℤ := ((6*(4+n+r)+1:ℕ):ℤ)+H+H
  max E (5*((20*(64+n+r)+1:ℕ):ℤ)+6*(2*H+2*E))

namespace RepairClaim

variable {base : PartialRows parent root} (A : RepairClaim base) (L R : MarkedPath parent)

def windowTask : RepairTask V :=
  ⟨⟨L.inside ∪ R.inside,∅,A.edges ∪ {L.lower,R.lower}⟩,A.output⟩

theorem windowTask_eq (hl : L.slice = PathSlice.long) (hr : R.slice = PathSlice.long) :
    A.windowTask L R = A.pathTask L.path R.path := by
  unfold windowTask pathTask
  rw [L.long_inside hl,R.long_inside hr,L.lower_of_long hl,R.lower_of_long hr]
  suffices he : L.path.bareInternal.toFinset ∪ R.path.bareInternal.toFinset =
      ([L.path.atPos 12,R.path.atPos 12,L.path.atPos 13,R.path.atPos 13] ++
        L.path.bridgeKeys ++ R.path.bridgeKeys).toFinset by rw [he]
  ext v
  simp only [Finset.mem_union,List.mem_toFinset,PathPlace.bareInternal,PathPlace.bridgeKeys,
    List.mem_append,List.mem_cons,List.not_mem_nil,or_false]
  tauto

theorem install_window (hl : L.slice = PathSlice.long) (hr : R.slice = PathSlice.long)
    (hDis : Disjoint L.path.windowSites R.path.windowSites)
    (hAway : Disjoint A.edges {L.lower,R.lower})
    (hUp : L.upper ∈ base.used ∧ R.upper ∈ base.used)
    (hNonzero : L.upper ≠ root ∧ R.upper ≠ root)
    (hLow : L.lower ∈ base.used ∧ R.lower ∈ base.used)
    (ambient : Finset V) (reserve : Finset ℤ)
    (H : ℤ) (hB : ∀ a ∈ base.rows.map Prod.snd, |a| ≤ H)
    (hA : |A.output| ≤ H ∧ |A.input| ≤ H) :
    (A.windowTask L R).Installable base ambient reserve (windowRepairCost ambient.card reserve.card H) 0 := by
  rw [A.windowTask_eq L R hl hr]
  rw [L.upper_of_long hl,R.upper_of_long hr] at hUp hNonzero
  rw [L.lower_of_long hl,R.lower_of_long hr] at hAway hLow
  let E : ℤ := ((6*(4+ambient.card+reserve.card)+1 : ℕ):ℤ)+H+H
  refine A.pathTask_installable L.path R.path hDis hAway hUp.1 hUp.2 hNonzero.1 hNonzero.2
    ambient reserve _ 0 E (2*H) (add_le_add (add_le_add le_rfl hA.1) hA.2)
    ?_ hLow.1 hLow.2 ⟨le_max_left _ _,le_max_right _ _⟩
  rw [two_mul]
  exact ⟨add_le_add (hB _ (base.value_mem_rows hUp.1)) (hB _ (base.value_mem_rows hLow.1)),
    add_le_add (hB _ (base.value_mem_rows hUp.2)) (hB _ (base.value_mem_rows hLow.2))⟩

end RepairClaim
end HarmoniousTrees.Compact
