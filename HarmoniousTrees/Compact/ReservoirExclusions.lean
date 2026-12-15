module

public import HarmoniousTrees.BoundedSkeletonGraph

@[expose] public section

/-! The direct hub leaves omitted from the integer labelling of the
reservoir. -/

namespace HarmoniousTrees.Compact.ReservoirCoreSetup.RequestSeed

variable {V U D : Type*} {G : SimpleGraph V} {T : SimpleGraph U} {g : V}
variable {hubs : Finset V} {available : V → Finset U}

def unusedHubLeaves (chosen : D ↪ U) : Set U :=
  {w | ∃ v ∈ hubs, w ∈ available v ∧ w ∉ Set.range chosen}

theorem unusedHubLeaves_are_leaves (iso : G ≃g T.induce (skeletonVertices T)) (chosen : D ↪ U)
    (hAvailable : ∀ v w, w ∈ available v ↔ IsLeafAt T w (iso v).val) {w : U}
    (hw : w ∈ unusedHubLeaves (hubs := hubs) (available := available) chosen) :
    ∃ v ∈ hubs, IsLeafAt T w (iso v).val := by
  obtain ⟨v, hv, hLeaf, _⟩ := hw
  exact ⟨v, hv, (hAvailable _ _).mp hLeaf⟩

theorem unusedHubLeaves_eq_single (iso : G ≃g T.induce (skeletonVertices T))
    (chosen : D ↪ U) (hg : g ∈ hubs) (hOnly : ∀ v ∈ hubs, v = g)
    (hAvailable : ∀ v w, w ∈ available v ↔ IsLeafAt T w (iso v).val)
    (hNoHubUsed : ∀ d, chosen d ∉ available g) :
    unusedHubLeaves (hubs := hubs) (available := available) chosen = leafNeighbours T (iso g).val := by
  ext w
  constructor
  · rintro ⟨v, hv, hw, _⟩
    have h := hOnly v hv
    exact (hAvailable g w).mp (h ▸ hw)
  · intro hw
    have h := (hAvailable g w).mpr hw
    refine ⟨g, hg, h, ?_⟩
    rintro ⟨d, rfl⟩
    exact hNoHubUsed d h

end HarmoniousTrees.Compact.ReservoirCoreSetup.RequestSeed
