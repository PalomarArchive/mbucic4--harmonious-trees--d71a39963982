module

public import HarmoniousTrees.Compact.OrdinaryProfile
public import HarmoniousTrees.Compact.ReservoirProfile

@[expose] public section

/-! The profile's chosen hubs, heavy parents, and direct leaves on the
induced skeleton used in the reservoir construction. -/

namespace HarmoniousTrees.Compact.HubProfile

open Filter

variable {n : ℕ → ℕ} {G : ∀ i, SimpleGraph (Fin (n i))} (profile : HubProfile n G)

def reservoirHubEmbedding (i : ℕ) (hCore : ∀ j, profile.hubs i j ∈ skeletonVertices (G i)) :
    Fin profile.count ↪ skeletonVertices (G i) :=
  ⟨fun j => ⟨profile.hubs i j, hCore j⟩,
    fun _ _ h => (profile.hubs i).injective (congrArg Subtype.val h)⟩

noncomputable def reservoirCoreHubs (i : ℕ) (hCore : ∀ j, profile.hubs i j ∈ skeletonVertices (G i)) :
    Finset (skeletonVertices (G i)) :=
  Finset.univ.map (profile.reservoirHubEmbedding i hCore)

theorem mem_reservoirCoreHubs (i : ℕ) (hCore : ∀ j, profile.hubs i j ∈ skeletonVertices (G i))
    (v : skeletonVertices (G i)) : v ∈ profile.reservoirCoreHubs i hCore ↔ v.val ∈ profile.hubVertices i := by
  simp only [reservoirCoreHubs, hubVertices, Finset.mem_map, Finset.mem_univ, true_and]
  exact exists_congr (fun j => ⟨congrArg Subtype.val, fun he => Subtype.ext he⟩)

@[simp] theorem reservoirCoreHubs_card (i : ℕ) (hCore : ∀ j, profile.hubs i j ∈ skeletonVertices (G i)) :
    (profile.reservoirCoreHubs i hCore).card = profile.count := by
  simp [reservoirCoreHubs]

theorem reservoirCoreCandidates_disjoint (i : ℕ) (hCore : ∀ j, profile.hubs i j ∈ skeletonVertices (G i)) :
    Disjoint (profile.reservoirCoreHubs i hCore) (profile.reservoirCoreCandidates i) := by
  refine Finset.disjoint_left.mpr fun v hv hc => ?_
  have h := (profile.mem_reservoirCoreCandidates i v).mp hc
  exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 ((profile.mem_reservoirCoreHubs i hCore v).mp hv)

theorem nonhubParents_card_eq (i : ℕ) (hCore : ∀ j, profile.hubs i j ∈ skeletonVertices (G i)) :
    (profile.nonhubParents i).card + profile.count = Nat.card (skeletonVertices (G i)) := by
  classical
  have hs : profile.hubVertices i ⊆ profile.coreVertices i := by
    intro v hv
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hv
    simpa [coreVertices] using hCore j
  rw [← profile.hubVertices_card i, ← profile.coreVertices_card i]
  exact Finset.card_sdiff_add_card_eq_card hs

theorem reservoir_nonhub_core_card (i : ℕ) (hCore : ∀ j, profile.hubs i j ∈ skeletonVertices (G i)) :
    Nat.card {v : skeletonVertices (G i) // v ∉ profile.reservoirCoreHubs i hCore} =
      (profile.nonhubParents i).card := by
  classical
  let into (v : {v : skeletonVertices (G i) // v ∉ profile.reservoirCoreHubs i hCore}) :
      profile.nonhubParents i :=
    ⟨v.val.val, Finset.mem_sdiff.mpr
      ⟨by simpa [coreVertices] using v.val.property,
        fun hv => v.property ((profile.mem_reservoirCoreHubs i hCore v.val).mpr hv)⟩⟩
  let out (v : profile.nonhubParents i) :
      {v : skeletonVertices (G i) // v ∉ profile.reservoirCoreHubs i hCore} :=
    ⟨⟨v.val, by simpa [coreVertices] using (Finset.mem_sdiff.mp v.property).1⟩,
      fun hv => (Finset.mem_sdiff.mp v.property).2 ((profile.mem_reservoirCoreHubs i hCore _).mp hv)⟩
  let e := Equiv.mk into out (fun _ => Subtype.ext (Subtype.ext rfl)) (fun _ => Subtype.ext rfl)
  exact (Nat.card_congr e).trans (by rw [Nat.card_eq_fintype_card, Fintype.card_coe])

theorem eventually_reservoir_nonhub_size (hn : Tendsto n atTop atTop)
    (hGrowing : Tendsto (fun i => Nat.card (skeletonVertices (G i))) atTop atTop) (minimum : ℕ) :
    ∀ᶠ i in atTop, (∀ j, profile.hubs i j ∈ skeletonVertices (G i)) ∧ minimum ≤ (profile.nonhubParents i).card := by
  filter_upwards [profile.eventually_hubs_in_skeleton hn,
    hGrowing.eventually_ge_atTop (minimum + profile.count)] with i hCore hSize
  exact ⟨hCore, by have h := profile.nonhubParents_card_eq i hCore; omega⟩

theorem reservoirCoreLeaves_eq (i : ℕ) (v : skeletonVertices (G i)) :
    profile.reservoirCoreLeaves i v = directLeavesFinset (G i) v.val := by
  classical
  ext w
  simp [reservoirCoreLeaves]

theorem exists_reservoir_leaf_owner (i : ℕ) (root : skeletonVertices (G i)) :
    ∃ owner : Fin (n i) → skeletonVertices (G i),
      ∀ v w, w ∈ profile.reservoirCoreLeaves i v → owner w = v := by
  classical
  let owner (w : Fin (n i)) := if h : ∃ v : skeletonVertices (G i), IsLeafAt (G i) w v.val then h.choose else root
  refine ⟨owner, fun v w hw => ?_⟩
  rw [reservoirCoreLeaves_eq, mem_directLeavesFinset] at hw
  have h : ∃ v : skeletonVertices (G i), IsLeafAt (G i) w v.val := ⟨v, hw⟩
  simp only [owner, dif_pos h]
  exact Subtype.ext (hw.2 _ h.choose_spec.1)

theorem reservoir_offHub_set (i : ℕ) (hCore : ∀ j, profile.hubs i j ∈ skeletonVertices (G i)) :
    (profile.offHubVertices i : Set (Fin (n i))) =
      {w | ∃ v ∈ profile.reservoirCoreHubs i hCore, w ∈ profile.reservoirCoreLeaves i v}ᶜ := by
  classical
  ext w
  change w ∈ profile.offHubVertices i ↔ ¬ ∃ v ∈ profile.reservoirCoreHubs i hCore, w ∈ profile.reservoirCoreLeaves i v
  simp only [offHubVertices, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion]
  apply not_congr
  constructor
  · rintro ⟨j, hj⟩
    refine ⟨profile.reservoirHubEmbedding i hCore j, Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩, ?_⟩
    rwa [reservoirCoreLeaves_eq]
  · rintro ⟨v, hv, hw⟩
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hv
    exact ⟨j, by rw [profile.reservoirCoreLeaves_eq] at hw; exact hw⟩

end HarmoniousTrees.Compact.HubProfile
