module

public import HarmoniousTrees.Compact.OrdinaryHeavy
public import HarmoniousTrees.Compact.ReservoirScales

@[expose] public section

/-! Use the same heavy-parent threshold in the ordinary and reservoir
branches of the compact manuscript. -/

namespace HarmoniousTrees.Compact.HubProfile

open Filter

attribute [local irreducible] ordinaryDenominator

variable {n : ℕ → ℕ} {G : ∀ i, SimpleGraph (Fin (n i))} (profile : HubProfile n G)

noncomputable def reservoirDensity : ℝ := 1 / ((2 * ordinaryDenominator : ℕ) : ℝ)

noncomputable def reservoirBlockSize : ℕ := ⌈100 / reservoirDensity⌉₊

theorem frequently_reservoir_candidates (h : ¬profile.SmallHeavy) :
    let B := reservoirBlockSize
    100 ≤ B ∧ ∃ᶠ i in atTop,
      100 * ((profile.nonhubParents i).card / B) ≤ (profile.heavy i (4 * B - 1)).card ∧
      ∀ v ∈ profile.heavy i (4 * B - 1), 4 * B ≤ leafNeighbourCount (G i) v := by
  intro B
  have hDen : (2 : ℝ) ≤ ((2 * ordinaryDenominator : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_le_mul_left 2 ordinaryDenominator_pos
  have hDenPos : 0 < ((2 * ordinaryDenominator : ℕ) : ℝ) := by linarith
  have hPos : 0 < reservoirDensity := by unfold reservoirDensity; exact div_pos (by norm_num) hDenPos
  have hLe : reservoirDensity ≤ 1 := by
    unfold reservoirDensity
    exact (div_le_iff₀ hDenPos).mpr (by simpa only [one_mul] using (show (1 : ℝ) ≤ ((2 * ordinaryDenominator : ℕ) : ℝ) by linarith))
  have hB : 100 ≤ B := (provider_candidate_count (I := 0) (candidates := 0) hPos hLe (by simp)).1
  refine ⟨hB, (profile.not_smallHeavy_frequent_density h (4 * B - 1)).mono ?_⟩
  intro i hi
  refine ⟨(provider_candidate_count hPos hLe hi).2, ?_⟩
  intro v hv
  have hHeavy := (Finset.mem_filter.mp hv).2
  omega

noncomputable def reservoirCoreCandidates (i : ℕ) : Finset (skeletonVertices (G i)) := by
  classical
  letI : Fintype (skeletonVertices (G i)) := Fintype.ofFinite _
  exact Finset.univ.filter (fun v => v.val ∈ profile.heavy i (4 * reservoirBlockSize - 1))

theorem mem_reservoirCoreCandidates (i : ℕ) (v : skeletonVertices (G i)) :
    v ∈ profile.reservoirCoreCandidates i ↔ v.val ∈ profile.heavy i (4 * reservoirBlockSize - 1) := by
  classical
  simp [reservoirCoreCandidates]

noncomputable def reservoirCoreLeaves (_profile : HubProfile n G) (i : ℕ) (v : skeletonVertices (G i)) : Finset (Fin (n i)) := by
  classical
  exact Finset.univ.filter (fun w => IsLeafAt (G i) w v.val)

theorem reservoirCoreLeaves_card (i : ℕ) (v : skeletonVertices (G i)) :
    (profile.reservoirCoreLeaves i v).card = leafNeighbourCount (G i) v.val := by
  have hSet : (profile.reservoirCoreLeaves i v : Set (Fin (n i))) = leafNeighbours (G i) v.val := by
    ext w
    simp [reservoirCoreLeaves, leafNeighbours]
  rw [← Set.ncard_coe_finset, hSet]

theorem reservoirCoreCandidates_card (i : ℕ) :
    (profile.reservoirCoreCandidates i).card = (profile.heavy i (4 * reservoirBlockSize - 1)).card := by
  classical
  let candidates := profile.heavy i (4 * reservoirBlockSize - 1)
  have hCore (v : candidates) : v.val ∈ skeletonVertices (G i) := by
    have h := (Finset.mem_sdiff.mp (Finset.mem_filter.mp v.property).1).1
    exact (Finset.mem_filter.mp h).2
  let e : (profile.reservoirCoreCandidates i) ≃ candidates :=
    { toFun := fun v => ⟨v.val.val, (profile.mem_reservoirCoreCandidates i v.val).mp v.property⟩
      invFun := fun v => ⟨⟨v.val, hCore v⟩, (profile.mem_reservoirCoreCandidates i _).mpr v.property⟩
      left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ => Subtype.ext rfl }
  exact Finset.card_eq_of_equiv e

theorem frequently_reservoir_core_candidates (h : ¬profile.SmallHeavy) :
    100 ≤ reservoirBlockSize ∧ ∃ᶠ i in atTop,
      100 * ((profile.nonhubParents i).card / reservoirBlockSize) ≤ (profile.reservoirCoreCandidates i).card ∧
        ∀ v ∈ profile.reservoirCoreCandidates i, 4 * reservoirBlockSize ≤ (profile.reservoirCoreLeaves i v).card := by
  have hFreq := profile.frequently_reservoir_candidates h
  refine ⟨hFreq.1, hFreq.2.mono fun i hi => ⟨by rw [profile.reservoirCoreCandidates_card]; exact hi.1, ?_⟩⟩
  intro v hv
  have hMany := hi.2 v.val ((profile.mem_reservoirCoreCandidates i v).mp hv)
  rwa [profile.reservoirCoreLeaves_card]

end HarmoniousTrees.Compact.HubProfile
