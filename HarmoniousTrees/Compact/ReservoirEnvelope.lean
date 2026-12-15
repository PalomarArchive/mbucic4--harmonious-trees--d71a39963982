module

public import HarmoniousTrees.Compact.ReservoirProfileStage
public import HarmoniousTrees.Compact.ReservoirOneHub

@[expose] public section

/-! On a growing skeleton with frequently many heavy parents, the
reservoir construction completes the profile at arbitrarily large indices. -/

namespace HarmoniousTrees.Compact.HubProfile

open Filter PreparedReservoirModel ReservoirCoreSetup.RequestSeed
open scoped Topology

variable {n : ℕ → ℕ} {G : ∀ i, SimpleGraph (Fin (n i))} (profile : HubProfile n G)

theorem eventually_reservoir_span_small (hn : Tendsto n atTop atTop) (C : ℕ) :
    ∀ᶠ i in atTop, C * (profile.offHubVertices i).card < n i := by
  have h := (profile.offHub_normalized_zero hn).const_mul (C : ℝ)
  rw [mul_zero] at h
  filter_upwards [h.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)), hn.eventually_ge_atTop 1] with i hi hn'
  have hn0 : 0 < (n i : ℝ) := by exact_mod_cast (show 0 < n i by omega)
  change (C : ℝ) * ((profile.offHubVertices i).card / (n i : ℝ)) < 1 at hi
  rw [← mul_div_assoc] at hi
  have hCut := (div_lt_iff₀ hn0).mp hi
  rw [one_mul] at hCut
  exact_mod_cast hCut

theorem frequently_reservoir_stage (hn : Tendsto n atTop atTop) (hTree : ∀ i, (G i).IsTree)
    (hGrowing : Tendsto (fun i => Nat.card (skeletonVertices (G i))) atTop atTop)
    (hHeavy : ¬profile.SmallHeavy) (labels : MultiHubLabels profile.limit) :
    ∃ C, ∃ᶠ i in atTop, Nonempty (profile.ReservoirStage labels C i) := by
  classical
  let B := reservoirBlockSize
  obtain ⟨hB, hMany⟩ := profile.frequently_reservoir_core_candidates hHeavy
  obtain ⟨K, I₀, hK, hKSize, hScales⟩ := eventually_reservoir_scales B profile.count labels.B hB
  have hAvailable : ∀ᶠ i in atTop,
      2 * (profile.offHubVertices i).card ≤ leafNeighbourCount (G i) (profile.hubs i labels.positive) :=
    (profile.eventually_offHub_small hn (1 / 2) (by norm_num) labels.positive).mono fun i hi => by
      have he : (2 : ℝ) * (profile.offHubVertices i).card ≤ leafNeighbourCount (G i) (profile.hubs i labels.positive) := by
        linarith
      exact_mod_cast he
  refine ⟨reservoirSpanCoefficient B K profile.count labels.B labels.B,
    ((hMany.and_eventually (profile.eventually_reservoir_nonhub_size hn hGrowing I₀)).and_eventually hAvailable).mono ?_⟩
  rintro i ⟨⟨⟨hCandidates, hLeaves⟩, hCore, hI⟩, hGuards⟩
  exact profile.exists_profile_reservoir_stage labels i (hTree i) hCore hB hK hKSize hCandidates hLeaves hGuards
    (hScales _ hI)

theorem frequently_reservoir_rainbow_multihub (hn : Tendsto n atTop atTop) (hTree : ∀ i, (G i).IsTree)
    (hGrowing : Tendsto (fun i => Nat.card (skeletonVertices (G i))) atTop atTop)
    (hHeavy : ¬profile.SmallHeavy) (hk : 2 ≤ profile.count) :
    ∃ᶠ i in atTop, ∃ label : Fin (n i) → ZMod (n i), IsRainbowBijection (G i) label := by
  classical
  obtain ⟨labels⟩ := exists_multi_hub_labels profile.limit profile.positive_limit hk
  obtain ⟨C, hStage⟩ := profile.frequently_reservoir_stage hn hTree hGrowing hHeavy labels
  let count (i : ℕ) := if h : Nonempty (profile.ReservoirStage labels C i) then (Classical.choice h).used else 0
  let used (i : ℕ) (j : Fin profile.count) := if j = labels.positive then count i else 0
  have hCount (i : ℕ) : count i ≤ 2 * (profile.offHubVertices i).card ∧
      count i ≤ leafNeighbourCount (G i) (profile.hubs i labels.positive) := by
    unfold count
    split
    · rename_i h
      exact ⟨(Classical.choice h).used_small, (Classical.choice h).used_available⟩
    · exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  have hUsed : ∀ᶠ i in atTop, ∀ j, used i j ≤ 2 * (profile.offHubVertices i).card := .of_forall fun i j => by
    by_cases hj : j = labels.positive <;> simp [used, hj, (hCount i).1]
  have hAvailable : ∀ᶠ i in atTop, ∀ j, used i j ≤ leafNeighbourCount (G i) (profile.hubs i j) := .of_forall fun i j => by
    by_cases hj : j = labels.positive
    · subst j
      simpa only [used, if_pos rfl] using (hCount i).2
    · simp [used, hj]
  have hBudget := profile.eventual_remaining_rotation_budget hn used labels.label labels.root labels.B labels.stepB_pos
    (C := C) hUsed hAvailable labels.displacement labels.margin
  refine (hStage.and_eventually hBudget).mono fun i ⟨hi, hP, hM⟩ => ?_
  have hCountEq : count i = (Classical.choice hi).used := dif_pos hi
  exact (Classical.choice hi).close (by simpa [afterReservoir, used, hCountEq] using hP)
    (by simpa [afterReservoir, used, hCountEq] using hM)

theorem frequently_reservoir_rainbow_onehub (hn : Tendsto n atTop atTop) (hTree : ∀ i, (G i).IsTree)
    (hGrowing : Tendsto (fun i => Nat.card (skeletonVertices (G i))) atTop atTop)
    (hHeavy : ¬profile.SmallHeavy) (hk : profile.count = 1) :
    ∃ᶠ i in atTop, ∃ label : Fin (n i) → ZMod (n i), IsRainbowBijection (G i) label := by
  classical
  let root : Fin profile.count := ⟨0, profile.count_pos⟩
  have hOnly (j : Fin profile.count) : j = root := Fin.ext (by have h := j.isLt; change j.val = 0; omega)
  let shift : Fin profile.count → ℤ := fun _ => 0
  let B := reservoirBlockSize
  obtain ⟨hB, hMany⟩ := profile.frequently_reservoir_core_candidates hHeavy
  obtain ⟨K, I₀, hK, hKSize, hScales⟩ := eventually_reservoir_scales B profile.count 0 hB
  let C := reservoirSpanCoefficient B K profile.count 0 1
  refine ((hMany.and_eventually (profile.eventually_reservoir_nonhub_size hn hGrowing I₀)).and_eventually
    (profile.eventually_reservoir_span_small hn C)).mono ?_
  rintro i ⟨⟨⟨hCandidates, hLeaves⟩, hCore, hLarge⟩, hSpan⟩
  let S := skeletonVertices (G i)
  letI : Fintype S := Fintype.ofFinite _
  letI : DecidableRel ((G i).induce S).Adj := Classical.decRel _
  letI : NeZero (n i) := ⟨Nat.ne_of_gt ((Nat.zero_le _).trans_lt (profile.hubs i root).isLt)⟩
  let e := profile.reservoirHubEmbedding i hCore
  let g := e root
  let H := profile.reservoirCoreHubs i hCore
  let iso := SimpleGraph.Iso.refl (G := (G i).induce S)
  let I := (profile.nonhubParents i).card
  let Q := K * I
  let M := ceilSquareRoot I
  let available := profile.reservoirCoreLeaves i
  obtain ⟨hMass, h₁, h₂, hCap, hLabelBound, hM, hMQ, hMargin⟩ := hScales I hLarge
  obtain ⟨model⟩ := profile.exists_profile_reservoir_model i (hTree i) hCore root shift rfl
    (fun a b _ => (hOnly a).trans (hOnly b).symm)
    (fun {a b} ha _ _ _ => (ha (hOnly a)).elim) (fun {a b c d} ha _ _ _ _ _ _ => (ha (hOnly a)).elim)
    hB (by decide : 0 < (1 : ℕ)) (by intro j; simp [shift]) (by intro j hj; exact (hj (hOnly j)).elim)
    hCandidates hLeaves hMass hCap hLabelBound hK hM hMQ hMargin
  have hH : H.card = profile.count := profile.reservoirCoreHubs_card i hCore
  have hg : g ∈ H := Finset.mem_map.mpr ⟨root, Finset.mem_univ _, rfl⟩
  have hSingle (v : S) (hv : v ∈ H) : v = g := by
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hv
    exact congrArg e (hOnly j)
  have hQ : 0 < Q := Nat.mul_pos hK (by have hD := Nat.div_le_self I B; omega)
  have hUse : 0 < I / B := by omega
  have hAv (v : S) (w : Fin (n i)) : w ∈ available v ↔ IsLeafAt (G i) w (iso v).val := by
    unfold available
    rw [profile.reservoirCoreLeaves_eq, mem_directLeavesFinset] <;> rfl
  have hOut (v : S) (w : Fin (n i)) (hw : w ∈ available v) : w ∉ S := leaf_outside_skeleton ((hAv _ _).mp hw)
  have hOff : Nat.card ((allHubLeaves available H)ᶜ : Set (Fin (n i))) = (profile.offHubVertices i).card := by
    change ((allHubLeaves available H)ᶜ : Set (Fin (n i))).ncard = _
    exact (congrArg Set.ncard (profile.reservoir_offHub_set i hCore).symm).trans (Set.ncard_coe_finset _)
  obtain ⟨owner, hOwner⟩ := profile.exists_reservoir_leaf_owner i g
  exact reservoir_single_hub_rainbow model iso (hTree i).connected hg hSingle (embeddedHubLabel_apply e shift root)
    hQ hB hM hMQ (by decide) (hH.symm ▸ h₁) h₂ hUse (Nat.mul_le_mul_right I hKSize) rfl
    (directLeavesFinset (G i)) (fun v => (profile.reservoirCoreLeaves_eq i v).symm)
    (fun _ _ hw => mem_directLeavesFinset.mp hw) hAv hOut owner hOwner hLeaves (Nat.card_fin _) 1 le_rfl
    (by rw [hOff, hH]; exact hSpan)

theorem frequently_reservoir_rainbow (hn : Tendsto n atTop atTop) (hTree : ∀ i, (G i).IsTree)
    (hGrowing : Tendsto (fun i => Nat.card (skeletonVertices (G i))) atTop atTop)
    (hHeavy : ¬profile.SmallHeavy) :
    ∃ᶠ i in atTop, ∃ label : Fin (n i) → ZMod (n i), IsRainbowBijection (G i) label := by
  by_cases hk : profile.count = 1
  · exact profile.frequently_reservoir_rainbow_onehub hn hTree hGrowing hHeavy hk
  · exact profile.frequently_reservoir_rainbow_multihub hn hTree hGrowing hHeavy (by have := profile.count_pos; omega)

end HarmoniousTrees.Compact.HubProfile
