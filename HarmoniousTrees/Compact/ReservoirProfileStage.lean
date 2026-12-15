module

public import HarmoniousTrees.Compact.ReservoirProfileModel
public import HarmoniousTrees.Compact.ReservoirQuotaBridge
public import HarmoniousTrees.Compact.ReservoirWidth

@[expose] public section

/-! Complete all nonhub work and expose the exact remaining positive
hub quota to the normalized profile argument. -/

namespace HarmoniousTrees.Compact.HubProfile

open ReservoirCoreSetup.RequestSeed PreparedReservoirModel
open scoped BigOperators

variable {n : ℕ → ℕ} {G : ∀ i, SimpleGraph (Fin (n i))} (profile : HubProfile n G)

noncomputable def afterReservoir (labels : MultiHubLabels profile.limit) (i used : ℕ) (j : Fin profile.count) : ℕ :=
  leafNeighbourCount (G i) (profile.hubs i j) - if j = labels.positive then used else 0

structure ReservoirStage (labels : MultiHubLabels profile.limit) (C i : ℕ) where
  used : ℕ
  used_small : used ≤ 2 * (profile.offHubVertices i).card
  used_available : used ≤ leafNeighbourCount (G i) (profile.hubs i labels.positive)
  close :
    let q := profile.afterReservoir labels i used
    let balance := ∑ j, labels.label j * (q j : ℤ)
    0 < balance →
    (labels.B : ℤ) * ((C * (profile.offHubVertices i).card + 1 : ℕ) : ℤ) +
      ((labels.B : ℤ) - 1) * (balance + (labels.B : ℤ)^3) ≤ (labels.B : ℤ) * (q labels.root : ℤ) →
    ∃ label : Fin (n i) → ZMod (n i), IsRainbowBijection (G i) label

theorem exists_profile_reservoir_stage (labels : MultiHubLabels profile.limit) (i : ℕ) (hTree : (G i).IsTree)
    (hCore : ∀ j, profile.hubs i j ∈ skeletonVertices (G i))
    {B K : ℕ} (hB : 100 ≤ B) (hK : 0 < K) (hKSize : 2 * (16 * B + 24) * 27 ≤ K)
    (hCandidates : 100 * ((profile.nonhubParents i).card / B) ≤ (profile.reservoirCoreCandidates i).card)
    (hLeaves : ∀ v ∈ profile.reservoirCoreCandidates i, 4 * B ≤ (profile.reservoirCoreLeaves i v).card)
    (hGuards : 2 * (profile.offHubVertices i).card ≤ leafNeighbourCount (G i) (profile.hubs i labels.positive))
    (hScales : let I := (profile.nonhubParents i).card
      4 + 2 * profile.count ≤ I / B ∧ profile.count ≤ I ∧ 3 * B + 70 ≤ I ∧
      10 * labels.B ≤ K * I ∧ 10 * (ordinaryMagnitudeBound profile.count 0 * I) ≤ K * I ∧
      0 < ceilSquareRoot I ∧ ceilSquareRoot I ≤ K * I ∧
      12 + 12 * profile.count + 2 * (2 * (K * I) / ceilSquareRoot I + 1 + ceilSquareRoot I) +
        4 * batchCapacity B ≤ I / B) :
    Nonempty (profile.ReservoirStage labels (reservoirSpanCoefficient B K profile.count labels.B labels.B) i) := by
  classical
  let S := skeletonVertices (G i)
  letI : Fintype S := Fintype.ofFinite _
  letI : DecidableRel ((G i).induce S).Adj := Classical.decRel _
  letI : NeZero (n i) := ⟨Nat.ne_of_gt ((Nat.zero_le _).trans_lt (profile.hubs i labels.root).isLt)⟩
  let H := profile.reservoirCoreHubs i hCore
  let e := profile.reservoirHubEmbedding i hCore
  let root := e labels.root
  let positive := e labels.positive
  let hT := skeleton_isTree hTree (hCore labels.root)
  let iso := SimpleGraph.Iso.refl (G := (G i).induce S)
  let I := (profile.nonhubParents i).card
  let Q := K * I
  let M := ceilSquareRoot I
  let shift := embeddedHubLabel e labels.label
  let available := profile.reservoirCoreLeaves i
  change 4 + 2 * profile.count ≤ I / B ∧ profile.count ≤ I ∧ 3 * B + 70 ≤ I ∧
    10 * labels.B ≤ Q ∧ 10 * (ordinaryMagnitudeBound profile.count 0 * I) ≤ Q ∧
    0 < M ∧ M ≤ Q ∧ 12 + 12 * profile.count + 2 * (2 * Q / M + 1 + M) + 4 * batchCapacity B ≤ I / B at hScales
  obtain ⟨hMass, h₁, h₂, hHubBound, hLabelBound, hM, hMQ, hMargin⟩ := hScales
  have hCaps (j : Fin profile.count) : |labels.label j| ≤ (labels.B : ℤ) := by
    by_cases hr : j = labels.root
    · rw [hr, labels.zero, abs_zero]
      positivity
    by_cases hu : j = labels.positive
    · rw [hu, labels.positiveShift, abs_of_nonneg (by positivity)]
    exact abs_le.mpr ⟨(labels.negativeRange j hr hu).1.le, (labels.negativeRange j hr hu).2.le.trans (by positivity)⟩
  have hGuard (j : Fin profile.count) (hj : j ≠ labels.root) : -(labels.B : ℤ) < labels.label j := by
    by_cases he : j = labels.positive
    · rw [he, labels.positiveShift]
      have h := Int.natCast_pos.mpr labels.stepB_pos
      omega
    exact (labels.negativeRange j hj he).1
  obtain ⟨model⟩ := profile.exists_profile_reservoir_model i hTree hCore labels.root labels.label labels.zero
    labels.injective labels.sumAvoids labels.sumDistinct hB labels.stepB_pos hCaps hGuard hCandidates hLeaves
    hMass hHubBound hLabelBound hK hM hMQ hMargin
  have hH : H.card = profile.count := profile.reservoirCoreHubs_card i hCore
  have hRoot : root ∈ H := Finset.mem_map.mpr ⟨labels.root, Finset.mem_univ _, rfl⟩
  have hPos : positive ∈ H := Finset.mem_map.mpr ⟨labels.positive, Finset.mem_univ _, rfl⟩
  have hAway : positive ≠ root := e.injective.ne labels.different
  have hPosVal : shift positive = (labels.B : ℤ) := (embeddedHubLabel_apply e labels.label _).trans labels.positiveShift
  have hZero : shift root = 0 := (embeddedHubLabel_apply e labels.label _).trans labels.zero
  have hI : 0 < I := by have h := Nat.div_le_self I B; omega
  have hQ : 0 < Q := Nat.mul_pos hK hI
  have hUse : 0 < I / B := by omega
  obtain ⟨owner, hOwner⟩ := profile.exists_reservoir_leaf_owner i root
  have hAv (v : S) (w : Fin (n i)) : w ∈ available v ↔ IsLeafAt (G i) w (iso v).val := by
    unfold available
    rw [profile.reservoirCoreLeaves_eq, mem_directLeavesFinset] <;> rfl
  have hOut (v : S) (w : Fin (n i)) (hw : w ∈ available v) : w ∉ S := leaf_outside_skeleton ((hAv _ _).mp hw)
  have hOff : Nat.card ((allHubLeaves available H)ᶜ : Set (Fin (n i))) = (profile.offHubVertices i).card := by
    change ((allHubLeaves available H)ᶜ : Set (Fin (n i))).ncard = _
    exact (congrArg Set.ncard (profile.reservoir_offHub_set i hCore).symm).trans (Set.ncard_coe_finset _)
  have hCoreOff := core_card_le_offHub (hubs := H) iso available hOut
  rw [hOff] at hCoreOff
  have hUseSmall := (reservoir_guard_count_le model hRoot).trans (Nat.mul_le_mul_left 2 hCoreOff)
  have hAvailPos : (available positive).card = leafNeighbourCount (G i) (profile.hubs i labels.positive) :=
    profile.reservoirCoreLeaves_card i positive
  have hUseAvail : guardDemands model ≤ (available positive).card := by rw [hAvailPos]; exact hUseSmall.trans hGuards
  have hHi (v : S) (hv : v ∈ H) : shift v ≤ (labels.B : ℤ) := by
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hv
    change embeddedHubLabel e labels.label (e j) ≤ _
    rw [embeddedHubLabel_apply]
    exact (le_abs_self _).trans (hCaps j)
  obtain ⟨selected, hGuardUsed, hSelectedHub, least, hLeast, old, hInj, hOldSums, hKeep, hBounds, hBalance⟩ :=
    exists_reservoir_integer_labelling model iso hTree.connected hRoot hQ hB hM hMQ (by exact_mod_cast labels.stepB_pos)
      (hH.symm ▸ h₁) h₂ hUse (Nat.mul_le_mul_right I hKSize) rfl (directLeavesFinset (G i))
      (fun v => (profile.reservoirCoreLeaves_eq i v).symm) (fun _ _ hw => mem_directLeavesFinset.mp hw) hAv hOut
      owner hOwner positive hPos (fun _ => hPosVal) labels.B hHi hLeaves hUseAvail
  have hWidth := (reservoir_width_linear model iso hRoot owner hOwner hOut rfl labels.B labels.B le_rfl selected hSelectedHub hLeast).2
  rw [hOff, hH] at hWidth
  let pick : Fin (guardDemands model) ↪ Fin (n i) :=
    ⟨fun j => selected (.inl (.inr (.inr j))),
      fun _ _ hj => Sum.inr.inj (Sum.inr.inj (Sum.inl.inj (selected.injective hj)))⟩
  have hGuardRange (w : Fin (n i)) : (w ∈ Set.range selected ∧ owner w ∈ H) ↔ w ∈ Set.range pick :=
    hSelectedHub w
  have hUnused (j : Fin profile.count) :
      (unusedAt available selected (e j)).card = profile.afterReservoir labels i (guardDemands model) j := by
    have hTest : (e j = positive) ↔ j = labels.positive := e.injective.eq_iff
    rw [unused_hub_count available selected positive owner hOwner pick hGuardUsed hGuardRange (e j)
      (Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩)]
    simp only [hTest]
    change (profile.reservoirCoreLeaves i (e j)).card - _ = _
    rw [profile.reservoirCoreLeaves_card] <;> rfl
  have hZeroFresh (w : Fin (n i)) (hw : w ∈ available root) : w ∉ Set.range selected := by
    intro h
    obtain ⟨j, hEq⟩ := (hSelectedHub w).mp ⟨h, (hOwner _ _ hw).symm ▸ hRoot⟩
    have ht := hOwner positive _ (hGuardUsed j)
    rw [hEq] at ht
    exact hAway (ht.symm.trans (hOwner root w hw))
  refine ⟨⟨guardDemands model, hUseSmall, by rwa [hAvailPos] at hUseAvail, ?_⟩⟩
  intro q balance hPositive hMargin
  let quotas := remainingHubQuotas available shift selected H positive root
  let actual := fun j => (unusedAt available selected (e j)).card
  have hActual : actual = q := funext hUnused
  have hPerm : quotas.Perm (labels.negativeQuotas q) := by
    rw [← hActual]
    exact labels.embedded_negative_quota_perm e available selected
  have hQSum : (quotaShifts labels.B (actual labels.positive) quotas).sum = balance := by
    have h := labels.embedded_quota_displacement e available selected
    change (quotaShifts labels.B (actual labels.positive) quotas).sum = ∑ j, labels.label j * (actual j : ℤ) at h
    rw [h, hActual]
  have hStrict : 0 < (quotaShifts labels.B (actual labels.positive) quotas).sum := by
    rw [hQSum]
    exact hPositive
  obtain ⟨hQuotas, hCap, hLen⟩ := labels.quotas_bounds q
  have hHoles := reservoir_quota_holes_of_margin labels.stepB_pos quotas
    (fun p hp => hQuotas p (hPerm.mem_iff.mp hp)) (fun p hp => hCap p (hPerm.mem_iff.mp hp))
    (hPerm.length_eq.le.trans hLen) (width := ((reservoirSpanCoefficient B K profile.count labels.B labels.B *
      (profile.offHubVertices i).card + 1 : ℕ) : ℤ)) (zeroQuota := (q labels.root : ℤ))
    hStrict (by rw [hQSum]; exact hMargin)
  have hNeg (v : S) (hv : v ∈ negativeReservoirHubs H positive root) : shift v < 0 := by
    obtain ⟨j, hj, rfl⟩ := (labels.negativeReservoirHubs_mem e v).mp hv
    rw [show shift (e j) = labels.label j from embeddedHubLabel_apply e _ _]
    exact (labels.negativeRange j ((labels.mem_negativeIndices j).mp hj).1 ((labels.mem_negativeIndices j).mp hj).2).2
  apply rainbow_of_remaining_hub_quotas available shift selected iso hTree (Nat.card_fin _) hRoot positive hPos hAway
    labels.stepB_pos hZero hPosVal hNeg owner hOwner hAv hOut hZeroFresh old hInj hOldSums hKeep hBounds hBalance hStrict
  rw [show (leafNeighbours (G i) (iso root).val).ncard = q labels.root from by
    change leafNeighbourCount (G i) (profile.hubs i labels.root) = q labels.root
    simp [q, afterReservoir, labels.different.symm]]
  have hEq : ((unusedAt available selected positive).card) = actual labels.positive := rfl
  rw [hEq]
  rw [Nat.cast_add,Nat.cast_one] at hHoles
  unfold quotas at hHoles
  linarith only [hWidth,hHoles,Int.natCast_nonneg ((Set.range old).ncard)]

end HarmoniousTrees.Compact.HubProfile
