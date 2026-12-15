module

public import HarmoniousTrees.Compact.ReservoirGeometry
public import HarmoniousTrees.Compact.ReservoirModel
public import HarmoniousTrees.Compact.ProfileRankSeed

@[expose] public section

/-! Prepare the reservoir on the actual induced skeleton at every index
with sufficiently many heavy parents. -/

namespace HarmoniousTrees.Compact.HubProfile

open Filter RankedAffine BoundedSkeletonResidues

variable {n : ℕ → ℕ} {G : ∀ i, SimpleGraph (Fin (n i))} (profile : HubProfile n G)

theorem exists_profile_reservoir_model (i : ℕ) (hTree : (G i).IsTree)
    (hCore : ∀ j, profile.hubs i j ∈ skeletonVertices (G i))
    (root : Fin profile.count) (shift : Fin profile.count → ℤ) (hZero : shift root = 0)
    (hInj : Function.Injective shift)
    (hAvoid : ∀ {a b}, a ≠ root → b ≠ root → a ≠ b → ∀ c, shift a + shift b ≠ shift c)
    (hPair : ∀ {a b c d}, a ≠ root → b ≠ root → c ≠ root → d ≠ root → a ≠ b → c ≠ d →
      shift a + shift b = shift c + shift d → SameEndpoints (a, b) (c, d))
    {B K cap guardCap : ℕ} (hB : 100 ≤ B) (hGuard : 0 < guardCap)
    (hHubBound : ∀ j, |shift j| ≤ (cap : ℤ))
    (hHubGuard : ∀ j, j ≠ root → -(guardCap : ℤ) < shift j)
    (hCandidates : 100 * ((profile.nonhubParents i).card / B) ≤ (profile.reservoirCoreCandidates i).card)
    (hLeaves : ∀ v ∈ profile.reservoirCoreCandidates i, 4 * B ≤ (profile.reservoirCoreLeaves i v).card)
    (hMass : 4 + 2 * profile.count ≤ (profile.nonhubParents i).card / B)
    (hBound : 10 * cap ≤ K * (profile.nonhubParents i).card)
    (hScale : 10 * (ordinaryMagnitudeBound profile.count 0 * (profile.nonhubParents i).card) ≤
      K * (profile.nonhubParents i).card)
    (hK : 0 < K)
    (hM : 0 < ceilSquareRoot (profile.nonhubParents i).card)
    (hMQ : ceilSquareRoot (profile.nonhubParents i).card ≤ K * (profile.nonhubParents i).card)
    (hMargin : let I := (profile.nonhubParents i).card
      let M := ceilSquareRoot I
      12 + 12 * profile.count + 2 * (2 * (K * I) / M + 1 + M) + 4 * batchCapacity B ≤ I / B) :
    letI : Fintype (skeletonVertices (G i)) := Fintype.ofFinite _
    letI : DecidableRel ((G i).induce (skeletonVertices (G i))).Adj := Classical.decRel _
    let e := profile.reservoirHubEmbedding i hCore
    let hT := skeleton_isTree hTree (hCore root)
    let O := RootedOrientation.ofTree hT (e root)
    let I := (profile.nonhubParents i).card
    Nonempty (PreparedReservoirModel O hT (profile.reservoirCoreHubs i hCore) (profile.reservoirCoreCandidates i)
      (embeddedHubLabel e shift) (profile.reservoirCoreLeaves i) I B (K * I) (ceilSquareRoot I) guardCap) := by
  classical
  letI : Fintype (skeletonVertices (G i)) := Fintype.ofFinite _
  letI : DecidableRel ((G i).induce (skeletonVertices (G i))).Adj := Classical.decRel _
  intro e hT O I
  let H := profile.reservoirCoreHubs i hCore
  have hH : H.card = profile.count := profile.reservoirCoreHubs_card i hCore
  have hRoot : e root ∈ H := Finset.mem_map.mpr ⟨root, Finset.mem_univ _, rfl⟩
  have hI : Fintype.card {v : skeletonVertices (G i) // v ∉ H} = I := by
    rw [← Nat.card_eq_fintype_card]
    exact profile.reservoir_nonhub_core_card i hCore
  have hCoreSize : Fintype.card (skeletonVertices (G i)) ≤ I + H.card := by
    rw [← Nat.card_eq_fintype_card, hH]
    exact le_of_eq (profile.nonhubParents_card_eq i hCore).symm
  have hQ : 0 < K * I := Nat.mul_pos hK (by
    have hDiv := Nat.div_le_self I B
    change 4 + 2 * profile.count ≤ I / B at hMass
    omega)
  have hSmall (v : skeletonVertices (G i)) (hv : v ∈ H) : |10 * embeddedHubLabel e shift v| ≤ (K * I : ℕ) := by
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hv
    rw [embeddedHubLabel_apply, abs_mul, abs_of_nonneg (by decide : 0 ≤ (10 : ℤ))]
    exact (mul_le_mul_of_nonneg_left (hHubBound j) (by decide)).trans (by exact_mod_cast hBound)
  have hGuard' (v : skeletonVertices (G i)) (hv : v ∈ H) (hNe : v ≠ e root) :
      -(guardCap : ℤ) < embeddedHubLabel e shift v := by
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hv
    rw [embeddedHubLabel_apply]
    exact hHubGuard j (fun h => hNe (congrArg e h))
  exact exists_prepared_reservoir_model O hT H _ _ _ hRoot ((embeddedHubLabel_apply e shift root).trans hZero)
    (embeddedHubKeyValues_injective e shift root hInj hAvoid hPair) hI hCoreSize hB (by simpa only [hH] using hMass)
    hCandidates (profile.reservoirCoreCandidates_disjoint i hCore) hLeaves hQ hSmall
    (by simpa only [hH] using hScale) hM hMQ (by simpa only [hH] using hMargin) (by exact_mod_cast hGuard) hGuard'

end HarmoniousTrees.Compact.HubProfile
