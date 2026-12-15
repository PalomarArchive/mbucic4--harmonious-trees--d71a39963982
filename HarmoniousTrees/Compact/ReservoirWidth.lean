module

public import HarmoniousTrees.Compact.ReservoirInteger
public import HarmoniousTrees.Compact.ReservoirWeightBudget

@[expose] public section

/-! Bound the reservoir interval and its hub consumption by a fixed
multiple of the number of vertices off the direct hub leaves. -/

namespace HarmoniousTrees.Compact.PreparedReservoirModel

open GroupedRankPairs ReservoirCoreSetup ReservoirCoreSetup.RequestSeed ProviderLayout
open scoped BigOperators

variable {V U : Type*} [Fintype V] [DecidableEq V] [DecidableEq U] {G : SimpleGraph V} {T : SimpleGraph U}
  [Finite U] [Fintype G.edgeSet] [DecidableRel G.Adj] {g : V}
variable {O : RootedOrientation G g} {hTree : G.IsTree}
variable {hubs candidates : Finset V} {hubLabel : V → ℤ} {Q I B M : ℕ} {guard : ℤ}
variable {available : V → Finset U}
variable (model : PreparedReservoirModel O hTree hubs candidates hubLabel available I B Q M guard)

def reservoirSpanCoefficient (B K k hubCap guardCap : ℕ) : ℕ :=
  (115 + 3 * B) * K + 7 + (3 * B + 4) * max (ordinaryMagnitudeBound k 0) (13 * K * B) + hubCap + 2 * guardCap

theorem reservoir_guard_count_le (hg : g ∈ hubs) : guardDemands model ≤ 2 * Fintype.card V := by
  exact Nat.mul_le_mul_left 2 (List.countP_le_length.trans (by
    simpa only [unmatchedShifts, List.length_map] using unmatched_length_le_core model.core model.seed hg))

theorem reservoir_width_linear (iso : G ≃g T.induce (skeletonVertices T)) (hg : g ∈ hubs)
    (owner : U → V) (hOwner : ∀ v w, w ∈ available v → owner w = v)
    (hOutside : ∀ v w, w ∈ available v → w ∉ skeletonVertices T)
    {K : ℕ} (hScale : Q = K * I) (hubCap guardCap : ℕ) (hGuardCap : guard ≤ guardCap)
    (chosen : Demand model ↪ U) (hUsedHub : ∀ w, (w ∈ Set.range chosen ∧ owner w ∈ hubs) ↔
      ∃ i : Fin (guardDemands model), chosen (.inl (.inr (.inr i))) = w)
    {least : ℤ} (hLeast : reservoirLowerBound model K hubCap ≤ (least : ℝ)) :
    let off := Nat.card ((allHubLeaves available hubs)ᶜ : Set U)
    let excluded := unusedHubLeaves (hubs := hubs) (available := available) chosen
    let hi := max (45 * (Q : ℤ)) (1 + 2 * Nat.card (excludedᶜ : Set U) + 13 * (Q : ℤ))
    guardDemands model ≤ 2 * off ∧
      hi - least ≤ (reservoirSpanCoefficient B K hubs.card hubCap guardCap * off : ℕ) := by
  classical
  intro off excluded hi
  let guardSelected : Fin (guardDemands model) ↪ U :=
    ⟨fun i => chosen (.inl (.inr (.inr i))), fun _ _ h => Sum.inr.inj (Sum.inr.inj (Sum.inl.inj (chosen.injective h)))⟩
  have hCore : Fintype.card V ≤ off := core_card_le_offHub (hubs := hubs) iso available hOutside
  have hGuard : guardDemands model ≤ 2 * off := (reservoir_guard_count_le model hg).trans (Nat.mul_le_mul_left 2 hCore)
  have hI : I ≤ Fintype.card V := by
    have h := Fintype.card_le_of_injective (Subtype.val : {v : V // v ∉ hubs} → V) Subtype.val_injective
    rw [Fintype.card_congr model.rank] at h
    simpa [Rank, Nat.card_Icc] using h
  have hOff : 1 ≤ off := ((Fintype.card_pos_iff.mpr ⟨g⟩).trans_le hCore)
  have hQ : Q ≤ K * off := by rw [hScale]; exact Nat.mul_le_mul_left K (hI.trans hCore)
  have hWeight : (∑ r ∈ Finset.Ico 1 (I + 1), rankedCoreWeights O available model.rank r) ≤ off :=
    ranked_weight_sum_le_offHub O iso available owner hOwner hOutside
  have hRetained : Nat.card (excludedᶜ : Set U) ≤ 3 * off :=
    (reservoir_retained_count_le available chosen owner hOwner guardSelected hUsedHub).trans (by omega)
  have hHi : hi ≤ ((45 * K + 7) * off : ℕ) := by
    have hQr : (Q : ℤ) ≤ (K : ℤ) * off := by exact_mod_cast hQ
    have hOffi : 1 ≤ (off : ℤ) := by exact_mod_cast hOff
    have hRi : (Nat.card (excludedᶜ : Set U) : ℤ) ≤ 3 * (off : ℤ) := by exact_mod_cast hRetained
    apply max_le
    · push_cast
      nlinarith
    · push_cast
      nlinarith
  let C := max (ordinaryMagnitudeBound hubs.card 0) (13 * K * B)
  have hWr : (∑ r ∈ Finset.Ico 1 (I + 1), (rankedCoreWeights O available model.rank r : ℝ)) ≤ off := by exact_mod_cast hWeight
  have hFr : (Fintype.card V : ℝ) ≤ off := by exact_mod_cast hCore
  have hQr : (Q : ℝ) ≤ (K : ℝ) * off := by exact_mod_cast hQ
  have hCr : ((3 + model.core.partition.exceptions.card : ℕ) : ℝ) ≤ 3 * (B : ℝ) + 4 := by
    exact_mod_cast (show 3 + model.core.partition.exceptions.card ≤ 3 * B + 4 by have := model.core.fewExceptions; omega)
  have hGr : (guard : ℝ) ≤ (guardCap : ℝ) := by exact_mod_cast hGuardCap
  have hWeighted : ((3 + model.core.partition.exceptions.card : ℕ) : ℝ) * (C : ℝ) *
      (∑ r ∈ Finset.Ico 1 (I + 1), (rankedCoreWeights O available model.rank r : ℝ)) ≤
      (3 * (B : ℝ) + 4) * (C : ℝ) * off :=
    mul_le_mul (mul_le_mul_of_nonneg_right hCr (by positivity)) hWr (by positivity) (by positivity)
  have hHub : (hubCap : ℝ) * Fintype.card V ≤ (hubCap : ℝ) * off := mul_le_mul_of_nonneg_left hFr (by positivity)
  have hGd : 2 * (guard : ℝ) * Fintype.card V ≤ (2 * (guardCap : ℝ)) * off :=
    mul_le_mul (mul_le_mul_of_nonneg_left hGr (by positivity)) hFr (by positivity) (by positivity)
  have hQParts : 70 * (Q : ℝ) + (Q : ℝ) * (3 * (B : ℝ)) ≤ (70 + 3 * (B : ℝ)) * (K : ℝ) * off := by
    have h := mul_le_mul_of_nonneg_left hQr (show 0 ≤ 70 + 3 * (B : ℝ) by positivity)
    nlinarith only [h]
  have hHi' : (hi : ℝ) ≤ (((45 * K + 7) * off : ℕ) : ℝ) := by exact_mod_cast hHi
  have hSpanR : (hi : ℝ) - least ≤ ((reservoirSpanCoefficient B K hubs.card hubCap guardCap * off : ℕ) : ℝ) := by
    change -((70 : ℝ) * Q + (((3 + model.core.partition.exceptions.card : ℕ) : ℝ) * (C : ℝ) *
      ∑ r ∈ Finset.Ico 1 (I + 1), (rankedCoreWeights O available model.rank r : ℝ)) +
      (hubCap : ℝ) * Fintype.card V + (Q : ℝ) * (3 * (B : ℝ)) + 2 * (guard : ℝ) * Fintype.card V) ≤ (least : ℝ) at hLeast
    simp only [reservoirSpanCoefficient]
    dsimp only [C] at hLeast hWeighted
    push_cast at hHi' hLeast hWeighted ⊢
    nlinarith only [hLeast, hQParts, hWeighted, hHub, hGd, hHi']
  exact ⟨hGuard, by exact_mod_cast hSpanR⟩

end HarmoniousTrees.Compact.PreparedReservoirModel
