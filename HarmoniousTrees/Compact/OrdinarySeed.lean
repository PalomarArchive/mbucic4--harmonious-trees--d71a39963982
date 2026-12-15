module

public import HarmoniousTrees.Compact.OrdinaryBudget
public import HarmoniousTrees.Compact.LayerCounts

@[expose] public section

/-! Turn the failure of the reservoir's heavy-parent condition into
the seed size for the dominant ordinary layer. -/

namespace HarmoniousTrees.Compact

private theorem ordinaryDepth_ge_one : 1 ≤ ordinaryDepth := by decide

attribute [local irreducible] ordinaryDepth

def ordinaryDenominator : ℕ := (ordinaryDepth+1)^(ordinaryDepth+3)

theorem ordinaryDenominator_pos : 0 < ordinaryDenominator := by
  unfold ordinaryDenominator
  positivity

private theorem denominator_growth {D : ℕ} (hD : 1 ≤ D) :
    2*(D+1)^(D+1) ≤ (D+1)^(D+3) := by
  have h : 2 ≤ (D+1)^2 := by nlinarith
  calc
    _ = (D+1)^(D+1)*2 := Nat.mul_comm _ _
    _ ≤ (D+1)^(D+1)*(D+1)^2 := Nat.mul_le_mul_left _ h
    _ = (D+1)^((D+1)+2) := (pow_add _ _ _).symm
    _ = _ := by congr 2 <;> omega

theorem ordinaryDenominator_growth :
    2*(ordinaryDepth+1)^(ordinaryDepth+1) ≤ ordinaryDenominator :=
  denominator_growth (D := ordinaryDepth) ordinaryDepth_ge_one

theorem ordinary_seed_bounds {core heavy hubs distinguished : ℕ}
    (hCore : 2*ordinaryDenominator ≤ core)
    (hHeavy : 2*ordinaryDenominator*heavy < core)
    (hHubs : 2*ordinaryDenominator*hubs ≤ core)
    (hD : distinguished ≤ heavy+hubs) :
    let seed := core/ordinaryDenominator
    distinguished ≤ seed ∧
      (ordinaryDepth+1)^(ordinaryDepth+1)*seed < seed+core ∧
      core ≤ 2*ordinaryDenominator*seed := by
  intro seed
  let D := ordinaryDenominator
  have hPos : 0 < D := ordinaryDenominator_pos
  have hSeed : D*seed ≤ core := Nat.mul_div_le core D
  have hRem := Nat.mod_add_div core D
  have hMod := Nat.mod_lt core hPos
  have hCore' : 2*D ≤ core := hCore
  have hOrd : 2*(ordinaryDepth+1)^(ordinaryDepth+1) ≤ D := ordinaryDenominator_growth
  have hHeavy' : 2*D*heavy < core := hHeavy
  have hHubs' : 2*D*hubs ≤ core := hHubs
  have hD' : D*distinguished ≤ core := by
    have hM := Nat.mul_le_mul_left D hD
    rw [Nat.mul_add] at hM
    have hY : 2*D*heavy = 2*(D*heavy) := by ring
    have hZ : 2*D*hubs = 2*(D*hubs) := by ring
    rw [hY] at hHeavy'
    rw [hZ] at hHubs'
    omega
  refine ⟨?_,?_,?_⟩
  · change distinguished ≤ core/D
    apply (Nat.le_div_iff_mul_le hPos).mpr
    simpa [Nat.mul_comm] using hD'
  · have hP := (Nat.mul_le_mul_right seed hOrd).trans hSeed
    rw [Nat.mul_assoc] at hP
    have hCorePos : 0 < core := by omega
    have hLt : (ordinaryDepth+1)^(ordinaryDepth+1)*seed < core := by omega
    exact hLt.trans_le (Nat.le_add_left _ _)
  · change core ≤ 2*D*seed
    have hSeedPos : 1 ≤ seed := by
      change 1 ≤ core/D
      apply (Nat.le_div_iff_mul_le hPos).mpr
      omega
    have hLe := Nat.mul_le_mul_left D hSeedPos
    change D*1 ≤ D*seed at hLe
    rw [Nat.mul_one] at hLe
    change core % D + D*seed = core at hRem
    rw [Nat.mul_assoc]
    omega

theorem large_dominant_trunk_layer {V : Type*} [Fintype V] [DecidableEq V]
    (P : ParentDepth V) (H : Finset V) (hg : P.root ∈ H) {heavy hubs : ℕ}
    (hCore : 2*ordinaryDenominator ≤ Fintype.card V)
    (hHeavy : 2*ordinaryDenominator*heavy < Fintype.card V)
    (hHubs : 2*ordinaryDenominator*hubs ≤ Fintype.card V)
    (hD : H.card ≤ heavy+hubs) :
    ∃ (ends : Finset V) (i : ℕ), i ≤ ordinaryDepth ∧
      (P.trunkLeaves H ends).card ≤ H.card+ends.card ∧
      (ordinaryDepth+1)*ends.card ≤ (P.trunk H ends).card ∧
      let D := P.trunk H ends
      let hD : P.root ∈ D := P.terminals_in_trunk (Finset.mem_union_left _ hg)
      let t := (Finset.univ.filter (fun v => P.layer hD v = i)).card
      (∀ v, P.layer hD v ≤ ordinaryDepth) ∧
      ordinaryDepth*(H.card+(Finset.univ.filter (fun v => P.layer hD v < i)).card) ≤ t ∧
      Fintype.card V ≤ 2*ordinaryDenominator*t := by
  let seed := Fintype.card V/ordinaryDenominator
  obtain ⟨hSeed,hSize,hLarge⟩ := ordinary_seed_bounds hCore hHeavy hHubs hD
  obtain ⟨ends,i,hi,hLeaves,hTrunk,hRadius,hDom⟩ :=
    exists_dominant_trunk_layer P ordinaryDepth seed H hg hSize
  refine ⟨ends,i,hi,hLeaves,hTrunk,hRadius,?_,?_⟩
  · exact (Nat.mul_le_mul_left _ (Nat.add_le_add_right hSeed _)).trans hDom
  · have hSeed' := (Nat.mul_le_mul_right seed ordinaryDepth_ge_one).trans
      (le_trans (Nat.mul_le_mul_left ordinaryDepth (Nat.le_add_right _ _)) hDom)
    rw [Nat.one_mul] at hSeed'
    exact hLarge.trans (Nat.mul_le_mul_left _ hSeed')

end HarmoniousTrees.Compact
