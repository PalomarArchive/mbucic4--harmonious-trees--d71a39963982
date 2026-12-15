module

public import HarmoniousTrees.BoundedSkeletonResidues
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

/-!
A bounded skeleton and a sublinear deficit give the finite width and
leaf-supply hypotheses of the routing construction eventually.
-/

open Filter Set
open scoped Topology

namespace HarmoniousTrees.BoundedRoutingLimits

open BoundedSkeletonResidues

def routingCap (ordinary : ℕ) : ℤ :=
  8 * modA ordinary + modA ordinary * modB ordinary

def leafBudget (ordinary : ℕ) : ℕ :=
  (routingCap ordinary + 1).toNat

def routingWidth (ordinary deficit : ℕ) : ℤ :=
  routingCap ordinary + 1 + (3 * modB ordinary + 1) * deficit + modA ordinary

theorem modA_mono : Monotone modA := by
  intro i j hij
  exact pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) (Nat.add_le_add_right hij 4)

theorem modB_mono : Monotone modB := by
  intro i j hij
  have h := modA_mono hij
  unfold modB
  omega

theorem routingCap_mono : Monotone routingCap := by
  intro i j hij
  have hA := modA_mono hij
  have hB := modB_mono hij
  have hAi : 0 ≤ modA i := le_trans (by decide) (modA_gt_one i).le
  have hAj : 0 ≤ modA j := hAi.trans hA
  have hBi : 0 ≤ modB i := (modB_pos i).le
  have hProduct : modA i * modB i ≤ modA j * modB j :=
    (mul_le_mul_of_nonneg_right hA hBi).trans (mul_le_mul_of_nonneg_left hB hAj)
  unfold routingCap
  omega

theorem routingCap_nonneg (ordinary : ℕ) : 0 ≤ routingCap ordinary := by
  have hA : 0 ≤ modA ordinary := le_trans (by decide) (modA_gt_one ordinary).le
  have hB : 0 ≤ modB ordinary := (modB_pos ordinary).le
  unfold routingCap
  positivity

theorem leafBudget_mono : Monotone leafBudget := by
  intro i j hij
  unfold leafBudget
  exact Int.toNat_le_toNat (add_le_add (routingCap_mono hij) le_rfl)

theorem routingWidth_mono {i j deficit : ℕ} (hij : i ≤ j) :
    routingWidth i deficit ≤ routingWidth j deficit := by
  have hA := modA_mono hij
  have hB := modB_mono hij
  have hScale : 3 * modB i + 1 ≤ 3 * modB j + 1 := by omega
  have hTerm := mul_le_mul_of_nonneg_right hScale (Int.natCast_nonneg deficit)
  have hCap := routingCap_mono hij
  unfold routingWidth
  omega

/-- A uniform bound on the ordinary vertices makes the routing constants
uniform. The width leaves one vertex of slack for deleting a direct hub leaf. -/
theorem eventually_routing_cutoffs {ι : Type*} {f : Filter ι}
    {ordinary size deficit minQuota : ι → ℕ} {ordinaryMax : ℕ}
    (hBound : ∀ᶠ i in f, ordinary i ≤ ordinaryMax)
    (hSize : Tendsto size f atTop)
    (hDeficit : Tendsto (fun i => (deficit i : ℝ) / (size i : ℝ)) f (𝓝 0))
    (hQuota : Tendsto minQuota f atTop) :
    ∀ᶠ i in f, routingWidth (ordinary i) (deficit i) ≤ (size i : ℤ) - 1 ∧
      2 * leafBudget (ordinary i) + 1 ≤ minQuota i := by
  let overhead : ℝ := (routingCap ordinaryMax + 1 + modA ordinaryMax : ℤ)
  let slope : ℝ := (3 * modB ordinaryMax + 1 : ℤ)
  have hOverhead : 0 ≤ overhead := by
    have hCap := routingCap_nonneg ordinaryMax
    have hA := modA_gt_one ordinaryMax
    change (0 : ℝ) ≤ ((routingCap ordinaryMax + 1 + modA ordinaryMax : ℤ) : ℝ)
    exact_mod_cast (show (0 : ℤ) ≤ routingCap ordinaryMax + 1 + modA ordinaryMax by omega)
  have hSlope : 0 < slope := by
    have hB := modB_pos ordinaryMax
    change (0 : ℝ) < ((3 * modB ordinaryMax + 1 : ℤ) : ℝ)
    exact_mod_cast (show (0 : ℤ) < 3 * modB ordinaryMax + 1 by omega)
  have hSizeReal : Tendsto (fun i => (size i : ℝ)) f atTop :=
    tendsto_natCast_atTop_atTop.comp hSize
  have hLarge : ∀ᶠ i in f, 2 * (overhead + 1) ≤ (size i : ℝ) :=
    hSizeReal.eventually_ge_atTop _
  have hSmall : ∀ᶠ i in f, (deficit i : ℝ) / (size i : ℝ) < 1 / (2 * slope) :=
    hDeficit.eventually (Iio_mem_nhds (by positivity))
  have hMany : ∀ᶠ i in f, 2 * leafBudget ordinaryMax + 1 ≤ minQuota i :=
    hQuota.eventually_ge_atTop _
  filter_upwards [hBound, hLarge, hSmall, hMany] with i hiBound hiLarge hiSmall hiMany
  have hiSize : 0 < (size i : ℝ) := by linarith
  have hDeficitPart : slope * (deficit i : ℝ) ≤ (size i : ℝ) / 2 := by
    have hSmall' := (div_lt_iff₀ hiSize).mp hiSmall
    calc
      slope * (deficit i : ℝ) ≤ slope * (1 / (2 * slope) * (size i : ℝ)) :=
        mul_le_mul_of_nonneg_left hSmall'.le hSlope.le
      _ = (size i : ℝ) / 2 := by field_simp
  have hWidthCast : (routingWidth ordinaryMax (deficit i) : ℝ) =
      overhead + slope * (deficit i : ℝ) := by
    dsimp only [routingWidth, overhead, slope]
    push_cast
    ring
  have hWidthReal : (routingWidth ordinaryMax (deficit i) : ℝ) ≤ (size i : ℝ) - 1 := by
    rw [hWidthCast]
    linarith
  have hWidthInt : routingWidth ordinaryMax (deficit i) ≤ (size i : ℤ) - 1 := by
    exact_mod_cast hWidthReal
  exact ⟨(routingWidth_mono hiBound).trans hWidthInt, by
    have hBudget := leafBudget_mono hiBound
    omega⟩

end HarmoniousTrees.BoundedRoutingLimits
