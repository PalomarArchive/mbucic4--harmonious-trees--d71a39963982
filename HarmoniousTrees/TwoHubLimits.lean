module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Order.Filter.AtTopBot.Archimedean

@[expose] public section

/-! Uniformly bounded skeletons and a sublinear retained core give the
explicit two-hub leaf-quota cutoff. -/

open Filter Set
open scoped Topology

namespace HarmoniousTrees.TwoShift

def twoHubSkeletonRadius (K : ℕ) : ℤ := 4 ^ (K + 1) * 4 ^ K

def twoHubRadiusBound (K h : ℕ) : ℤ :=
  twoHubSkeletonRadius K + (twoHubSkeletonRadius K + 2) * h

theorem twoHubSkeletonRadius_pos (K : ℕ) : 0 < twoHubSkeletonRadius K := by
  unfold twoHubSkeletonRadius
  positivity

theorem twoHubSkeletonRadius_mono : Monotone twoHubSkeletonRadius := by
  intro K L hKL
  have h₁ : (4 : ℤ) ^ (K + 1) ≤ 4 ^ (L + 1) := pow_le_pow_right₀ (by decide) (by omega)
  have h₂ : (4 : ℤ) ^ K ≤ 4 ^ L := pow_le_pow_right₀ (by decide) hKL
  exact mul_le_mul h₁ h₂ (by positivity) (by positivity)

theorem twoHubRadiusBound_mono {K L h : ℕ} (hKL : K ≤ L) :
    twoHubRadiusBound K h ≤ twoHubRadiusBound L h := by
  have hRadius := twoHubSkeletonRadius_mono hKL
  have hPlus : twoHubSkeletonRadius K + 2 ≤ twoHubSkeletonRadius L + 2 := by omega
  have hTerm := mul_le_mul_of_nonneg_right hPlus (Int.natCast_nonneg h)
  unfold twoHubRadiusBound
  omega

/-- The minimum leaf quota eventually exceeds the required radius even
after reserving one additional hub leaf for harmonious restoration. -/
theorem eventually_two_hub_quota {ι : Type*} {f : Filter ι}
    {skeletonSize deficit minQuota : ι → ℕ} {K : ℕ}
    (hBound : ∀ᶠ i in f, skeletonSize i ≤ K)
    (hSmall : Tendsto (fun i => (deficit i : ℝ) / (minQuota i : ℝ)) f (𝓝 0))
    (hQuota : Tendsto minQuota f atTop) :
    ∀ᶠ i in f, 3 * twoHubRadiusBound (skeletonSize i) (deficit i) + 4 ≤ (minQuota i : ℤ) := by
  let D := twoHubSkeletonRadius K
  let constant : ℝ := ((3 * D + 4 : ℤ) : ℝ)
  let slope : ℝ := ((3 * (D + 2) : ℤ) : ℝ)
  have hQuotaReal : Tendsto (fun i => (minQuota i : ℝ)) f atTop :=
    tendsto_natCast_atTop_atTop.comp hQuota
  have hInv : Tendsto (fun i => (minQuota i : ℝ)⁻¹) f (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hQuotaReal
  have hSum : Tendsto (fun i => constant * (minQuota i : ℝ)⁻¹ +
      slope * ((deficit i : ℝ) / (minQuota i : ℝ))) f (𝓝 0) := by
    simpa only [mul_zero, zero_add] using (hInv.const_mul constant).add (hSmall.const_mul slope)
  have hNear : ∀ᶠ i in f, constant * (minQuota i : ℝ)⁻¹ +
      slope * ((deficit i : ℝ) / (minQuota i : ℝ)) < 1 :=
    hSum.eventually (Iio_mem_nhds (by norm_num))
  have hPos : ∀ᶠ i in f, (1 : ℝ) ≤ (minQuota i : ℝ) := hQuotaReal.eventually_ge_atTop 1
  filter_upwards [hBound, hNear, hPos] with i hiBound hiNear hiPos
  have hNumerator :
      (((3 * twoHubRadiusBound K (deficit i) + 4 : ℤ) : ℝ) / (minQuota i : ℝ)) =
        constant * (minQuota i : ℝ)⁻¹ + slope * ((deficit i : ℝ) / (minQuota i : ℝ)) := by
    dsimp [constant, slope, D, twoHubRadiusBound]
    push_cast
    rw [div_eq_mul_inv, div_eq_mul_inv]
    ring
  have hStrict := (div_lt_iff₀ (by linarith : 0 < (minQuota i : ℝ))).mp
    (hNumerator.symm ▸ hiNear)
  rw [one_mul] at hStrict
  have hInt : 3 * twoHubRadiusBound K (deficit i) + 4 ≤ (minQuota i : ℤ) := by
    exact_mod_cast hStrict.le
  have hMono := twoHubRadiusBound_mono (h := deficit i) hiBound
  omega

end HarmoniousTrees.TwoShift
