module

public import HarmoniousTrees.Compact.PaletteRepeatSurvival

@[expose] public section

/-! Deficits supported on the live sites have total mass at most the number of deletions. -/

namespace HarmoniousTrees.Compact

open Finset

variable {n : ℕ} [NeZero n] {I U : Type*} [Fintype I] [Fintype U]

theorem palette_deficit_nonneg (shift : I → ZMod n) (μ : I → ℝ)
    (hμ : ∀ i, 0 ≤ μ i) (target : Finset (ZMod n)) (x : ZMod n) :
    0 ≤ shiftAverage shift μ (deletedSiteIndicator target) x := by
  classical
  unfold shiftAverage deletedSiteIndicator
  exact sum_nonneg (fun i _ => mul_nonneg (hμ i) (by split_ifs <;> norm_num))

theorem sum_palette_deficit (shift : I → ZMod n) (μ : I → ℝ)
    (hμ : ∑ i, μ i = 1) (target : Finset (ZMod n)) :
    (∑ x, shiftAverage shift μ (deletedSiteIndicator target) x) =
      ((univ \ target).card : ℝ) := by
  classical
  have hSum (i : I) : (∑ x, deletedSiteIndicator target (x + shift i)) =
      ((univ \ target).card : ℝ) := by
    refine (Fintype.sum_equiv (Equiv.addRight (shift i))
      (fun x => deletedSiteIndicator target (x + shift i)) (deletedSiteIndicator target)
      (fun _ => rfl)).trans ?_
    have h (x : ZMod n) : deletedSiteIndicator target x = if x ∈ univ \ target then 1 else 0 := by
      by_cases hx : x ∈ target <;> simp [deletedSiteIndicator, hx]
    simp_rw [h, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, mul_one]
  unfold shiftAverage
  rw [sum_comm]
  simp_rw [← mul_sum, hSum]
  rw [← sum_mul, hμ, one_mul]

theorem supported_palette_deficit_mass_le (shift : I → ZMod n) (μ : I → ℝ)
    (hμ₀ : ∀ i, 0 ≤ μ i) (hμ : ∑ i, μ i = 1)
    (site : U → ZMod n) (hSite : Function.Injective site) (target : Finset (ZMod n)) :
    (∑ r, shiftAverage shift μ (deletedSiteIndicator target) (site r)) ≤
      ((univ \ target).card : ℝ) := by
  rw [← sum_palette_deficit shift μ hμ target]
  calc
    _ = ∑ x ∈ (univ : Finset U).image site, shiftAverage shift μ (deletedSiteIndicator target) x := by
      rw [sum_image hSite.injOn]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun x _ _ => palette_deficit_nonneg shift μ hμ₀ target x)

theorem sum_live_source_weights (site : U → ZMod n) (hSite : Function.Injective site)
    (mass cost : ZMod n → ℝ) :
    (∑ x, (if x ∈ (univ : Finset U).image site then mass x else 0) * cost x) =
      ∑ r, mass (site r) * cost (site r) := by
  classical
  have h (x : ZMod n) : (if x ∈ (univ : Finset U).image site then mass x else 0) * cost x =
      if x ∈ (univ : Finset U).image site then mass x * cost x else 0 := by
    split_ifs <;> simp
  simp_rw [h, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_image hSite.injOn]

end HarmoniousTrees.Compact
