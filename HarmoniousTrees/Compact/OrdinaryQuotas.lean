module

public import HarmoniousTrees.Compact.OrdinaryProfile

@[expose] public section

/-! Using only a linear number of hub leaves below the ordinary layer
construction preserves the positive quota and rotation margins. -/

namespace HarmoniousTrees.Compact.HubProfile

open Filter Finset
open scoped BigOperators Topology

variable {n : ℕ → ℕ} {G : ∀ i, SimpleGraph (Fin (n i))} (p : HubProfile n G)

theorem offHub_normalized_zero (hn : Tendsto n atTop atTop) :
    Tendsto (fun i => ((p.offHubVertices i).card:ℝ)/(n i:ℝ)) atTop (𝓝 0) := by
  let j : Fin p.count := ⟨0,p.count_pos⟩
  have hOff := p.off_hub_little_o j
  have hProduct := hOff.mul (p.quota_limit j)
  rw [zero_mul] at hProduct
  refine hProduct.congr' ?_
  filter_upwards [p.eventually_quota_ge_const hn 1] with i h
  have hq : (leafNeighbourCount (G i) (p.hubs i j) : ℝ) ≠ 0 := by
    exact_mod_cast (show leafNeighbourCount (G i) (p.hubs i j) ≠ 0 by have := h j; omega)
  simp only [← p.offHubVertices_card i]
  rw [div_mul_div_cancel₀ hq]

theorem used_quota_normalized_zero (hn : Tendsto n atTop atTop) (used : ℕ → ℕ) {K : ℕ}
    (hUsed : ∀ᶠ i in atTop, used i ≤ K*(p.offHubVertices i).card) :
    Tendsto (fun i => (used i:ℝ)/(n i:ℝ)) atTop (𝓝 0) := by
  have hUpper := (p.offHub_normalized_zero hn).const_mul (K:ℝ)
  rw [mul_zero] at hUpper
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
    (Eventually.of_forall (fun _ => by positivity)) ?_
  filter_upwards [hUsed] with i hi
  have h : (used i:ℝ) ≤ (K:ℝ)*((p.offHubVertices i).card:ℝ) := by exact_mod_cast hi
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right h (by positivity)

theorem remaining_quota_limits (hn : Tendsto n atTop atTop) (used : ℕ → Fin p.count → ℕ)
    {K : ℕ} (hUsed : ∀ᶠ i in atTop, ∀ j, used i j ≤ K*(p.offHubVertices i).card)
    (hAvailable : ∀ᶠ i in atTop, ∀ j, used i j ≤ leafNeighbourCount (G i) (p.hubs i j)) :
    ∀ j, Tendsto (fun i => ((leafNeighbourCount (G i) (p.hubs i j)-used i j : ℕ):ℝ)/(n i:ℝ))
      atTop (𝓝 (p.limit j)) := by
  intro j
  have hSmall := p.used_quota_normalized_zero hn (fun i => used i j) (hUsed.mono (fun i hi => hi j))
  have hDiff := (p.quota_limit j).sub hSmall
  rw [sub_zero] at hDiff
  refine hDiff.congr' ?_
  filter_upwards [hAvailable] with i hi
  rw [Nat.cast_sub (hi j),sub_div]

theorem remaining_displacement_limit (hn : Tendsto n atTop atTop)
    (used : ℕ → Fin p.count → ℕ) (shift : Fin p.count → ℤ)
    {K : ℕ}
    (hUsed : ∀ᶠ i in atTop, ∀ j, used i j ≤ K*(p.offHubVertices i).card)
    (hAvailable : ∀ᶠ i in atTop, ∀ j, used i j ≤ leafNeighbourCount (G i) (p.hubs i j)) :
    let balance (i : ℕ) := ∑ j, shift j * ((leafNeighbourCount (G i) (p.hubs i j)-used i j : ℕ):ℤ)
    Tendsto (fun i => (balance i:ℝ)/(n i:ℝ)) atTop
      (𝓝 (∑ j, (shift j:ℝ)*p.limit j)) := by
  intro balance
  refine (tendsto_finsetSum (Finset.univ : Finset (Fin p.count)) (fun j _ =>
    (p.remaining_quota_limits hn used hUsed hAvailable j).const_mul (shift j:ℝ))).congr ?_
  intro i
  unfold balance
  push_cast
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl (fun _ _ => (mul_div_assoc _ _ _).symm)

theorem eventual_remaining_rotation_budget (hn : Tendsto n atTop atTop)
    (used : ℕ → Fin p.count → ℕ) (shift : Fin p.count → ℤ)
    (rootIndex : Fin p.count) (B : ℕ) (hB : 0 < B) {K C : ℕ}
    (hUsed : ∀ᶠ i in atTop, ∀ j, used i j ≤ K*(p.offHubVertices i).card)
    (hAvailable : ∀ᶠ i in atTop, ∀ j, used i j ≤ leafNeighbourCount (G i) (p.hubs i j))
    (hPos : 0 < ∑ j, (shift j:ℝ)*p.limit j)
    (hLimitMargin : 0 < (B:ℝ)*p.limit rootIndex -
      ((B:ℝ)-1)*(∑ j, (shift j:ℝ)*p.limit j)) :
    let balance (i : ℕ) := ∑ j, shift j * ((leafNeighbourCount (G i) (p.hubs i j)-used i j : ℕ):ℤ)
    let q (i : ℕ) := leafNeighbourCount (G i) (p.hubs i rootIndex)-used i rootIndex
    ∀ᶠ i in atTop,
      0 < balance i ∧
      (B:ℤ)*((C*(p.offHubVertices i).card+1 : ℕ):ℤ) +
        ((B:ℤ)-1)*(balance i+(B:ℤ)^3) ≤ (B:ℤ)*(q i:ℤ) := by
  intro balance q
  let W := ∑ j, (shift j:ℝ)*p.limit j
  let U := (B:ℝ)*p.limit rootIndex-((B:ℝ)-1)*W
  let margin (i : ℕ) : ℝ := (B:ℝ)*(q i:ℝ)-((B:ℝ)-1)*(balance i:ℝ)
  have hU : 0 < U := hLimitMargin
  have hB0 : 0 < (B:ℝ) := by exact_mod_cast hB
  have hB1 : (1:ℝ) ≤ B := by exact_mod_cast hB
  have hnR : Tendsto (fun i => (n i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have hBlim : Tendsto (fun i => (balance i:ℝ)/(n i:ℝ)) atTop (𝓝 W) :=
    p.remaining_displacement_limit hn used shift hUsed hAvailable
  have hMargin : Tendsto (fun i => margin i/(n i:ℝ)) atTop (𝓝 U) := by
    apply (((p.remaining_quota_limits hn used hUsed hAvailable rootIndex).const_mul (B:ℝ)).sub
      (hBlim.const_mul ((B:ℝ)-1))).congr
    intro i
    simp only [margin,sub_div,mul_div_assoc,q]
  have hCut := (p.offHub_normalized_zero hn).const_mul ((B:ℝ)*C)
  rw [mul_zero] at hCut
  let constant := (B:ℝ)+((B:ℝ)-1)*(B:ℝ)^3
  have hConstant : 0 ≤ constant := by dsimp [constant]; positivity
  filter_upwards [hBlim.eventually (Ioi_mem_nhds hPos),
    hMargin.eventually (Ioi_mem_nhds (show U/2 < U by linarith)),
    hCut.eventually (Iio_mem_nhds (show 0 < U/4 by positivity)),
    hnR.eventually_ge_atTop (1+4*constant/U)] with i hP hM hE hN
  have hnPos : 0 < (n i:ℝ) := by
    have hFrac : 0 ≤ 4*constant/U := by positivity
    linarith
  have hBal : (0:ℝ) < (balance i:ℝ) := by
    have h : 0 < (balance i:ℝ)/(n i:ℝ) := hP
    exact (div_pos_iff_of_pos_right hnPos).mp h
  have hM' : (U/2)*(n i:ℝ) < margin i := (lt_div_iff₀ hnPos).mp hM
  have hE' : (B:ℝ)*C*((p.offHubVertices i).card:ℝ) < (U/4)*(n i:ℝ) := by
    change (B:ℝ)*C*(((p.offHubVertices i).card:ℝ)/(n i:ℝ)) < U/4 at hE
    rw [← mul_div_assoc] at hE
    exact (div_lt_iff₀ hnPos).mp hE
  have hN' : constant ≤ (U/4)*(n i:ℝ) := by
    have h := (div_le_iff₀ hU).mp (show 4*constant/U ≤ (n i:ℝ) by linarith)
    nlinarith
  refine ⟨by exact_mod_cast hBal,?_⟩
  have hMain : (B:ℝ)*((C:ℝ)*(p.offHubVertices i).card+1)+
      ((B:ℝ)-1)*((balance i:ℝ)+(B:ℝ)^3) ≤ (B:ℝ)*(q i:ℝ) := by
    dsimp [margin] at hM'
    dsimp [constant] at hN'
    nlinarith
  exact_mod_cast hMain

end HarmoniousTrees.Compact.HubProfile
