module

public import HarmoniousTrees.ActiveMass
public import Mathlib.NumberTheory.Harmonic.Bounds

@[expose] public section

/-! The quantitative bounded-prefix reduction for the compact manuscript. -/

namespace HarmoniousTrees.Compact

open Filter Finset SortedQuotas ActiveMass
open scoped BigOperators Topology

noncomputable def denseExponent : ℝ := 1 / 10 ^ (9 : ℕ)

noncomputable def scale (n : ℕ) : ℝ := (n : ℝ) ^ (denseExponent / 100)

theorem scale_pos {n : ℕ} (hn : 0 < n) : 0 < scale n := by
  unfold scale
  positivity

theorem dense_cutoff {n : ℕ} (hn : 0 < n) :
    (n : ℝ) / scale n ^ (100 : ℕ) = (n : ℝ) ^ (1 - denseExponent) := by
  have hPos : 0 < (n : ℝ) := by exact_mod_cast hn
  have hExp : (denseExponent / 100) * ((100 : ℕ) : ℝ) = denseExponent := by ring
  rw [scale, ← Real.rpow_natCast, ← Real.rpow_mul hPos.le, hExp, Real.rpow_sub hPos, Real.rpow_one]

/-- A tree can use either dense completion or completion from a large suffix quota. -/
def DenseCompletion : Prop := ∃ N : ℕ, ∀ n ≥ N, ∀ G : SimpleGraph (Fin n), G.IsTree →
  (n : ℝ) ^ (1 - denseExponent) ≤ (nonleaves G).card →
  ∃ label : Fin n → ZMod n, IsRainbowBijection G label

def FlatQuotaCompletion : Prop := ∃ K N : ℕ, ∀ n ≥ N, ∀ G : SimpleGraph (Fin n), G.IsTree →
  (nonleaves G).card ≤ (n : ℝ) / scale n ^ (100 : ℕ) →
  (∃ j ≥ K, (n : ℝ) / scale n ≤ ((j + 1 : ℕ) : ℝ) * raw G j) →
  ∃ label : Fin n → ZMod n, IsRainbowBijection G label

theorem harmonic_tail_quota {n K : ℕ} (G : SimpleGraph (Fin n)) {w : ℝ} (hw : 0 < w)
    (hTail : ∀ j ≥ K, ((j + 1 : ℕ) : ℝ) * raw G j ≤ (n : ℝ) / w) :
    (∑ j ∈ (range n).filter (K ≤ ·), (raw G j : ℝ)) ≤ ((n : ℝ) / w) * (1 + Real.log n) := by
  calc
    _ ≤ ∑ j ∈ (range n).filter (K ≤ ·), ((n : ℝ) / w) * ((j + 1 : ℕ) : ℝ)⁻¹ := by
      apply sum_le_sum
      intro j hj
      have hPos : 0 < ((j + 1 : ℕ) : ℝ) := by positivity
      rw [← div_eq_mul_inv, le_div_iff₀ hPos, mul_comm]
      exact hTail j (mem_filter.mp hj).2
    _ ≤ ∑ j ∈ range n, ((n : ℝ) / w) * ((j + 1 : ℕ) : ℝ)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)
    _ = ((n : ℝ) / w) * (harmonic n : ℝ) := by
      simp only [mul_sum, harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    _ ≤ _ := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log n) (by positivity)

/-- For counterexamples to both sufficient patterns the exceptional vertices
are bounded by the harmonic sum term plus the number of nonleaves. -/
theorem normalized_prefix_deficiency {n K : ℕ} (hn : 0 < n) (hK : K ≤ n)
    (G : SimpleGraph (Fin n))
    (hSparse : (nonleaves G).card ≤ (n : ℝ) / scale n ^ (100 : ℕ))
    (hTail : ∀ j ≥ K, ((j + 1 : ℕ) : ℝ) * raw G j ≤ (n : ℝ) / scale n) :
    1 - ∑ j ∈ range K, normalized G j ≤
      1 / scale n ^ (100 : ℕ) + (1 + Real.log n) / scale n := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let tail := (range n).filter (K ≤ ·)
  have hHead : (range n).filter (· < K) = range K := by
    ext j
    simp only [mem_filter, mem_range]
    omega
  have hSplit := sum_filter_add_sum_filter_not (range n) (· < K) (fun j => (raw G j : ℝ))
  rw [hHead] at hSplit
  simp only [not_lt] at hSplit
  change (∑ j ∈ range K, (raw G j : ℝ)) + (∑ j ∈ tail, (raw G j : ℝ)) = _ at hSplit
  have hTot : (∑ j ∈ range n, (raw G j : ℝ)) + (nonleaves G).card = (n : ℝ) := by
    exact_mod_cast raw_sum_add_nonleaves G
  have hBound := harmonic_tail_quota G (scale_pos hn) hTail
  change (∑ j ∈ tail, (raw G j : ℝ)) ≤ _ at hBound
  have hTailTotal : (n : ℝ) - (∑ j ∈ range K, (raw G j : ℝ)) ≤
      (n : ℝ) / scale n ^ (100 : ℕ) + ((n : ℝ) / scale n) * (1 + Real.log n) := by
    linarith [hSplit, hTot, hBound, hSparse]
  simp only [normalized, ← sum_div]
  calc
    _ = ((n : ℝ) - ∑ j ∈ range K, (raw G j : ℝ)) / (n : ℝ) := by
      rw [sub_div, div_self hn'.ne']
    _ ≤ ((n : ℝ) / scale n ^ (100 : ℕ) + ((n : ℝ) / scale n) * (1 + Real.log n)) / (n : ℝ) :=
      div_le_div_of_nonneg_right hTailTotal hn'.le
    _ = _ := by field_simp [hn'.ne', (scale_pos hn).ne']

theorem prefix_mass_converges (hDense : DenseCompletion) (hFlat : FlatQuotaCompletion) :
    ∃ K : ℕ, ∀ T : ℕ → RainbowCounterexample, StrictMono (fun i => (T i).order) →
      Tendsto (fun i => ∑ j ∈ range K, normalized (T i).graph j) atTop (𝓝 1) := by
  obtain ⟨N₁, hd⟩ := hDense
  obtain ⟨K, N₂, hf⟩ := hFlat
  refine ⟨K, ?_⟩
  intro T hStrict
  have hSize := hStrict.tendsto_atTop
  have hCast : Tendsto (fun i => ((T i).order : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hSize
  have hExponent : 0 < denseExponent / 100 := by unfold denseExponent; positivity
  have hScale : Tendsto (fun i => scale (T i).order) atTop atTop :=
    (tendsto_rpow_atTop hExponent).comp hCast
  have hLog : Tendsto (fun i => Real.log (T i).order / scale (T i).order) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop hExponent).tendsto_div_nhds_zero.comp hCast
  have hInv : Tendsto (fun i => 1 / scale (T i).order) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hScale
  have hSmall₁ : Tendsto (fun i => 1 / scale (T i).order ^ (100 : ℕ)) atTop (𝓝 0) := by
    convert hInv.pow 100 using 1
    · funext i
      rw [one_div, one_div, inv_pow]
    · rw [zero_pow (by norm_num : (100 : ℕ) ≠ 0)]
  have hSmall₂ : Tendsto (fun i => (1 + Real.log (T i).order) / scale (T i).order) atTop (𝓝 0) := by
    simpa only [add_div, add_zero] using hInv.add hLog
  have hBounds : ∀ᶠ i in atTop,
      1 - ∑ j ∈ range K, normalized (T i).graph j ≤
        1 / scale (T i).order ^ (100 : ℕ) + (1 + Real.log (T i).order) / scale (T i).order := by
    filter_upwards [hSize.eventually_ge_atTop N₁, hSize.eventually_ge_atTop N₂,
      hSize.eventually_ge_atTop K] with i hi₁ hi₂ hiK
    have hi : 0 < (T i).order := by have := (T i).atLeastTwo; omega
    have hSparse : (nonleaves (T i).graph).card ≤ (T i).order / scale (T i).order ^ (100 : ℕ) := by
      rw [dense_cutoff hi]
      exact le_of_not_ge (fun h => (T i).noRainbow (hd _ hi₁ _ (T i).tree h))
    apply normalized_prefix_deficiency hi hiK _ hSparse
    intro j hj
    exact le_of_not_ge (fun h => (T i).noRainbow (hf _ hi₂ _ (T i).tree hSparse ⟨j, hj, h⟩))
  have hDiff : Tendsto (fun i => 1 - ∑ j ∈ range K, normalized (T i).graph j) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa using hSmall₁.add hSmall₂) _ hBounds
    exact Eventually.of_forall (fun i => sub_nonneg.mpr (normalized_mass_le_one _ _))
  have := (tendsto_const_nhds (x := (1 : ℝ))).sub hDiff
  simpa only [sub_zero, sub_sub_cancel] using this

end HarmoniousTrees.Compact
