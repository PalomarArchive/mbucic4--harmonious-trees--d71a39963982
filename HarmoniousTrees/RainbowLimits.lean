module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Sequences
public import Mathlib.Tactic

@[expose] public section

/-!
The numerical subsequence argument in the concluding rainbow proof,
`Harmonious-trees-revised.tex`, lines 5837–5844.
-/

open Filter Set
open scoped Topology

namespace HarmoniousTrees.RainbowLimits

/-- If the first two leaf quotas account for all but `o(n)` vertices,
there is a subsequence meeting one of the two hub hypotheses. The first
branch also needs the assumed divergence of the deficit from a star. -/
theorem rainbow_subsequence_split (n q₁ q₂ : ℕ → ℝ)
    (hn : Tendsto n atTop atTop)
    (hq₂ : ∀ i, 0 ≤ q₂ i)
    (hq_order : ∀ i, q₂ i ≤ q₁ i)
    (hq_sum : ∀ i, q₁ i + q₂ i ≤ n i)
    (hrest : Tendsto (fun i => (n i - q₁ i - q₂ i) / n i) atTop (𝓝 0))
    (hstar : Tendsto (fun i => n i - 1 - q₁ i) atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (n ∘ φ) atTop atTop ∧
      ((Tendsto (fun i => (n (φ i) - 1 - q₁ (φ i)) / n (φ i)) atTop (𝓝 0) ∧
          Tendsto (fun i => n (φ i) - 1 - q₁ (φ i)) atTop atTop) ∨
        (Tendsto
            (fun i => (n (φ i) - q₁ (φ i) - q₂ (φ i)) / min (q₁ (φ i)) (q₂ (φ i)))
            atTop (𝓝 0) ∧
          Tendsto (fun i => min (q₁ (φ i)) (q₂ (φ i))) atTop atTop)) := by
  have hbounded (i : ℕ) : q₂ i / n i ∈ Icc (0 : ℝ) 1 := by
    have hn₀ : 0 ≤ n i := by linarith [hq₂ i, hq_order i, hq_sum i]
    refine ⟨div_nonneg (hq₂ i) hn₀, ?_⟩
    by_cases hpos : 0 < n i
    · exact (div_le_one hpos).2 (by linarith [hq₂ i, hq_order i, hq_sum i])
    · have hz : n i = 0 := le_antisymm (le_of_not_gt hpos) hn₀
      simp [hz]
  obtain ⟨l, hl, φ, hφ, hlimit⟩ := isCompact_Icc.isSeqCompact hbounded
  have hφtop := hφ.tendsto_atTop
  have hnφ := hn.comp hφtop
  have hrestφ := hrest.comp hφtop
  change Tendsto (fun i => q₂ (φ i) / n (φ i)) atTop (𝓝 l) at hlimit
  change Tendsto (fun i => (n (φ i) - q₁ (φ i) - q₂ (φ i)) / n (φ i)) atTop (𝓝 0) at hrestφ
  refine ⟨φ, hφ, hnφ, ?_⟩
  by_cases hzero : l = 0
  · left
    refine ⟨?_, hstar.comp hφtop⟩
    have hinv : Tendsto (fun i => 1 / n (φ i)) atTop (𝓝 0) := by
      simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hnφ
    rw [hzero] at hlimit
    have htotal := (hrestφ.add hlimit).sub hinv
    simp only [add_zero, sub_zero] at htotal
    refine htotal.congr ?_
    intro i
    rw [← add_div, ← sub_div]
    congr 1
    ring
  · right
    have hlpos : 0 < l := lt_of_le_of_ne hl.1 (Ne.symm hzero)
    have hn_positive : ∀ᶠ i in atTop, 0 < n (φ i) := hnφ.eventually_gt_atTop 0
    have hratio_lower : ∀ᶠ i in atTop, l / 2 < q₂ (φ i) / n (φ i) :=
      hlimit.eventually (Ioi_mem_nhds (by linarith))
    have hquota_lower : ∀ᶠ i in atTop, (l / 2) * n (φ i) ≤ q₂ (φ i) := by
      filter_upwards [hn_positive, hratio_lower] with i hn_i hr_i
      exact le_of_lt ((lt_div_iff₀ hn_i).1 hr_i)
    have hquota_diverges : Tendsto (fun i => q₂ (φ i)) atTop atTop :=
      tendsto_atTop_mono' atTop hquota_lower (hnφ.const_mul_atTop (by linarith))
    have hmin (i : ℕ) : min (q₁ (φ i)) (q₂ (φ i)) = q₂ (φ i) := min_eq_right (hq_order (φ i))
    refine ⟨?_, hquota_diverges.congr (fun i => (hmin i).symm)⟩
    have hquot := hrestφ.div hlimit hzero
    simp only [zero_div] at hquot
    refine hquot.congr' ?_
    filter_upwards [hn_positive] with i hn_i
    dsimp
    rw [hmin i, div_div_div_cancel_right₀ (ne_of_gt hn_i)]

end HarmoniousTrees.RainbowLimits
