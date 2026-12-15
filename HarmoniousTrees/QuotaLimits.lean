module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Sequences
public import Mathlib.Tactic

@[expose] public section

/-!
Quota limits in `Harmonious-trees-revised.tex`, Corollaries `cor:finite`
and `cor:top-two`. The normalized quotas are indexed starting from zero.
The geometric results are represented by the exclusion of their sufficient
patterns on a sequence of failures.
-/

open Filter Set
open scoped Topology BigOperators

namespace HarmoniousTrees.QuotaLimits

/-- The total normalized quota of the first `k` parents. -/
def prefixMass (quota : ℕ → ℕ → ℝ) (k i : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, quota i j

theorem prefixMass_two (quota : ℕ → ℕ → ℝ) (i : ℕ) :
    prefixMass quota 2 i = quota i 0 + quota i 1 := by
  simp [prefixMass, Finset.sum_range_succ]

/-- Any fixed positive quota is eventually above a threshold tending to zero. -/
theorem eventually_heavy_active (quota : ℕ → ℕ → ℝ) (active : ℕ → Finset ℕ)
    (threshold : ℕ → ℝ) (hthreshold : Tendsto threshold atTop (𝓝 0))
    (hactive : ∀ i j, threshold i ≤ quota i j → j ∈ active i) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ j, ε ≤ quota i j → j ∈ active i := by
  intro ε hε
  filter_upwards [hthreshold.eventually (Iio_mem_nhds hε)] with i hi j hj
  exact hactive i j ((mem_Iio.1 hi).le.trans hj)

/-- The second sufficient regime of `thm:many`. -/
def FixedHeavyPattern (quota : ℕ → ℕ → ℝ) (active : ℕ → Finset ℕ) (count : ℕ) : Prop :=
  ∃ (ε : ℝ) (φ : ℕ → ℕ), 0 < ε ∧ StrictMono φ ∧
    ∀ i j, j < count → j ∈ active (φ i) ∧ ε ≤ quota (φ i) j

/-- The first sufficient regime of `thm:many`. The selected active quotas
have mass bounded below, while their largest entry tends to zero. -/
def DiffusePattern (quota : ℕ → ℕ → ℝ) (active : ℕ → Finset ℕ) : Prop :=
  ∃ (ε : ℝ) (φ : ℕ → ℕ) (selected : ℕ → Finset ℕ) (bound : ℕ → ℝ),
    0 < ε ∧ StrictMono φ ∧ Tendsto bound atTop (𝓝 0) ∧ ∀ i,
      selected i ⊆ active (φ i) ∧ ε ≤ ∑ j ∈ selected i, quota (φ i) j ∧
        ∀ j ∈ selected i, quota (φ i) j ≤ bound i

private theorem frequently_large_of_not_tendsto (f : ℕ → ℝ)
    (hnonnegative : ∀ i, 0 ≤ f i) (hnot : ¬ Tendsto f atTop (𝓝 0)) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ i in atTop, ε ≤ f i := by
  by_contra hex
  apply hnot
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hfreq : ¬ ∃ᶠ i in atTop, ε ≤ f i := fun h => hex ⟨ε, hε, h⟩
  have hsmall : ∀ᶠ i in atTop, f i < ε := by
    simpa only [Filter.Frequently, not_not, not_le] using hfreq
  filter_upwards [hsmall] with i hi
  simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (hnonnegative i)] using hi

/-- The bounded-prefix conclusion of `cor:finite`. The assumption
`hactiveHeavy` is an abstract consequence of a normalized activity
threshold tending to zero. -/
theorem bounded_prefix_captures_mass (quota : ℕ → ℕ → ℝ) (active : ℕ → Finset ℕ) (k : ℕ)
    (hnonnegative : ∀ i j, 0 ≤ quota i j)
    (hsorted : ∀ i, Antitone (quota i))
    (hmass : ∀ i s, (∑ j ∈ s, quota i j) ≤ 1)
    (hactiveMass : Tendsto (fun i => ∑ j ∈ active i, quota i j) atTop (𝓝 1))
    (hactiveHeavy : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ j, ε ≤ quota i j → j ∈ active i)
    (hnoHeavy : ¬ FixedHeavyPattern quota active (k + 1))
    (hnoDiffuse : ¬ DiffusePattern quota active) :
    Tendsto (prefixMass quota k) atTop (𝓝 1) := by
  have homitted : Tendsto (fun i => quota i k) atTop (𝓝 0) := by
    by_contra hnot
    obtain ⟨ε, hε, hfreq⟩ := frequently_large_of_not_tendsto _ (fun i => hnonnegative i k) hnot
    obtain ⟨φ, hφ, hsub⟩ := extraction_of_frequently_atTop (hfreq.and_eventually (hactiveHeavy ε hε))
    apply hnoHeavy
    refine ⟨ε, φ, hε, hφ, ?_⟩
    intro i j hj
    have hjε := (hsub i).1.trans (hsorted (φ i) (show j ≤ k by omega))
    exact ⟨(hsub i).2 j hjε, hjε⟩
  let outside (i : ℕ) := (active i).filter (k ≤ ·)
  have houtside : Tendsto (fun i => ∑ j ∈ outside i, quota i j) atTop (𝓝 0) := by
    by_contra hnot
    obtain ⟨ε, hε, hfreq⟩ := frequently_large_of_not_tendsto _
      (fun i => Finset.sum_nonneg fun j _ => hnonnegative i j) hnot
    obtain ⟨φ, hφ, hsub⟩ := extraction_of_frequently_atTop hfreq
    apply hnoDiffuse
    refine ⟨ε, φ, (outside ∘ φ), (fun i => quota (φ i) k), hε, hφ,
      homitted.comp hφ.tendsto_atTop, ?_⟩
    intro i
    refine ⟨Finset.filter_subset _ _, hsub i, ?_⟩
    intro j hj
    exact hsorted (φ i) (Finset.mem_filter.1 hj).2
  have hlower : Tendsto (fun i => (∑ j ∈ active i, quota i j) -
      ∑ j ∈ outside i, quota i j) atTop (𝓝 1) := by
    simpa only [sub_zero] using hactiveMass.sub houtside
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlower tendsto_const_nhds ?_ ?_
  · intro i
    have hpart := Finset.sum_filter_add_sum_filter_not (active i) (· < k) (quota i)
    have hsubset : (active i).filter (· < k) ⊆ Finset.range k := by
      intro j hj
      exact Finset.mem_range.2 (Finset.mem_filter.1 hj).2
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun j _ _ => hnonnegative i j)
    simp only [not_lt] at hpart
    change (∑ j ∈ (active i).filter (· < k), quota i j) +
      (∑ j ∈ outside i, quota i j) = ∑ j ∈ active i, quota i j at hpart
    unfold prefixMass
    linarith only [hpart, hle]
  · intro i
    exact hmass i (Finset.range k)

/-- The regime of `thm:finite-three`. `eligible` can be instantiated with
the pointwise quantitative lower bound on the mass of the active quotas. -/
def FiniteThreePattern (quota : ℕ → ℕ → ℝ) (eligible : ℕ → Prop) : Prop :=
  ∃ (φ : ℕ → ℕ) (count : ℕ) (limit : ℕ → ℝ), StrictMono φ ∧ 3 ≤ count ∧
    (∀ᶠ i in atTop, eligible (φ i)) ∧ (∑ j ∈ Finset.range count, limit j) = 1 ∧
    ∀ j < count, 0 < limit j ∧ Tendsto (fun i => quota (φ i) j) atTop (𝓝 (limit j))

/-- The numerical part of `cor:top-two`. A bounded prefix with limiting
mass one forces the same limit for the first two quotas, provided the
three-or-more positive limits regime is excluded on every subsequence. -/
theorem two_largest_capture_mass (quota : ℕ → ℕ → ℝ) (eligible : ℕ → Prop) (k : ℕ)
    (hnonnegative : ∀ i j, 0 ≤ quota i j)
    (hsorted : ∀ i, Antitone (quota i))
    (hmass : ∀ i s, (∑ j ∈ s, quota i j) ≤ 1)
    (hprefix : Tendsto (prefixMass quota k) atTop (𝓝 1))
    (heligible : ∀ᶠ i in atTop, eligible i)
    (hnoThree : ¬ FiniteThreePattern quota eligible) :
    Tendsto (prefixMass quota 2) atTop (𝓝 1) := by
  by_cases hk : k ≤ 2
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le hprefix tendsto_const_nhds ?_ ?_
    · intro i
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk)
        (fun j _ _ => hnonnegative i j)
    · intro i
      exact hmass i _
  by_contra hnot
  have hrestNot : ¬ Tendsto (fun i => 1 - prefixMass quota 2 i) atTop (𝓝 0) := by
    intro h
    apply hnot
    have hone : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    simpa only [sub_zero, sub_sub_cancel] using hone.sub h
  obtain ⟨ε, hε, hfreq⟩ := frequently_large_of_not_tendsto _
    (fun i => sub_nonneg.2 (hmass i _)) hrestNot
  obtain ⟨φ, hφ, hgap⟩ := extraction_of_frequently_atTop hfreq
  let vector (i : ℕ) (j : Fin k) := quota (φ i) j
  have hvector (i : ℕ) : vector i ∈ Set.pi univ (fun _ : Fin k => Icc (0 : ℝ) 1) := by
    intro j _
    have hj := hmass (φ i) {j.val}
    exact ⟨hnonnegative (φ i) j, by simpa [vector] using hj⟩
  obtain ⟨limits, hlimits, ψ, hψ, hvectorLimit⟩ :=
    (isCompact_univ_pi fun _ : Fin k => isCompact_Icc).isSeqCompact hvector
  let θ := φ ∘ ψ
  have hθ : StrictMono θ := hφ.comp hψ
  let limit (j : ℕ) := if hj : j < k then limits ⟨j, hj⟩ else 0
  have hcoordinate (j : ℕ) (hj : j < k) :
      Tendsto (fun i => quota (θ i) j) atTop (𝓝 (limit j)) := by
    simpa [vector, θ, limit, hj, Function.comp_def] using
      tendsto_pi_nhds.1 hvectorLimit (⟨j, hj⟩ : Fin k)
  have hlimNonnegative (j : ℕ) : 0 ≤ limit j := by
    by_cases hj : j < k
    · have hs := Set.mem_pi.1 hlimits (⟨j, hj⟩ : Fin k) (Set.mem_univ _)
      simpa [limit, hj] using hs.1
    · simp [limit, hj]
  have hlimSorted : Antitone limit := by
    intro i j hij
    by_cases hj : j < k
    · exact le_of_tendsto_of_tendsto' (hcoordinate j hj)
        (hcoordinate i (lt_of_le_of_lt hij hj)) (fun t => hsorted (θ t) hij)
    · simpa [limit, hj] using hlimNonnegative i
  have hprefixLimit (r : ℕ) (hr : r ≤ k) :
      Tendsto (prefixMass quota r ∘ θ) atTop (𝓝 (∑ j ∈ Finset.range r, limit j)) :=
    tendsto_finsetSum _ fun j hj => hcoordinate j ((Finset.mem_range.1 hj).trans_le hr)
  have hlimSum : ∑ j ∈ Finset.range k, limit j = 1 :=
    tendsto_nhds_unique (hprefixLimit k le_rfl) (hprefix.comp hθ.tendsto_atTop)
  have hlimPair : (∑ j ∈ Finset.range 2, limit j) ≤ 1 - ε := by
    refine le_of_tendsto_of_tendsto' (hprefixLimit 2 (by omega)) tendsto_const_nhds ?_
    intro i
    have him := hgap (ψ i)
    dsimp [θ, prefixMass]
    linarith only [him]
  let positive := (Finset.range k).filter (fun j => 0 < limit j)
  have hpositiveSum : ∑ j ∈ positive, limit j = 1 := by
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.range k) (fun j => 0 < limit j) limit
    have hzero : (∑ j ∈ (Finset.range k).filter (fun j => ¬ 0 < limit j), limit j) = 0 := by
      exact Finset.sum_eq_zero fun j hj =>
        le_antisymm (le_of_not_gt (Finset.mem_filter.1 hj).2) (hlimNonnegative j)
    rw [hzero, add_zero, hlimSum] at hsplit
    exact hsplit
  have hpositive : positive.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    simp [hempty] at hpositiveSum
  let last := positive.max' hpositive
  let count := last + 1
  have hlast : last < k ∧ 0 < limit last := by
    have hm : last ∈ positive := Finset.max'_mem positive hpositive
    simpa [positive] using hm
  have hpositiveRange : positive = Finset.range count := by
    ext j
    rw [Finset.mem_range]
    constructor
    · intro hj
      exact Nat.lt_succ_of_le (Finset.le_max' positive j hj)
    · intro hj
      have hjlast : j ≤ last := Nat.le_of_lt_succ hj
      exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (hjlast.trans_lt hlast.1),
        hlast.2.trans_le (hlimSorted hjlast)⟩
  have hcount : 3 ≤ count := by
    by_contra h
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (show count ≤ 2 by omega))
      (fun j _ _ => hlimNonnegative j)
    rw [← hpositiveRange, hpositiveSum] at hle
    linarith only [hle, hlimPair, hε]
  apply hnoThree
  refine ⟨θ, count, limit, hθ, hcount, hθ.tendsto_atTop.eventually heligible,
    hpositiveRange ▸ hpositiveSum, ?_⟩
  intro j hj
  have hm : j ∈ positive := by
    rw [hpositiveRange]
    exact Finset.mem_range.2 hj
  have hdata : j < k ∧ 0 < limit j := by simpa [positive] using hm
  exact ⟨hdata.2, hcoordinate j hdata.1⟩

end HarmoniousTrees.QuotaLimits
