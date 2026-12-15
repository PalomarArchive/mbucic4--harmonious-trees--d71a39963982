module

public import HarmoniousTrees.QuotaLimits
public import HarmoniousTrees.SortedQuotas
public import HarmoniousTrees.ActiveMass

@[expose] public section

/-!
The graph-level application of the quota limit arguments in
`Harmonious-trees-revised.tex`, Corollaries `cor:finite` and `cor:top-two`.
-/

open Filter
open scoped Topology BigOperators

namespace HarmoniousTrees

open SortedQuotas QuotaLimits

noncomputable def denseExponentLoss : ℝ := 1 / (10 : ℝ) ^ (200 : ℕ)

/-- The dense-tree theorem excludes this many nonleaves in sufficiently large failures. -/
def DenseCompletion : Prop :=
  ∃ N : ℕ, ∀ T : RainbowCounterexample, N ≤ T.order →
    ((ActiveMass.nonleaves T.graph).card : ℝ) < (T.order : ℝ) ^ (1 - denseExponentLoss)

/-- The intermediate quota proposition, stated on rainbow counterexamples. -/
def IntermediateParentsCompletion : Prop :=
  ∃ N : ℕ, ∀ T : RainbowCounterexample, N ≤ T.order →
    ((ActiveMass.nonleaves T.graph).card : ℝ) ≤ (T.order : ℝ) / (Real.log T.order) ^ (500000 : ℕ) →
    (ActiveMass.intermediateLeaves T.graph : ℝ) < (T.order : ℝ) / (2 * (Real.log T.order) ^ (500 : ℕ))

/-- All but the stated logarithmic allowance belong to active parents. -/
def RainbowCounterexample.hasConcentratedQuotas (T : RainbowCounterexample) : Prop :=
  1 - 1 / (Real.log (T.order : ℝ)) ^ (500 : ℕ) ≤
    ∑ j ∈ active T.graph, normalized T.graph j

/-- The combined dense and intermediate quota reductions, on sequences of failures. -/
def ConcentratedQuotaReduction : Prop :=
  ∀ T : ℕ → RainbowCounterexample, StrictMono (fun i => (T i).order) →
    ∀ᶠ i in atTop, (T i).hasConcentratedQuotas

set_option maxRecDepth 8192 in
private theorem eventual_dense_bound : ∀ᶠ x : ℝ in atTop,
    x ^ (1 - denseExponentLoss) ≤ x / (Real.log x) ^ (500000 : ℕ) := by
  have hLoss : 0 < denseExponentLoss := by unfold denseExponentLoss; positivity
  have hSmall := (isLittleO_log_rpow_rpow_atTop (500000 : ℕ) hLoss).bound one_pos
  filter_upwards [hSmall, eventually_gt_atTop (1 : ℝ)] with x hx hxOne
  have hx0 : 0 < x := zero_lt_one.trans hxOne
  have hLog : 0 < Real.log x := Real.log_pos hxOne
  have hPower : (Real.log x) ^ (500000 : ℕ) ≤ x ^ denseExponentLoss := by
    change ‖(Real.log x) ^ ((500000 : ℕ) : ℝ)‖ ≤ 1 * ‖x ^ denseExponentLoss‖ at hx
    rw [Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg hLog.le _), one_mul,
      Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)] at hx
    exact hx
  refine (le_div_iff₀ (pow_pos hLog _)).mpr ?_
  calc
    _ ≤ x ^ (1 - denseExponentLoss) * x ^ denseExponentLoss :=
      mul_le_mul_of_nonneg_left hPower (Real.rpow_nonneg hx0.le _)
    _ = x ^ (1 - denseExponentLoss + denseExponentLoss) := (Real.rpow_add hx0 _ _).symm
    _ = x := by rw [sub_add_cancel, Real.rpow_one]

set_option maxRecDepth 8192 in
theorem concentrated_of_dense_and_intermediate (hDense : DenseCompletion)
    (hIntermediate : IntermediateParentsCompletion) : ConcentratedQuotaReduction := by
  obtain ⟨N, hDense⟩ := hDense
  obtain ⟨M, hIntermediate⟩ := hIntermediate
  intro T hOrder
  have hRealOrder : Tendsto (fun i => ((T i).order : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hOrder.tendsto_atTop
  have hNonleaves : ∀ᶠ i in atTop, ((ActiveMass.nonleaves (T i).graph).card : ℝ) ≤
      (T i).order / (Real.log (T i).order) ^ (500000 : ℕ) := by
    filter_upwards [hRealOrder.eventually eventual_dense_bound,
      hOrder.tendsto_atTop.eventually_ge_atTop N] with i hi hN
    exact (hDense (T i) hN).le.trans hi
  have hMid : ∀ᶠ i in atTop, (ActiveMass.intermediateLeaves (T i).graph : ℝ) <
      (T i).order / (2 * (Real.log (T i).order) ^ (500 : ℕ)) := by
    filter_upwards [hNonleaves, hOrder.tendsto_atTop.eventually_ge_atTop M] with i hi hM
    exact hIntermediate (T i) hM hi
  exact ActiveMass.eventually_active_mass T hOrder hNonleaves hMid

/-- The two regimes of `thm:many` imply that neither can occur in a failure sequence. -/
def ManyActiveParentsCompletion : Prop :=
  ∃ k : ℕ, ∀ T : ℕ → RainbowCounterexample, StrictMono (fun i => (T i).order) →
    (∀ᶠ i in atTop, (T i).hasConcentratedQuotas) →
    (¬ FixedHeavyPattern (fun i => normalized (T i).graph) (fun i => active (T i).graph) (k + 1)) ∧
      ¬ DiffusePattern (fun i => normalized (T i).graph) (fun i => active (T i).graph)

/-- The `thm:finite-three` regime cannot occur in a failure sequence. -/
def ThreeActiveParentsCompletion : Prop :=
  ∀ T : ℕ → RainbowCounterexample, StrictMono (fun i => (T i).order) →
    ¬ FiniteThreePattern (fun i => normalized (T i).graph) (fun i => (T i).hasConcentratedQuotas)

theorem activeMass_tendsto_one (T : ℕ → RainbowCounterexample)
    (hOrder : StrictMono (fun i => (T i).order)) (hMass : ∀ᶠ i in atTop, (T i).hasConcentratedQuotas) :
    Tendsto (fun i => ∑ j ∈ active (T i).graph, normalized (T i).graph j) atTop (𝓝 1) := by
  have hOrderReal : Tendsto (fun i => ((T i).order : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hOrder.tendsto_atTop
  have hLog : Tendsto (fun i => Real.log ((T i).order : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hOrderReal
  have hPow : Tendsto (fun i => (Real.log ((T i).order : ℝ)) ^ (500 : ℕ)) atTop atTop :=
    (tendsto_pow_atTop (by decide : (500 : ℕ) ≠ 0)).comp hLog
  have hInv : Tendsto (fun i => 1 / (Real.log ((T i).order : ℝ)) ^ (500 : ℕ)) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hPow
  have hLower := (tendsto_const_nhds (x := (1 : ℝ))).sub hInv
  simp only [sub_zero] at hLower
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hLower tendsto_const_nhds hMass
    (Eventually.of_forall fun i => normalized_mass_le_one (T i).graph _)

theorem bounded_prefix_of_many_active (hConcentrated : ConcentratedQuotaReduction)
    (hMany : ManyActiveParentsCompletion) :
    ∃ k : ℕ, ∀ T : ℕ → RainbowCounterexample, StrictMono (fun i => (T i).order) →
      Tendsto (prefixMass (fun i => normalized (T i).graph) k) atTop (𝓝 1) := by
  obtain ⟨k, hMany⟩ := hMany
  refine ⟨k, fun T hOrder => ?_⟩
  have hEligible := hConcentrated T hOrder
  obtain ⟨hHeavy, hDiffuse⟩ := hMany T hOrder hEligible
  exact bounded_prefix_captures_mass _ _ k (fun i => normalized_nonnegative (T i).graph)
    (fun i => normalized_antitone (T i).graph) (fun i => normalized_mass_le_one (T i).graph)
    (activeMass_tendsto_one T hOrder hEligible) (SortedQuotas.eventually_heavy_active T hOrder)
    hHeavy hDiffuse

theorem topTwo_of_active_parent_completions (hConcentrated : ConcentratedQuotaReduction)
    (hMany : ManyActiveParentsCompletion) (hThree : ThreeActiveParentsCompletion) : TopTwoStability := by
  obtain ⟨k, hPrefix⟩ := bounded_prefix_of_many_active hConcentrated hMany
  apply topTwoStability_of_normalized_sum
  intro T hOrder
  have hTopTwo := two_largest_capture_mass (fun i => normalized (T i).graph)
    (fun i => (T i).hasConcentratedQuotas) k
    (fun i => normalized_nonnegative (T i).graph) (fun i => normalized_antitone (T i).graph)
    (fun i => normalized_mass_le_one (T i).graph) (hPrefix T hOrder)
    (hConcentrated T hOrder) (hThree T hOrder)
  exact hTopTwo.congr (prefixMass_two _)

/-- The main theorem reduced to the substantive embedding and rooted-labelling cases. -/
theorem main_of_active_parent_and_hub_completions (hConcentrated : ConcentratedQuotaReduction)
    (hMany : ManyActiveParentsCompletion) (hThree : ThreeActiveParentsCompletion)
    (hOneHub : OneHubCompletion) (hTwoHubs : TwoHubCompletion)
    (hRooted : RootedIntegerTheorem) : MainTheorem :=
  main_of_stability_hubs_rooted (topTwo_of_active_parent_completions hConcentrated hMany hThree)
    hOneHub hTwoHubs hRooted

theorem main_of_completion_cases (hDense : DenseCompletion)
    (hIntermediate : IntermediateParentsCompletion) (hMany : ManyActiveParentsCompletion)
    (hThree : ThreeActiveParentsCompletion) (hOneHub : OneHubCompletion)
    (hTwoHubs : TwoHubCompletion) (hRooted : RootedIntegerTheorem) : MainTheorem :=
  main_of_active_parent_and_hub_completions (concentrated_of_dense_and_intermediate hDense hIntermediate)
    hMany hThree hOneHub hTwoHubs hRooted

end HarmoniousTrees
