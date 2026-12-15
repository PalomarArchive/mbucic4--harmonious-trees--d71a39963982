module

public import HarmoniousTrees.Compact.DenseLeafJointSample
public import HarmoniousTrees.Compact.RobustPathSample
public import HarmoniousTrees.Compact.DensePathRepairSites

@[expose] public section

/-! Use one path sample for the preliminary quotas, local fixes, and robust closing matching. -/

open Finset Filter
open scoped BigOperators Classical ZMod Topology

namespace HarmoniousTrees.CompactDense

open DenseExact WeightedGreedy

noncomputable section

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1200000 in
theorem eventually_dense_path_joint_sample {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1/10000) :
    ∀ᶠ n : ℕ in atTop, ∀ [_hn : NeZero n] {J : Type} [_dJ : DecidableEq J],
    let N : ℝ := n
    let p := (denseFinalSize n b : ℝ)/N
    let d := N^(1/2+b)
    let E := N^(1-100*b)
    let steps := densePathLabelSteps (n := n)
    let used := densePathUsedSteps (n := n)
    let colors := densePathColorSteps (n := n)
    ∀ (π : ZMod n ≃ ZMod n) (active : Finset J) (blocks : J → Finset (ZMod n)) (quota : J → ℕ) (r : ℝ),
      0 ≤ r → r+7*p/3+2*p ≤ 1 →
      (active.card : ℝ) ≤ 4*N^(1-300*b) → (∑ j ∈ active, (blocks j).card) ≤ n →
      (∀ j ∈ active, |((blocks j).card : ℝ)*r-quota j| ≤ 1) →
      ∃ (draw : ZMod n → PathCoin) (coins : ZMod n → Bool),
        PathMenuSuccess steps used colors p draw ∧ DenseExactSampleGood (pathZeroSumModel steps used colors draw) b ∧
          (∀ i, |((pathModel steps used colors draw i).card : ℝ)-denseFinalSize n b| ≤ (n : ℝ)^(3/5 : ℝ)) ∧
          VertexPathRepairSuccess steps used colors p draw ∧
          StarSampleGood (pathReservedLabels steps used colors) (pathReservedColours steps used colors) π active blocks quota d E draw coins ∧
          ∀ k : ZMod n, k ≠ 0 → ‖𝓕 (fun u => (indicator (pathStarts steps draw) u : ℂ)) k‖ < 2*d := by
  filter_upwards [eventually_robust_path_sample_and hb hb',eventually_dense_final_size hb hb',
    eventually_dense_star_tail hb hb' (K := 167) (D := 27889) (by norm_num) (by norm_num),
    eventually_signed_menu_scale hb hb' (a := ((3/4 : ℝ)^160)/(3^10)) (K := 730) (ε := 1/8)
      (by positivity) (by norm_num) (by norm_num),eventually_gt_atTop (6 : ℕ)] with n hRobust hFinal hStarScales hRepairScales hn
  intro inst J dJ N p d E steps used colors π active blocks quota r hr hRoom hActive hTotal hRound
  have hZ : 0 ∈ used := zero_mem_densePathUsedSteps
  have hSub : used ⊆ steps := densePathUsedSteps_subset
  obtain ⟨hSteps,hUsed,hColors⟩ : steps.card=4 ∧ used.card=3 ∧ colors.card=2 := densePathStep_cards hn
  have hN : 0 < N := by dsimp only [N]; exact_mod_cast (show 0 < n by omega)
  have hN₁ : 1 ≤ N := by dsimp only [N]; exact_mod_cast (show 1 ≤ n by omega)
  have hp₀ : 0 ≤ p := by dsimp only [p]; positivity
  have hpLow := (dense_final_probability_bounds (show 0<n by omega) hFinal.1 hFinal.2.1).1
  have hRepair := (hRepairScales p hpLow).2
  rw [← path_menu_probability_eq] at hRepair
  let t := d/(2*N*167^2)
  let T := Real.exp (-(t*d)+N*(t*167)^2)
  obtain ⟨ht,htK,hE,hScale⟩ := hStarScales
  have hBound : 8*N*T+(Real.sqrt (27889*(active.card : ℝ)*N)+active.card)/E ≤ 1/8 :=
    hScale active.card (by positivity) hActive
  have hExp : 8*N*T ≤ 1/8 := by
    have h := hScale 0 le_rfl (by positivity)
    simpa only [mul_zero,zero_mul,Real.sqrt_zero,add_zero,zero_div] using h
  let A := pathReservedLabels steps used colors
  let D := pathReservedColours steps used colors
  let H (draw : ZMod n → PathCoin) := VertexPathRepairSuccess steps used colors p draw ∧
    (∃ coins, StarSampleGood A D π active blocks quota d E draw coins) ∧
    ∀ k : ZMod n, k ≠ 0 → ‖𝓕 (fun u => (indicator (pathStarts steps draw) u : ℂ)) k‖ < 2*d
  have hExtra (qx qy qz : ℝ) (hx : 0 ≤ qx) (hy : 0 ≤ qy) (hz : 0 ≤ qz)
      (hx' : qx ≤ 1/4) (hy' : qy ≤ 1/4) (hz' : qz ≤ 1/4) (hqx : p/3 ≤ qx) (hqy : p ≤ qy) (hqz : p ≤ qz)
      (hDensity : ∀ x i, (FiniteLaw.product (fun _ : ZMod n => pathCoinLaw qx qy qz hx hy hz hx' hy' hz')).probability
        (fun draw => x ∈ pathModel steps used colors draw i)=p) :
      (FiniteLaw.product (fun _ : ZMod n => pathCoinLaw qx qy qz hx hy hz hx' hy' hz')).probability (fun draw => ¬H draw) ≤ 1/2 := by
    let μ := pathCoinLaw qx qy qz hx hy hz hx' hy' hz'
    let law := FiniteLaw.product (fun _ : ZMod n => μ)
    let O := pathReserveOffsets steps colors
    let sites := shiftedSites O
    have hCard : O.card ≤ 83 := path_reserve_offsets_card steps colors hSteps.le hColors.le
    have hSite (x : ZMod n) : (sites x).card ≤ 83 := card_image_le.trans hCard
    have hUse (x : ZMod n) : ((univ : Finset (ZMod n)).filter (fun y => x ∈ sites y)).card ≤ 83 :=
      (count_shifted_site_uses O univ x).trans hCard
    have hAt (u : ZMod n) (x y : ZMod n → PathCoin) (h : ∀ s ∈ sites u, x s=y s) :=
      path_reserve_local steps used colors hSub u x y (fun s hs => h _ (mem_image_of_mem _ hs))
    have hMarg := path_reserved_marginals steps used colors hSub hSteps hUsed hColors hx hy hz hx' hy' hz' hDensity
    have hD := star_certificate_failure (ε := d) μ A D π sites sites 83 83 83 83
      (fun u x y h => (hAt u x y h).1) (fun u x y h => (hAt u x y h).2) hUse hUse hSite hSite
      hr (by linarith) (fun x => (hMarg x).1) (fun x => (hMarg x).2)
      hRoom active blocks hTotal quota hRound ht (by norm_num at htK ⊢; exact htK) hE
    have hDSmall : law.probability (fun draw => ¬∃ coins, StarSampleGood A D π active blocks quota d E draw coins) ≤ 1/8 :=
      hD.trans (by norm_num [N,t,T] at hBound ⊢; exact hBound)
    have hp' : p ≤ 1/4 := hqy.trans hy'
    have hLocal := path_vertex_repair_catalogue_failure steps used colors hSub hSteps.le hColors.le
      hp₀ hp' hx hy hz hx' hy' hz' hqx (by linarith) (by linarith)
    have hLocalSmall : law.probability (fun draw => ¬VertexPathRepairSuccess steps used colors p draw) ≤ 1/8 := by
      refine hLocal.trans (le_of_lt (lt_of_le_of_lt (mul_le_mul ?_ ?_ (by positivity) (by positivity)) hRepair))
      · exact (pow_le_pow_left₀ (by positivity) (show N ≤ 1+6*N by linarith) 2).trans
          (pow_le_pow_right₀ (by linarith) (by decide))
      · apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply Real.exp_le_exp.mpr
        apply neg_le_neg
        apply div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num)
    have hStartLocal (u : ZMod n) (x y : ZMod n → PathCoin) (h : ∀ s ∈ sites u, x s=y s) :
        u ∈ pathStarts steps x ↔ u ∈ pathStarts steps y :=
      path_requested_membership_local steps used colors (hSub hZ) hSub 0 u x y
        (fun s hs => h _ (mem_image_of_mem _ (mem_union_left _ hs)))
    have hStartP (u : ZMod n) : law.probability (fun draw => u ∈ pathStarts steps draw) =
        qx*(1-qx)^(blockingOffsets steps).card := by
      change (FiniteLaw.product (fun _ : ZMod n => (bernoulliLaw qx hx hx').pair
        ((bernoulliLaw qy hy hy').pair (bernoulliLaw qz hz hz')))).probability
        (fun draw => u ∈ univ.filter (retainedMark steps (fun y => (draw y).1))) = _
      simp only [mem_filter,mem_univ,true_and]
      rw [product_left_channel_probability (bernoulliLaw qx hx hx') _ (fun draw => retainedMark steps draw u)]
      exact retainedMark_density steps u qx hx hx'
    have htSmall : t*(83 : ℕ) ≤ 1 := by change t*167 ≤ 1 at htK; push_cast; linarith
    have hFour := fourier_uniform_failure law (pathStarts steps) d
      (4*Real.exp (-(t*d)+N*(t*83)^2)) (by positivity) (fun k hk => by
        simpa only [Nat.cast_ofNat,N] using local_part_fourier_tail μ (pathStarts steps) sites 83 (by decide)
          hStartLocal hUse hStartP k hk ht htSmall d)
    have hFourSmall : law.probability (fun draw => ¬∀ k : ZMod n, k ≠ 0 →
        ‖𝓕 (fun u => (indicator (pathStarts steps draw) u : ℂ)) k‖ < 2*d) ≤ 1/8 := by
      refine hFour.trans (le_trans ?_ hExp)
      have hE' : Real.exp (-(t*d)+N*(t*83)^2) ≤ T := Real.exp_le_exp.mpr (by
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg t]) hN.le))
      change N*(4*Real.exp (-(t*d)+N*(t*83)^2)) ≤ 8*N*T
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE' (by norm_num)) hN.le).trans
        (by nlinarith [mul_nonneg hN.le (show 0 ≤ T from Real.exp_nonneg _)])
    rw [show (fun draw => ¬H draw) = (fun draw => ¬VertexPathRepairSuccess steps used colors p draw ∨
      (¬∃ coins, StarSampleGood A D π active blocks quota d E draw coins) ∨
      ¬∀ k : ZMod n, k ≠ 0 → ‖𝓕 (fun u => (indicator (pathStarts steps draw) u : ℂ)) k‖ < 2*d) from
        funext (fun _ => propext (by unfold H; tauto))]
    exact (law.probability_or_le _ _).trans
      ((add_le_add hLocalSmall ((law.probability_or_le _ _).trans (add_le_add hDSmall hFourSmall))).trans (by norm_num))
  obtain ⟨draw,hMenu,hExact,hSizes,hSites,⟨coins,hStar⟩,hFour⟩ :=
    hRobust steps used colors hZ hSub hSteps hUsed hColors densePath_menu_shifts_in_block_window H hExtra
  exact ⟨draw,coins,hMenu,hExact,hSizes,hSites,hStar,hFour⟩

end

end HarmoniousTrees.CompactDense
