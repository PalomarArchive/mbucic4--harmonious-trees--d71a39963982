module

public import HarmoniousTrees.Compact.RobustLeafSample
public import HarmoniousTrees.Compact.PathMenuSampling
public import HarmoniousTrees.Compact.DensePathGeometry

@[expose] public section

/-! The same path sample supports the dense exact matching and the local repair catalogue. -/

open Finset Filter
open scoped BigOperators Topology symmDiff ZMod

namespace HarmoniousTrees.CompactDense

open DenseExact HallPaige WeightedGreedy

noncomputable section

theorem path_requested_parts_subset {n : ℕ} [NeZero n]
    (steps used colorSteps : Finset (ZMod n)) (hZero : 0 ∈ used) (draw : ZMod n → PathCoin) :
    ∀ i, pathRequestedParts steps used colorSteps draw i ⊆ pathModel steps used colorSteps draw i := by
  intro i
  fin_cases i
  · intro x hx
    change x ∈ translates (pathStarts steps draw) used
    exact mem_biUnion.mpr ⟨x,hx,mem_image.mpr ⟨0,hZero,add_zero x⟩⟩
  · exact subset_rfl
  · exact subset_rfl

theorem path_menu_probability_eq (p : ℝ) :
    pathMenuProbability p = (((3/4 : ℝ)^160)/(3^10))*p^10 := by
  unfold pathMenuProbability
  rw [div_pow]
  ring

set_option maxHeartbeats 750000 in
set_option maxRecDepth 3000 in
theorem eventually_robust_path_sample_and {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1/10000) :
    ∀ᶠ n : ℕ in atTop, ∀ [_hn : NeZero n], ∀ (steps used colorSteps : Finset (ZMod n)),
    0 ∈ used → used ⊆ steps → steps.card=4 → used.card=3 → colorSteps.card=2 →
    (∀ i j, pathMenuShifts steps colorSteps i j ⊆ blockPartShifts n i j) →
    let p := (denseFinalSize n b : ℝ)/n
    ∀ extra : (ZMod n → PathCoin) → Prop,
    (∀ (qx qy qz : ℝ) (hx : 0 ≤ qx) (hy : 0 ≤ qy) (hz : 0 ≤ qz)
        (hx' : qx ≤ 1/4) (hy' : qy ≤ 1/4) (hz' : qz ≤ 1/4),
      p/3 ≤ qx → p ≤ qy → p ≤ qz →
      (∀ x i, (FiniteLaw.product (fun _ : ZMod n => pathCoinLaw qx qy qz hx hy hz hx' hy' hz')).probability
        (fun draw => x ∈ pathModel steps used colorSteps draw i) = p) →
      (FiniteLaw.product (fun _ : ZMod n => pathCoinLaw qx qy qz hx hy hz hx' hy' hz')).probability
        (fun draw => ¬extra draw) ≤ 1/2) →
    ∃ draw : ZMod n → PathCoin,
      PathMenuSuccess steps used colorSteps p draw ∧
      DenseExactSampleGood (pathZeroSumModel steps used colorSteps draw) b ∧
        (∀ i, |((pathModel steps used colorSteps draw i).card : ℝ)-denseFinalSize n b| ≤ (n : ℝ)^(3/5 : ℝ)) ∧ extra draw := by
  have hN := (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  have hSmallP : ∀ᶠ n : ℕ in atTop, 64 ≤ (n : ℝ)^b :=
    ((tendsto_rpow_atTop hb).comp hN).eventually (eventually_ge_atTop 64)
  filter_upwards [eventually_dense_final_size hb hb',eventually_dense_statistics_parameters hb hb'
    (K := 146) (C := 12) (E := 10659) (ε := 1/4) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    eventually_signed_menu_scale hb hb' (a := ((3/4 : ℝ)^160)/(3^10)) (K := 730) (ε := 1/4)
      (by positivity) (by norm_num) (by norm_num),
    eventually_exact_from_signed_menus hb hb' 17, hSmallP, eventually_ge_atTop (6800 : ℕ)] with
    n hm hRaw hMenu hExact hSmallP hLarge
  intro inst steps used colorSteps hZ hSub hSteps hUsed hColor hShift p extra hExtra
  let N : ℝ := n
  let m := denseFinalSize n b
  let d := N^(3/5 : ℝ)
  let t := d/(2*N*146^2)
  let B := N^(1-25*b)
  have hn : 0 < n := by omega
  have hN₀ : 0 < N := by dsimp only [N]; exact_mod_cast hn
  have hN₁ : 1 ≤ N := by
    dsimp only [N]
    exact_mod_cast (show 1 ≤ n by omega)
  obtain ⟨hML,hMU,hmN,hRoom,hTarget⟩ := hm
  obtain ⟨hpLow,hpUpper⟩ := dense_final_probability_bounds hn hML hMU
  have hp₁ : 0 ≤ p := by dsimp only [p]; positivity
  have hp₂ : p ≤ 1/64 := by
    refine hpUpper.trans ?_
    rw [Real.rpow_neg hN₀.le,one_div]
    exact (inv_le_inv₀ (by positivity : 0 < N^b) (by norm_num : (0 : ℝ) < 64)).mpr hSmallP
  obtain ⟨ht,htK,hTail,hScale⟩ := hRaw
  obtain ⟨hCount,hUniform⟩ := hMenu p hpLow
  rw [← path_menu_probability_eq] at hCount hUniform
  have hLess := add_lt_add_of_lt_of_le (add_lt_add hTail hUniform) (le_refl (1/2 : ℝ))
  rw [show (1/4:ℝ)+1/4+1/2=1 by norm_num] at hLess
  obtain ⟨draw,hGood,hCatalogue,hPass⟩ := exists_path_statistics_menus_and steps used colorSteps
    (hSub hZ) hSub hSteps hUsed hColor hp₁ hp₂ ht htK hLarge extra (1/2) hExtra hLess
  let raw := pathZeroSumModel steps used colorSteps draw
  have hCenter : N*p = m := by change N*((m : ℝ)/N)=m; field_simp
  have hSizes (i : Fin 3) : |((pathModel steps used colorSteps draw i).card : ℝ)-m| ≤ d := by
    have h := hGood.1 i
    change |((pathZeroSumModel steps used colorSteps draw i).card : ℝ)-N*p| < d at h
    rw [hCenter,pathZeroSumModel,flipThird_card] at h
    exact h.le
  refine ⟨draw,hCatalogue,(fun A hA hZero₀ hZero₁ hClose => ?_),hSizes,hPass⟩
  have hDegree : N*p^2 = targetDegree n m := by
    change N*((m : ℝ)/N)^2=(m : ℝ)^2/N
    field_simp
  have hd : 1 ≤ d := Real.one_le_rpow hN₁ (by norm_num)
  have hCardGood (i : Fin 3) : |((raw i).card : ℝ)-m| ≤ B := by
    have h := hGood.1 i
    change |((raw i).card : ℝ)-N*p| < d at h
    rw [hCenter] at h
    exact h.le.trans (by linarith)
  have hPairGood (i j : Fin 3) (hij : i ≠ j) (a : ZMod n) :
      |((pairsFor raw i j a).card : ℝ)-targetDegree n m| ≤ B := by
    have h := hGood.2.2 i j hij a
    change |((pairsFor raw i j a).card : ℝ)-N*p^2| < d+2*(73:ℝ)^2 at h
    rw [hDegree] at h
    norm_num at h
    exact h.le.trans (by linarith)
  have hFourierGood (i : Fin 3) (a : ZMod n) (ha : a ≠ 0) :
      ‖𝓕 (fun x => (indicator (raw i) x : ℂ)) a‖ ≤ B :=
    (hGood.2.1 i a ha).le.trans (by linarith)
  obtain ⟨hLower,hUpper⟩ := exact_sample_size_bounds hb.le A raw hRoom hMU (hCardGood 0) (hClose 0)
  apply hExact A raw (A 0).card m hA hZero₀ hZero₁ rfl hmN hLower hUpper hClose hCardGood
    (fun _ j k _ _ hjk a _ => hPairGood j k hjk a) hFourierGood hTarget (pathMenuShifts steps colorSteps)
    (zero_mem_path_menu_shifts steps colorSteps) hShift (path_menu_shifts_card steps colorSteps hSteps.le hColor.le)
  intro M hM
  let C := successfulTrials (signedMenuTrials M (pathMenuShifts steps colorSteps))
    (pathMenuEvent steps used colorSteps M) draw
  have hChance : 0 ≤ pathMenuProbability p := by unfold pathMenuProbability; positivity
  have hC := signed_menu_success_has_supply _ 17
    (path_menu_shifts_card steps colorSteps hSteps.le hColor.le) hLarge
    (pathMenuEvent steps used colorSteps) hChance draw hCatalogue M hM
  refine ⟨C,hCount.trans hC,?_⟩
  intro z hz i hi
  have hAt := (mem_successfulTrials _ _ _ _).mp hz
  change signedMenuValue M i z ∈ flipThird (flipThird (pathModel steps used colorSteps draw)) (signedMenuPart M i)
  rw [flipThird_involutive]
  exact path_requested_parts_subset steps used colorSteps hZ draw _ (hAt.2 i hi)

set_option maxRecDepth 3000 in
theorem eventually_robust_path_sample {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1/10000) :
    ∀ᶠ n : ℕ in atTop, ∀ [_hn : NeZero n], ∀ (steps used colorSteps : Finset (ZMod n)),
    0 ∈ used → used ⊆ steps → steps.card=4 → used.card=3 → colorSteps.card=2 →
    (∀ i j, pathMenuShifts steps colorSteps i j ⊆ blockPartShifts n i j) →
    ∃ draw : ZMod n → PathCoin,
      PathMenuSuccess steps used colorSteps ((denseFinalSize n b : ℝ)/n) draw ∧
      DenseExactSampleGood (pathZeroSumModel steps used colorSteps draw) b := by
  filter_upwards [eventually_robust_path_sample_and hb hb'] with n h
  intro inst steps used colorSteps hZ hSub hSteps hUsed hColor hShift
  obtain ⟨draw,hMenu,hExact,_⟩ := h steps used colorSteps hZ hSub hSteps hUsed hColor hShift (fun _ => True)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ => by simp [FiniteLaw.probability])
  exact ⟨draw,hMenu,hExact⟩

theorem eventually_robust_dense_path_sample {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1/10000) :
    ∀ᶠ n : ℕ in atTop, ∀ [_hn : NeZero n],
    ∃ draw : ZMod n → PathCoin,
      PathMenuSuccess densePathLabelSteps densePathUsedSteps densePathColorSteps
        ((denseFinalSize n b : ℝ)/n) draw ∧
      DenseExactSampleGood
        (pathZeroSumModel densePathLabelSteps densePathUsedSteps densePathColorSteps draw) b := by
  filter_upwards [eventually_robust_path_sample hb hb',eventually_gt_atTop (6 : ℕ)] with n h hn
  intro inst
  obtain ⟨hL,hU,hC⟩ := densePathStep_cards hn
  exact h _ _ _ zero_mem_densePathUsedSteps densePathUsedSteps_subset hL hU hC
    densePath_menu_shifts_in_block_window

end

end HarmoniousTrees.CompactDense
