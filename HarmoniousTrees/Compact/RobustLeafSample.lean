module

public import HarmoniousTrees.Compact.ExactFromMenus
public import HarmoniousTrees.Compact.JointSamplingScales
public import HarmoniousTrees.Compact.LeafMenuSampling

@[expose] public section

/-! The same leaf sample supports the dense exact matching and the local repair catalogue. -/

open Finset Filter
open scoped BigOperators Topology symmDiff ZMod

namespace HarmoniousTrees.CompactDense

open DenseExact HallPaige WeightedGreedy

noncomputable section

def DenseExactSampleGood {n : ℕ} [NeZero n] (raw : CyclicParts n) (b : ℝ) : Prop :=
  ∀ A : CyclicParts n, BalancedZero A → 0 ∉ A 0 → 0 ∉ A 1 →
    (∀ i, ((raw i ∆ A i).card : ℝ) ≤ (n : ℝ)^(1-50*b)) → PerfectZeroSumMatching A

theorem exact_sample_size_bounds {n m : ℕ} [NeZero n] {b : ℝ} (hb : 0 ≤ b)
    (A raw : CyclicParts n)
    (hLow : (n : ℝ)^(1-b)/2+4*(n : ℝ)^(1-25*b) ≤ m)
    (hHigh : (m : ℝ) ≤ (n : ℝ)^(1-b))
    (hRaw : |((raw 0).card : ℝ)-m| ≤ (n : ℝ)^(1-25*b))
    (hClose : ((raw 0 ∆ A 0).card : ℝ) ≤ (n : ℝ)^(1-50*b)) :
    (n : ℝ)^(1-b)/2+2*(n : ℝ)^(1-25*b) ≤ ((A 0).card : ℝ) ∧
    ((A 0).card : ℝ) ≤ 2*(n : ℝ)^(1-b) := by
  let B := (n : ℝ)^(1-25*b)
  have hN : (1 : ℝ) ≤ n := by exact_mod_cast NeZero.pos n
  have hExp : (n : ℝ)^(1-50*b) ≤ B := Real.rpow_le_rpow_of_exponent_le hN (by linarith)
  have hBound := (abs_le.mp ((abs_card_sub_le_symmDiff (raw 0) (A 0)).trans (hClose.trans hExp)))
  have hBoundRaw := abs_le.mp hRaw
  have hBig : (n : ℝ)^(1-b)/2+4*B ≤ (n : ℝ)^(1-b) := hLow.trans hHigh
  have hNo : 0 ≤ (n : ℝ)^(1-b) := by positivity
  exact ⟨by linarith,by linarith⟩

theorem dense_final_probability_bounds {n m : ℕ} {b : ℝ} (hn : 0 < n)
    (hLower : (3/4 : ℝ)*(n : ℝ)^(1-b) ≤ m) (hUpper : (m : ℝ) ≤ (n : ℝ)^(1-b)) :
    (n : ℝ)^(-b)/2 ≤ (m : ℝ)/n ∧ (m : ℝ)/n ≤ (n : ℝ)^(-b) := by
  let N : ℝ := n
  have hN : 0 < N := by dsimp only [N]; exact_mod_cast hn
  have hEq : N^(-b)*N = N^(1-b) := by
    nth_rw 2 [← Real.rpow_one N]
    rw [← Real.rpow_add hN]
    congr 1
    ring
  constructor
  · apply (le_div_iff₀ hN).mpr
    change (N^(-b)/2)*N ≤ m
    rw [show (N^(-b)/2)*N = (N^(-b)*N)/2 by ring,hEq]
    linarith [show 0 ≤ N^(1-b) by positivity]
  · apply (div_le_iff₀ hN).mpr
    rwa [hEq]

private theorem leaf_shifts_in_block_shifts {n : ℕ} (i j : Fin 3) :
    leafMenuShifts i j ⊆ blockPartShifts n i j := by
  fin_cases i <;> fin_cases j <;> simp [leafMenuShifts,blockPartShifts,blockLabelWindow]

private theorem leaf_menu_part_membership {n : ℕ} [NeZero n] (draw : ZMod n → Fin 3)
    (i : Fin 3) (x : ZMod n) : draw x = leafChannel i → x ∈ leafModel draw i := by
  fin_cases i <;> simp [leafModel,leafChannel,sampledSet]

set_option maxHeartbeats 600000 in
theorem eventually_robust_leaf_sample_and {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1/10000) :
    ∀ᶠ n : ℕ in atTop, ∀ [_hn : NeZero n],
      let p := (denseFinalSize n b : ℝ)/n
      ∀ (extra : (ZMod n → Fin 3) → Prop),
      (∀ (hp : 0 ≤ p) (hp' : p ≤ 1/4),
        (FiniteLaw.product (fun _ : ZMod n => exteriorLaw p hp hp')).probability (fun draw => ¬extra draw) ≤ 1/2) →
      ∃ draw : ZMod n → Fin 3, LeafMenuSuccess p draw ∧ DenseExactSampleGood (leafZeroSumModel draw) b ∧
        (∀ i, |((leafModel draw i).card : ℝ)-denseFinalSize n b| ≤ (n : ℝ)^(3/5 : ℝ)) ∧ extra draw := by
  have hN := (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  have hSmallP : ∀ᶠ n : ℕ in atTop, 4 ≤ (n : ℝ)^b :=
    ((tendsto_rpow_atTop hb).comp hN).eventually (eventually_ge_atTop 4)
  filter_upwards [eventually_dense_final_size hb hb',eventually_dense_statistics_parameters hb hb'
    (K := 2) (C := 30) (E := 3) (ε := 1/4) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    eventually_signed_menu_scale hb hb' (a := 1) (K := 10) (ε := 1/4) (by norm_num) (by norm_num) (by norm_num),
    eventually_exact_from_signed_menus hb hb' 1, hSmallP, eventually_ge_atTop (400 : ℕ)] with
    n hm hRaw hMenu hExact hSmallP hLarge
  intro inst p extra hExtra
  let N : ℝ := n
  let m := denseFinalSize n b
  let d := N^(3/5 : ℝ)
  let t := d/(2*N*2^2)
  let B := N^(1-25*b)
  have hn : 0 < n := by omega
  have hN₀ : 0 < N := by dsimp only [N]; exact_mod_cast hn
  have hN₁ : 1 ≤ N := by
    dsimp only [N]
    exact_mod_cast (show 1 ≤ n by omega)
  obtain ⟨hML,hMU,hmN,hRoom,hTarget⟩ := hm
  obtain ⟨hpLow,hpUpper⟩ := dense_final_probability_bounds hn hML hMU
  have hp₁ : 0 ≤ p := by dsimp only [p]; positivity
  have hp₂ : p ≤ 1/4 := by
    refine hpUpper.trans ?_
    rw [Real.rpow_neg hN₀.le,one_div]
    exact (inv_le_inv₀ (by positivity : 0 < N^b) (by norm_num : (0 : ℝ) < 4)).mpr hSmallP
  obtain ⟨ht,htK,hTail,hScale⟩ := hRaw
  obtain ⟨hCount,hUniform⟩ := hMenu p hpLow
  simp only [one_mul] at hCount hUniform
  have hLess := add_lt_add_of_lt_of_le (add_lt_add hTail hUniform) (le_refl (1/2 : ℝ))
  rw [show (1/4:ℝ)+1/4+1/2=1 by norm_num] at hLess
  obtain ⟨draw,hGood,hCatalogue,hPass⟩ := exists_leaf_statistics_menus_and hp₁ hp₂ ht htK hLarge
    extra (1/2) (hExtra hp₁ hp₂) hLess
  have hCenter : N*p = m := by change N*((m : ℝ)/N)=m; field_simp
  have hSizes (i : Fin 3) : |((leafModel draw i).card : ℝ)-m| ≤ d := by
    have h := hGood.1 i
    change |((leafZeroSumModel draw i).card : ℝ)-N*p| < d at h
    rw [hCenter,leafZeroSumModel,flipThird_card] at h
    exact h.le
  refine ⟨draw,hCatalogue,(fun A hA hZero₀ hZero₁ hClose => ?_),hSizes,hPass⟩
  have hDegree : N*p^2 = targetDegree n m := by
    change N*((m : ℝ)/N)^2=(m : ℝ)^2/N
    field_simp
  have hd : 1 ≤ d := Real.one_le_rpow hN₁ (by norm_num)
  have hCardGood (i : Fin 3) : |((leafZeroSumModel draw i).card : ℝ)-m| ≤ B := by
    have h := hGood.1 i
    change |((leafZeroSumModel draw i).card : ℝ)-N*p| < d at h
    rw [hCenter] at h
    exact h.le.trans (by linarith)
  have hPairGood (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (a : ZMod n)
      (ha : a ≠ 0 ∨ i=2) : |((pairsFor (leafZeroSumModel draw) j k a).card : ℝ)-targetDegree n m| ≤ B := by
    have h := hGood.2.2 i j k hij hik hjk a ha
    change |((pairsFor (leafZeroSumModel draw) j k a).card : ℝ)-N*p^2| < d+2 at h
    rw [hDegree] at h
    exact h.le.trans (by linarith)
  have hFourierGood (i : Fin 3) (a : ZMod n) (ha : a ≠ 0) :
      ‖𝓕 (fun x => (indicator (leafZeroSumModel draw i) x : ℂ)) a‖ ≤ B :=
    (hGood.2.1 i a ha).le.trans (by linarith)
  obtain ⟨hLower,hUpper⟩ := exact_sample_size_bounds hb.le A (leafZeroSumModel draw) hRoom hMU (hCardGood 0) (hClose 0)
  apply hExact A (leafZeroSumModel draw) (A 0).card m hA hZero₀ hZero₁ rfl hmN hLower hUpper hClose
    hCardGood hPairGood hFourierGood hTarget leafMenuShifts (fun _ _ => mem_singleton_self _)
    leaf_shifts_in_block_shifts (fun _ _ => (card_singleton _).le)
  intro M hM
  let C := successfulTrials (signedMenuTrials M leafMenuShifts) (leafMenuEvent M) draw
  have hC := signed_menu_success_has_supply leafMenuShifts 1 (fun _ _ => (card_singleton _).le) hLarge
    leafMenuEvent (show 0 ≤ p^10 by positivity) draw hCatalogue M hM
  refine ⟨C,hCount.trans hC,?_⟩
  intro z hz i hi
  have hGood := (mem_successfulTrials _ _ _ _).mp hz
  change signedMenuValue M i z ∈ flipThird (leafZeroSumModel draw) (signedMenuPart M i)
  rw [leafZeroSumModel,flipThird_involutive]
  exact leaf_menu_part_membership _ _ _ (hGood.2 i hi)

theorem eventually_robust_leaf_sample {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1/10000) :
    ∀ᶠ n : ℕ in atTop, ∀ [_hn : NeZero n], ∃ draw : ZMod n → Fin 3,
      LeafMenuSuccess ((denseFinalSize n b : ℝ)/n) draw ∧
      DenseExactSampleGood (leafZeroSumModel draw) b := by
  filter_upwards [eventually_robust_leaf_sample_and hb hb'] with n h
  intro inst
  obtain ⟨draw,hMenu,hExact,_⟩ := h (fun _ => True) (fun _ _ => by simp [FiniteLaw.probability])
  exact ⟨draw,hMenu,hExact⟩

end

end HarmoniousTrees.CompactDense
