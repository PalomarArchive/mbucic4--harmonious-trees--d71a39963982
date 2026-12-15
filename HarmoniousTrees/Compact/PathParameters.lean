module

public import HarmoniousTrees.Compact.PathMarginals
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

/-! Choose the three coin probabilities to obtain the prescribed path density. -/

open Finset
open scoped BigOperators

namespace HarmoniousTrees.CompactDense

open DenseExact

noncomputable section

theorem exists_isolated_mark_parameter (k : ℕ) {p : ℝ} (hp : 0 ≤ p)
    (hp' : p ≤ 1/8) (hProduct : (k : ℝ)*p ≤ 1/4) :
    ∃ q : ℝ, p ≤ q ∧ q ≤ 2*p ∧ q*(1-q)^k = p := by
  let f (q : ℝ) := q*(1-q)^k
  have hLeft : f p ≤ p := by
    have hPower : (1-p)^k ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    simpa only [f,mul_one] using mul_le_mul_of_nonneg_left hPower hp
  have hRight : p ≤ f (2*p) := by
    have hBern : (1 : ℝ)+(k : ℝ)*(-(2*p)) ≤ (1+(-(2*p)))^k :=
      one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -(2*p)) k
    have hPower : (1/2 : ℝ) ≤ (1-2*p)^k := by
      rw [← sub_eq_add_neg] at hBern
      exact (show (1/2 : ℝ) ≤ 1+(k : ℝ)*(-(2*p)) by linarith [hProduct]).trans hBern
    have hMul := mul_le_mul_of_nonneg_left hPower (show 0 ≤ 2*p by positivity)
    change p ≤ 2*p*(1-2*p)^k
    linarith
  have hCont : Continuous f := by unfold f; fun_prop
  obtain ⟨q,hq,hEq⟩ := intermediate_value_Icc (show p ≤ 2*p by linarith) hCont.continuousOn ⟨hLeft,hRight⟩
  exact ⟨q,hq.1,hq.2,hEq⟩

variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

theorem card_blockingOffsets_le (S : Finset G) : (blockingOffsets S).card ≤ S.card^2 := by
  unfold blockingOffsets
  exact (card_le_card (erase_subset _ _)).trans (card_image_le.trans_eq (by rw [card_product,pow_two]))

theorem exists_equal_density_path_model (steps used colorSteps : Finset G) (hSub : used ⊆ steps)
    (hSteps : steps.card = 4) (hUsed : used.card = 3) (hColors : colorSteps.card = 2)
    {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/64) :
    ∃ qx qy qz : ℝ, ∃ (hx : 0 ≤ qx) (hy : 0 ≤ qy) (hz : 0 ≤ qz)
      (hx' : qx ≤ 1/4) (hy' : qy ≤ 1/4) (hz' : qz ≤ 1/4),
      p/3 ≤ qx ∧ p ≤ qy ∧ p ≤ qz ∧
        ∀ x : G, ∀ i : Fin 3,
          (FiniteLaw.product (fun _ : G => pathCoinLaw qx qy qz hx hy hz hx' hy' hz')).probability
            (fun draw => x ∈ pathModel steps used colorSteps draw i) = p := by
  have hBlockX : (blockingOffsets steps).card ≤ 16 := by simpa [hSteps] using card_blockingOffsets_le steps
  have hBlockZ : (blockingOffsets colorSteps).card ≤ 4 := by simpa [hColors] using card_blockingOffsets_le colorSteps
  have hX : ((blockingOffsets steps).card : ℝ)*(p/3) ≤ 1/4 := by
    have hC : ((blockingOffsets steps).card : ℝ) ≤ 16 := by exact_mod_cast hBlockX
    exact (mul_le_mul_of_nonneg_right hC (by positivity)).trans (by linarith)
  have hZ : ((blockingOffsets colorSteps).card : ℝ)*p ≤ 1/4 := by
    have hC : ((blockingOffsets colorSteps).card : ℝ) ≤ 4 := by exact_mod_cast hBlockZ
    exact (mul_le_mul_of_nonneg_right hC hp).trans (by linarith)
  obtain ⟨qx,hx,hx',hxNum⟩ := exists_isolated_mark_parameter (blockingOffsets steps).card
    (show 0 ≤ p/3 by positivity) (by linarith) hX
  obtain ⟨qz,hz,hz',hzNum⟩ := exists_isolated_mark_parameter (blockingOffsets colorSteps).card hp (by linarith) hZ
  let qy := p/(1-4*(p/3))
  have hDiv : 0 < 1-4*(p/3) := by linarith
  have hy : p ≤ qy := by
    apply (le_div_iff₀ hDiv).mpr
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (show 1-4*(p/3) ≤ 1 by linarith) hp
  have hy' : qy ≤ 1/4 := (div_le_iff₀ hDiv).mpr (by linarith)
  have hQY : qy*(1-4*(p/3)) = p := div_mul_cancel₀ _ hDiv.ne'
  let hZeroX : 0 ≤ qx := by linarith
  let hZeroY : 0 ≤ qy := hp.trans hy
  let hZeroZ : 0 ≤ qz := hp.trans hz
  let hUpperX : qx ≤ 1/4 := by linarith
  let hUpperZ : qz ≤ 1/4 := by linarith
  refine ⟨qx,qy,qz,hZeroX,hZeroY,hZeroZ,hUpperX,hy',hUpperZ,hx,hy,hz,?_⟩
  intro x i
  have hDensity := path_model_density steps used colorSteps hSub x hZeroX hZeroY hZeroZ hUpperX hy' hUpperZ
  fin_cases i
  · refine hDensity.1.trans ?_
    rw [hUsed,hxNum]
    push_cast
    ring
  · refine hDensity.2.1.trans ?_
    simpa only [hSteps,Nat.cast_ofNat,hxNum] using hQY
  · exact hDensity.2.2.trans hzNum

end

end HarmoniousTrees.CompactDense
