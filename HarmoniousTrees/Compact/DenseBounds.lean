module

public import HarmoniousTrees.Compact.DenseStagePlan
public import HarmoniousTrees.Compact.DenseLeafJointSample
public import HarmoniousTrees.Compact.DenseTreeParents

@[expose] public section

/-! Common numerical estimates for both dense constructions, including the integer roundings. -/

open Finset
open scoped BigOperators Classical ZMod

namespace HarmoniousTrees.CompactDense

open DenseExact

noncomputable section

open Filter

structure DenseBounds (n : ℕ) [NeZero n] (a b : ℝ) : Prop where
  stage : StageBounds n b
  large : 6 < n
  positive : 0 < denseSlack n b
  tiny : 2*denseSlack n b ≤ n
  window : (n:ℝ)^(3/5:ℝ) ≤ denseSlack n b
  final : 100*denseSlack n b ≤ denseFinalSize n b
  hub : 8*(n:ℝ)^a ≤ heldLeafSlopeLimit n b
  slope : heldLeafSlopeLimit n b ≤ denseSlack n b
  count : ∀ H : ℕ, H*denseM n b ≤ 2*n → (H:ℝ) ≤ 2*(n:ℝ)^(1-300*b)
  core : ∀ H F : ℕ, H*denseM n b ≤ 2*n → F ≤ heldLeafSlopeLimit n b + 2 →
    2*(H+F+1+n/denseM n b) ≤ denseSlack n b
  active : 1 ≤ (n:ℝ)^(1-300*b)
  room : 4*(n:ℝ)^(1-300*b) + 5*(denseFinalSize n b:ℝ) ≤ (n:ℝ)^(1-a)
  close : 1000*(denseSlack n b:ℝ) ≤ (n:ℝ)^(1-50*b)
  repairs : 1000*(denseSlack n b:ℝ) ≤ (n:ℝ)^(1-20*b)
  prob : (n:ℝ)^(-b)/2 ≤ (denseFinalSize n b : ℝ)/n ∧ (denseFinalSize n b : ℝ)/n ≤ 1/4

set_option maxHeartbeats 1400000 in
theorem eventually_denseBounds {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb' : b ≤ 1/10000) :
    ∀ᶠ n : ℕ in atTop, ∀ [_hn : NeZero n], DenseBounds n a b := by
  have hb := ha.trans hab
  filter_upwards [eventually_stageBounds hb hb',eventually_dense_final_size hb hb',
    eventually_dense_power_gap 20 (show 1-300*b < 1-100*b by linarith),
    eventually_dense_power_gap 12 (show 1-b < 1-a by linarith),
    eventually_dense_power_gap 8 hab,
    eventually_dense_power_gap 300 (show 1-100*b < 1-b by linarith),
    eventually_dense_power_gap 2000 (show 1-100*b < 1-50*b by linarith),
    eventually_ge_atTop (7:ℕ)] with n hStage hM hCore hMass hHub hGap hCost hn
  intro inst
  let N : ℝ := n
  have hN₁ : 1 ≤ N := by dsimp only [N]; exact_mod_cast (show 1 ≤ n by omega)
  have hN : 0 < N := by linarith
  let E := N^(1-100*b)
  let D := N^(1-300*b)
  have hD : 1 ≤ D := Real.one_le_rpow hN₁ (by linarith)
  have hDE : 20*D ≤ E := hCore
  have hDM : D ≤ N^(1-b) := Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith)
  have hNK : N^b ≤ D := Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith)
  have hK : (heldLeafSlopeLimit n b:ℝ) ≤ 2*D :=
    (Nat.ceil_lt_add_one (show 0 ≤ N^b by positivity)).le.trans (by linarith)
  have he : E ≤ (denseSlack n b:ℝ) := Nat.le_ceil E
  have he' : (denseSlack n b:ℝ) ≤ 2*E := (Nat.ceil_lt_add_one (show 0 ≤ E by
    dsimp [E]; positivity)).le.trans (by linarith)
  have hY : N^(1-a) ≤ N := by
    nth_rw 2 [← Real.rpow_one N]
    exact Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith)
  have hEU : 1000*(denseSlack n b:ℝ) ≤ N^(1-50*b) :=
    (show 1000*(denseSlack n b:ℝ) ≤ 2000*E by linarith).trans hCost
  have hMain : 100*(denseSlack n b:ℝ) ≤ (denseFinalSize n b:ℝ) := by
    change 300*E ≤ N^(1-b) at hGap
    have hl : 3/4*N^(1-b) ≤ (denseFinalSize n b:ℝ) := hM.1
    linarith
  have hh : 12*N^(1-b) ≤ N^(1-a) := hMass
  have hm : (denseFinalSize n b:ℝ) ≤ N^(1-b) := hM.2.1
  have hCount (H : ℕ) (hH : H*denseM n b ≤ 2*n) : (H:ℝ) ≤ 2*D := by
    have hM₀ : N^(300*b) ≤ (denseM n b:ℝ) := by
      rw [show 300*b = 3*(100*b) by ring]
      exact Nat.le_ceil _
    have hCast : (H:ℝ)*(denseM n b:ℝ) ≤ 2*N := by dsimp only [N]; exact_mod_cast hH
    have hD' : D = N/N^(300*b) := by rw [show D = N^(1-300*b) from rfl,Real.rpow_sub hN,Real.rpow_one]
    rw [hD',← mul_div_assoc]
    exact (le_div_iff₀ (by positivity)).mpr
      ((mul_le_mul_of_nonneg_left hM₀ (Nat.cast_nonneg H)).trans hCast)
  refine ⟨hStage,hn,?_,?_,?_,by exact_mod_cast hMain,hHub.trans (Nat.le_ceil _),?_,hCount,?_,hD,
    ?_,hEU,hEU.trans (Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith)),
    (dense_final_probability_bounds (by omega) hM.1 hM.2.1).1,?_⟩
  · exact_mod_cast (show (0:ℝ)<denseSlack n b by linarith)
  · exact_mod_cast (show 2*(denseSlack n b:ℝ) ≤ (n:ℝ) by change _ ≤ N; linarith)
  · exact (Real.rpow_le_rpow_of_exponent_le hN₁ (show 3/5 ≤ 1-100*b by linarith)).trans he
  · exact_mod_cast (show (heldLeafSlopeLimit n b:ℝ) ≤ (denseSlack n b:ℝ) by linarith)
  · intro H F hH hF
    have hDiv := hCount (n/denseM n b) ((Nat.div_mul_le_self _ _).trans (by omega))
    have hf : (F:ℝ) ≤ (heldLeafSlopeLimit n b:ℝ)+2 := by exact_mod_cast hF
    have hA := hCount H hH
    exact_mod_cast (show 2*((H:ℝ)+F+1+((n/denseM n b:ℕ):ℝ)) ≤ (denseSlack n b:ℝ) by linarith)
  · change 4*D+5*(denseFinalSize n b:ℝ) ≤ N^(1-a)
    linarith
  · apply (div_le_iff₀ hN).mpr
    linarith

end

end HarmoniousTrees.CompactDense
