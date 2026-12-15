module

public import HarmoniousTrees.Compact.DenseSetup
public import HarmoniousTrees.Compact.DensePathJointSample

@[expose] public section

/-! Provide enough intervals to discard those meeting the small core, and enough catalogue choices for all repairs. -/

open Finset
open scoped BigOperators Classical ZMod

namespace HarmoniousTrees.CompactDense

open DenseExact

noncomputable section

open Filter

structure PathBounds (n : ℕ) [NeZero n] (a b : ℝ) : Prop extends DenseBounds n a b where
  long : 6800 ≤ n
  minDegree : 2 ≤ denseM n b
  pack : ∀ I P : ℕ, (n:ℝ)^(1-a) ≤ I → (P:ℝ) ≤ (n:ℝ)^(1-2*a) →
    81*(denseFinalSize n b/3+denseSlack n b)+50*(P+1) ≤ I
  smallCost : 100000*(denseSlack n b:ℝ) ≤ (n:ℝ)^(1-50*b)
  menu : 100000*(denseSlack n b:ℝ) ≤ (n:ℝ)*pathMenuProbability ((denseFinalSize n b:ℝ)/n)/4

set_option maxRecDepth 5500 in
set_option maxHeartbeats 1100000 in
theorem eventually_pathBounds {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb' : b ≤ 1/10000) :
    ∀ᶠ n : ℕ in atTop, ∀ [_hn : NeZero n], PathBounds n a b := by
  have hb := ha.trans hab
  filter_upwards [eventually_denseBounds ha hab hb',eventually_dense_final_size hb hb',
    eventually_dense_power_gap 200000 (show 1-100*b < 1-50*b by linarith),
    eventually_dense_power_gap 500 (show 1-b < 1-a by linarith),
    eventually_dense_power_gap 150 (show 1-2*a < 1-a by linarith),
    eventually_dense_power_gap 2 (show 0 < 3*(100*b) by positivity),
    eventually_signed_menu_scale hb hb' (a := ((3/4 : ℝ)^160)/(3^10)) (K := 730) (ε := 1/8)
      (by positivity) (by norm_num) (by norm_num),
    eventually_ge_atTop (6800:ℕ)] with n hBounds hM hCost hGap hSmall hMin hReq hn
  intro inst
  have H : DenseBounds n a b := hBounds
  have hN : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  rw [Real.rpow_zero,mul_one] at hMin
  have hCut : 2 ≤ (denseM n b:ℝ) := hMin.trans (Nat.le_ceil _)
  have hCeil : (denseSlack n b:ℝ) ≤ 2*(n:ℝ)^(1-100*b) :=
    (Nat.ceil_lt_add_one (show 0 ≤ (n:ℝ)^(1-100*b) by positivity)).le.trans
      (by linarith [Real.one_le_rpow hN (show 0 ≤ 1-100*b by linarith)])
  have hClose : 100000*(denseSlack n b:ℝ) ≤ (n:ℝ)^(1-50*b) := by linarith
  refine ⟨H,hn,by exact_mod_cast hCut,?_,hClose,?_⟩
  · intro I P hI hP
    have hDiv : ((denseFinalSize n b/3+denseSlack n b:ℕ):ℝ) ≤ (denseFinalSize n b:ℝ) := by
      have := H.final
      exact_mod_cast (show denseFinalSize n b/3+denseSlack n b ≤ denseFinalSize n b by omega)
    have hOne := Real.one_le_rpow hN (show 0 ≤ 1-2*a by linarith)
    suffices 81*((denseFinalSize n b/3+denseSlack n b:ℕ):ℝ)+50*((P:ℝ)+1) ≤ (I:ℝ) by exact_mod_cast this
    linarith [hM.2.1]
  · rw [path_menu_probability_eq]
    exact (hClose.trans (Real.rpow_le_rpow_of_exponent_le hN
      (show 1-50*b ≤ 1-15*b by linarith))).trans (hReq ((denseFinalSize n b:ℝ)/n) H.prob.1).1.le

end

end HarmoniousTrees.CompactDense
