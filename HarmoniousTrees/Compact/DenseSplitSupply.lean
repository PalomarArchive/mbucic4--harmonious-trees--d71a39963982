module

public import HarmoniousTrees.Compact.DenseFourierPartition
public import HarmoniousTrees.Compact.DenseStageScales
public import HarmoniousTrees.Compact.MenuScales

@[expose] public section

/-! Uniform partition estimates for every stage of either dense construction. -/

open Finset Filter
open scoped BigOperators Classical ZMod

namespace HarmoniousTrees.CompactDense

open DenseExact WeightedGreedy CyclicConvolution

noncomputable section

variable {n : ℕ} [NeZero n]

def FourierBound (S : Finset (ZMod n)) (B : ℝ) : Prop :=
  ∀ k ≠ 0, ‖setFourier S k‖ ≤ B

def CanPartition (n : ℕ) [NeZero n] (b : ℝ) : Prop :=
  ∀ {J : Type} [Fintype J], Fintype.card J ≤ 2*n →
    ∀ (base : Finset (ZMod n)) (q : J → ℕ), (∑ j, q j) ≤ base.card →
      FourierBound base (2*(n : ℝ)^(1/2+b)) →
      ∃ part : J → Finset (ZMod n), (∀ j, part j ⊆ base ∧ (part j).card = q j ∧
          FourierBound (part j) ((n : ℝ)^(1/2+100*b))) ∧
        ∀ i j, i ≠ j → Disjoint (part i) (part j)

set_option maxHeartbeats 650000 in
theorem eventually_canPartition {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1/10000) :
    ∀ᶠ n : ℕ in atTop, ∀ [_hn : NeZero n], CanPartition n b := by
  filter_upwards [eventually_polynomial_exp_small 2 (show 0 < 2*b by positivity)
      (show (0:ℝ) < 1/4 by norm_num) (show (0:ℝ) < 1/16 by norm_num),
    eventually_dense_stage_scales hb hb' (show (0:ℝ) ≤ 0 by norm_num),
    eventually_ge_atTop (1 : ℕ)] with n hTail hScale hn
  intro hnz J inst hJ base q hq hF
  let N : ℝ := n
  let d := N^(1/2+b)
  let t := d/(2*N)
  have hN₁ : 1 ≤ N := by dsimp only [N]; exact_mod_cast hn
  have hN : 0 < N := by linarith
  have ht : 0 ≤ t := by unfold t d; positivity
  have hd : d ≤ N := by
    unfold d
    nth_rw 2 [← Real.rpow_one N]
    exact Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith)
  have ht' : t ≤ 1 := (div_le_one (by positivity : 0 < 2*N)).mpr (by linarith)
  have hExp : -(t*d)+N*t^2 = -(1/4)*N^(2*b) := by
    have hs : d^2=N*N^(2*b) := by
      dsimp only [d]
      rw [← Real.rpow_natCast (N^(1/2+b)) (2 : ℕ),← Real.rpow_mul hN.le,
        show (1/2+b)*(↑(2:ℕ) : ℝ)=1+2*b by push_cast; ring,Real.rpow_add hN,Real.rpow_one]
    unfold t
    field_simp
    nlinarith only [hs]
  have hFail : (Fintype.card J : ℝ)*(1+N)*(4*Real.exp (-(t*d)+N*t^2)) < 1 := by
    rw [hExp]
    have hj : (Fintype.card J : ℝ) ≤ 2*N := by unfold N; exact_mod_cast hJ
    have h₁ := mul_le_mul hj (show 1+N ≤ 2*N by linarith) (by positivity) (by positivity)
    have h₂ := mul_le_mul_of_nonneg_right h₁
      (show 0 ≤ 4*Real.exp (-(1/4)*N^(2*b)) by positivity)
    change N^2*Real.exp (-(1/4)*N^(2*b)) < 1/16 at hTail
    linarith only [h₂,hTail]
  have hqj (j : J) : q j ≤ base.card :=
    (single_le_sum (f := q) (fun _ _ => Nat.zero_le _) (mem_univ j)).trans hq
  rcases base.eq_empty_or_nonempty with he|hne
  · subst base
    refine ⟨fun _ => ∅,?_,by simp⟩
    intro j
    have hj : q j = 0 := Nat.eq_zero_of_le_zero (by simpa using hqj j)
    refine ⟨Subset.refl _,by simp [hj],?_⟩
    intro k _
    simp [setFourier,ZMod.dft_apply,indicator]
    <;> positivity
  obtain ⟨part,hPart,hDis,hFreq⟩ := exists_fourier_quota_blocks base hne q hq ht ht' hFail
  refine ⟨part,fun j => ⟨(hPart j).1,(hPart j).2,?_⟩,hDis⟩
  intro k hk
  have hp : (0:ℝ) < base.card := by exact_mod_cast card_pos.mpr hne
  have hRatio : (q j : ℝ)/base.card ≤ 1 := (div_le_one hp).mpr (by exact_mod_cast hqj j)
  have hf : ‖setFourier base k‖ ≤ 2*d := hF k hk
  have he : 5*d ≤ N^(1/2+100*b) := hScale.2.2.1
  refine (hFreq j k).trans ?_
  have hMul := mul_le_mul_of_nonneg_right hRatio (norm_nonneg (setFourier base k))
  change _ ≤ N^(1/2+100*b)
  linarith only [hMul,hf,he]

end

end HarmoniousTrees.CompactDense
