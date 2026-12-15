module

public import HarmoniousTrees.Compact.DensePoolBlocks

@[expose] public section

/-! The total shortfall is at most the excluded vertices, three pool deficits and two rounding allowances. -/

open Finset Filter
open scoped BigOperators Classical ZMod

namespace HarmoniousTrees.CompactDense

noncomputable section

def denseSlack (n : ℕ) (b : ℝ) := ⌈(n : ℝ)^(1-100*b)⌉₊

def denseM (n : ℕ) (b : ℝ) := denseDegreeCutoff n (100*b)

def slot {A : Type*} [Inhabited A] {N : ℕ} (g : Fin N → A) (j : ℕ) :=
  if hj : j < N then g ⟨j,hj⟩ else default

@[simp] theorem slot_at {A : Type*} [Inhabited A] {N : ℕ} (g : Fin N → A) (j : Fin N) :
    slot g j.val = g j := by simp [slot,j.isLt]

theorem sum_slot {N : ℕ} (g : Fin N → ℕ) : ∑ j ∈ range N, slot g j = ∑ j, g j := by
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [slot_at]

variable {n N : ℕ} [NeZero n] {b : ℝ}

structure StageBounds (n : ℕ) [NeZero n] (b : ℝ) : Prop where
  parts : CanPartition n b
  positive : 0 < denseM n b
  small : denseM n b ≤ n
  low : (denseM n b : ℝ) ≤ (n : ℝ)^(1-50*(100*b))
  cost : 2*(denseM n b:ℝ)*((n:ℝ)/(denseM n b:ℝ)^2) ≤ (denseSlack n b:ℝ)
  residual : (n:ℝ)*(n:ℝ)^(-(100*b)) ≤ (denseSlack n b:ℝ)
  matchPairs : ∀ {s r : ℕ} (w : Fin s → ZMod n) (X Y : Finset (ZMod n)),
    X.card = s → Y.card = s → (n : ℝ)/(denseM n b:ℝ)^2 ≤ s →
    1 ≤ r → (r : ℝ) ≤ (n : ℝ)^(1-50*(100*b)) → (∀ x, multiplicity w x ≤ r) →
    FourierBound X ((n : ℝ)^(1/2+100*b)) → FourierBound Y ((n : ℝ)^(1/2+100*b)) →
    ∃ P : Finset (Fin s × ZMod n), PairMatching w X Y P ∧
      ((s-P.card : ℕ) : ℝ) ≤ (s : ℝ)*(n : ℝ)^(-(100*b))

theorem eventually_stageBounds {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1/10000) :
    ∀ᶠ n : ℕ in atTop, ∀ [_hn : NeZero n], StageBounds n b := by
  filter_upwards [eventually_canPartition hb hb',eventually_dense_stage_scales hb hb'
    (show (0:ℝ) ≤ 0 by norm_num),eventually_denseApprox (show 0 < 100*b by positivity)
      (by linarith),eventually_ge_atTop (1:ℕ)] with n hPart hScale hMatch hn
  intro inst
  have hN : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have h : 0 < (n:ℝ) := by linarith
  have hE : (n:ℝ)^(1-100*b) ≤ (denseSlack n b:ℝ) := Nat.le_ceil _
  have hM : 1 ≤ (denseM n b:ℝ) := hScale.1.1
  refine ⟨hPart,by exact_mod_cast hM,?_,hScale.1.2,hScale.2.1.trans hE,?_,?_⟩
  · have hL : (denseM n b:ℝ) ≤ (n:ℝ) := hScale.1.2.trans
      ((Real.rpow_le_rpow_of_exponent_le hN (show 1-50*(100*b) ≤ 1 by linarith)).trans_eq
        (Real.rpow_one _))
    exact_mod_cast hL
  · rw [sub_eq_add_neg,Real.rpow_add h,Real.rpow_one] at hE
    exact hE
  · intro s r w X Y
    exact hMatch w X Y

namespace StagePools.Blocks

variable {P : StagePools n b} {tag : Fin N → Bool} {d : Fin N → ℕ}
  (A : P.Blocks tag d)

def loss (count : Fin N → ℕ) (i : Fin N) := denseStageShortfall n (count i) (A.q i) (100*b)

set_option maxHeartbeats 500000 in
theorem total (h : StageBounds n b) (hN : N ≤ 2*denseM n b)
    (count : Fin N → ℕ) (hd : ∀ i, d i ≤ count i) :
    (∑ i, A.loss count i) ≤ ((∑ i, count i) - (∑ i, d i)) + P.deficit tag d + 2*denseSlack n b := by
  let left := fun i => count i - A.q i
  have he : (∑ i, left i) + (∑ i, A.q i) = ∑ i, count i := by
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun i _ => Nat.sub_add_cancel ((A.le i).trans (hd i)))
  have hS := dense_total_shortfall n N (slot count) (slot A.q) (100*b)
    (by rw [sum_slot]; exact A.size)
  rw [← Fin.sum_univ_eq_sum_range,← Fin.sum_univ_eq_sum_range] at hS
  simp only [slot_at] at hS
  have hCut : (N:ℝ)*((n:ℝ)/(denseM n b:ℝ)^2) ≤ (denseSlack n b:ℝ) :=
    (mul_le_mul_of_nonneg_right (show (N:ℝ) ≤ 2*(denseM n b:ℝ) by exact_mod_cast hN)
      (by positivity)).trans h.cost
  have hT : (∑ i, A.loss count i) ≤ (∑ i, left i)+denseSlack n b+denseSlack n b := by
    have hu := hS.trans (add_le_add (add_le_add le_rfl hCut) h.residual)
    exact_mod_cast hu
  have := A.short
  omega

end StagePools.Blocks

end

end HarmoniousTrees.CompactDense
