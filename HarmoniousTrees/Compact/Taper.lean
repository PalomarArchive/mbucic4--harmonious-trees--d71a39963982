module

public import Mathlib.Data.Int.Interval
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic

@[expose] public section

/-! The directional taper used for transferring weights between shift types. -/

namespace HarmoniousTrees.Compact

open Finset
open scoped BigOperators

def window (R : ℕ) : Finset ℤ := Finset.Icc (-(R : ℤ)) R

theorem zero_in_window (R : ℕ) : 0 ∈ window R := by
  simp [window]

noncomputable def taperWeight (R : ℕ) (j : ℤ) : ℝ := 1 - |(j : ℝ)| / R

private theorem weight_mem_bounds {R : ℕ} (hR : 0 < R) {j : ℤ} (hj : j ∈ window R) :
    0 ≤ taperWeight R j ∧ taperWeight R j ≤ 1 := by
  have hPos : (0 : ℝ) < R := by exact_mod_cast hR
  have hMem := Finset.mem_Icc.mp hj
  have hAbs : |(j : ℝ)| ≤ R := by
    exact abs_le.mpr ⟨by exact_mod_cast hMem.1, by exact_mod_cast hMem.2⟩
  unfold taperWeight
  exact ⟨sub_nonneg.mpr ((div_le_one hPos).mpr hAbs), sub_le_self _ (by positivity)⟩

private theorem weight_diff_le {R : ℕ} (hR : 0 < R) (j s : ℤ) (hs : |s| = 1) :
    taperWeight R j - taperWeight R (j + s) ≤ 1 / (R : ℝ) := by
  have hPos : (0 : ℝ) < R := by exact_mod_cast hR
  have hs' : |(s : ℝ)| = 1 := by exact_mod_cast hs
  have hAbs := abs_add_le (j : ℝ) (s : ℝ)
  rw [hs'] at hAbs
  simp only [taperWeight, Int.cast_add, sub_sub_sub_cancel_left, ← sub_div]
  exact (div_le_div_iff_of_pos_right hPos).mpr (by linarith)

variable {G : Type*} [AddCommGroup G]

noncomputable def taper (R : ℕ) (h : G → ℝ) (d x : G) : ℝ :=
  (window R).sup' ⟨0, zero_in_window R⟩ (fun j => taperWeight R j * h (x + j • d))

theorem taper_ge_local (R : ℕ) (h : G → ℝ) (d x : G) : h x ≤ taper R h d x := by
  have hTerm := le_sup' (s := window R) (fun j => taperWeight R j * h (x + j • d)) (zero_in_window R)
  simpa [taper, taperWeight] using hTerm

theorem taper_bounds {R : ℕ} (hR : 0 < R) {h : G → ℝ} (hh : ∀ x, h x ∈ Set.Icc (0 : ℝ) 1)
    (d x : G) : taper R h d x ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨(hh x).1.trans (taper_ge_local R h d x), ?_⟩
  unfold taper
  apply sup'_le
  intro j hj
  have hw := weight_mem_bounds hR hj
  exact (mul_le_mul hw.2 (hh _).2 (hh _).1 zero_le_one).trans_eq (one_mul _)

private theorem boundary_weight {R : ℕ} {j s : ℤ} (hj : j ∈ window R) (hs : |s| = 1)
    (hOutside : j + s ∉ window R) (hR : 0 < R) : taperWeight R j = 0 := by
  have hMem := mem_Icc.mp hj
  have hNot : ¬ (-(R : ℤ) ≤ j + s ∧ j + s ≤ (R : ℤ)) := fun h => hOutside (mem_Icc.mpr h)
  have hj' : |j| = (R : ℤ) := by
    have hS := abs_eq (show (0 : ℤ) ≤ 1 by norm_num) |>.mp hs
    rcases hS with hS | hS
    · have he : j = (R : ℤ) := by omega
      rw [he, abs_of_nonneg (Int.natCast_nonneg R)]
    · have he : j = -(R : ℤ) := by omega
      rw [he, abs_neg, abs_of_nonneg (Int.natCast_nonneg R)]
  have hAbs : |(j : ℝ)| = R := by exact_mod_cast hj'
  have hPos : (0 : ℝ) < R := by exact_mod_cast hR
  rw [taperWeight, hAbs, div_self hPos.ne', sub_self]

private theorem taper_step_le {R : ℕ} (hR : 0 < R) {h : G → ℝ} (hh : ∀ x, h x ∈ Set.Icc (0 : ℝ) 1)
    (d x : G) (s : ℤ) (hs : |s| = 1) :
    taper R h d (x + s • d) ≤ taper R h d x + 1 / R := by
  conv_lhs => unfold taper
  apply sup'_le
  intro j hj
  by_cases hjs : j + s ∈ window R
  · have hSite : x + s • d + j • d = x + (j + s) • d := by rw [add_zsmul, add_comm (j • d), add_assoc]
    rw [hSite]
    have hDiff := weight_diff_le hR j s hs
    have hTop : taperWeight R (j + s) * h (x + (j + s) • d) ≤ taper R h d x :=
      le_sup' (s := window R) (fun k => taperWeight R k * h (x + k • d)) hjs
    have hDiffMul := mul_le_mul_of_nonneg_right hDiff (hh (x + (j + s) • d)).1
    have hSmall := mul_le_mul_of_nonneg_left (hh (x + (j + s) • d)).2
      (by positivity : 0 ≤ 1 / (R : ℝ))
    rw [sub_mul] at hDiffMul
    linarith
  · rw [boundary_weight hj hs hjs hR, zero_mul]
    exact add_nonneg (taper_bounds hR hh d x).1 (by positivity)

theorem taper_step_lipschitz {R : ℕ} (hR : 0 < R) {h : G → ℝ}
    (hh : ∀ x, h x ∈ Set.Icc (0 : ℝ) 1) (d x : G) :
    |taper R h d (x + d) - taper R h d x| ≤ 1 / (R : ℝ) := by
  have hForward := taper_step_le hR hh d x 1 (by norm_num)
  have hBack := taper_step_le hR hh d (x + d) (-1) (by norm_num)
  simp only [one_zsmul, neg_zsmul, add_neg_cancel_right] at hForward hBack
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem card_window (R : ℕ) : (window R).card = 2 * R + 1 := by
  have h := Int.card_Icc_of_le (a := -(R : ℤ)) (b := R) (by omega)
  change ((window R).card : ℤ) = _ at h
  omega

theorem taper_sum_le [Fintype G] {R : ℕ} (hR : 0 < R) {h : G → ℝ}
    (hh : ∀ x, h x ∈ Set.Icc (0 : ℝ) 1) (d : G) :
    (∑ x, taper R h d x) ≤ (2 * (R : ℝ) + 1) * (∑ x, h x) := by
  have hPoint (x : G) : taper R h d x ≤ ∑ j ∈ window R, h (x + j • d) := by
    unfold taper
    apply sup'_le
    intro j hj
    calc
      _ ≤ h (x + j • d) := mul_le_of_le_one_left (hh _).1 (weight_mem_bounds hR hj).2
      _ ≤ _ := single_le_sum (fun k _ => (hh (x + k • d)).1) hj
  calc
    _ ≤ ∑ x : G, ∑ j ∈ window R, h (x + j • d) := sum_le_sum (fun x _ => hPoint x)
    _ = ∑ j ∈ window R, ∑ x : G, h (x + j • d) := sum_comm
    _ = ∑ _j ∈ window R, ∑ x : G, h x := sum_congr rfl (fun j _ => Equiv.sum_comp (Equiv.addRight (j • d)) h)
    _ = _ := by simp [card_window]

noncomputable def taperMean [Fintype G] (R : ℕ) (h : G → ℝ) (d : G) : ℝ :=
  (∑ x, taper R h d x) / (Fintype.card G : ℝ)

noncomputable def taperMultiplier [Fintype G] (R : ℕ) (h : G → ℝ) (d x : G) : ℝ :=
  (1 - taper R h d x) / (1 - taperMean R h d)

theorem taperMultiplier_sum [Fintype G] {R : ℕ} {h : G → ℝ} {d : G} (hMean : taperMean R h d < 1) :
    ∑ x, taperMultiplier R h d x = (Fintype.card G : ℝ) := by
  have hCard : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have hm : (1 - taperMean R h d) ≠ 0 := sub_ne_zero.mpr hMean.ne'
  simp only [taperMultiplier, ← sum_div, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one]
  apply (div_eq_iff hm).mpr
  unfold taperMean
  field_simp

/-- A masked move has mean one, vanishes on the full mask, and keeps its
directional oscillation bounded by the taper width. -/
theorem taperMultiplier_bounds [Fintype G] {R : ℕ} (hR : 0 < R) {h : G → ℝ}
    (hh : ∀ x, h x ∈ Set.Icc (0 : ℝ) 1) (d x : G) (hMean : taperMean R h d < 1) :
    0 ≤ taperMultiplier R h d x ∧
      (h x = 1 → taperMultiplier R h d x = 0) ∧
      taperMultiplier R h d x ≤ 1 - h x + taperMean R h d / (1 - taperMean R h d) ∧
      |taperMultiplier R h d (x + d) - taperMultiplier R h d x| ≤
        (1 / (R : ℝ)) / (1 - taperMean R h d) := by
  let F := taper R h d x
  let m := taperMean R h d
  have hm : 0 ≤ m := div_nonneg (sum_nonneg fun y _ => (taper_bounds hR hh d y).1) (by positivity)
  have hm' : 0 < 1 - m := sub_pos.mpr hMean
  have hF := (taper_bounds hR hh d x).2
  have hLocal := taper_ge_local R h d x
  refine ⟨div_nonneg (sub_nonneg.mpr hF) hm'.le, ?_, ?_, ?_⟩
  · intro hOne
    have he : taper R h d x = 1 := le_antisymm hF (hOne ▸ hLocal)
    simp [taperMultiplier, he]
  · change (1 - F) / (1 - m) ≤ 1 - h x + m / (1 - m)
    apply (div_le_iff₀ hm').mpr
    rw [add_mul, div_mul_cancel₀ _ hm'.ne']
    have := mul_nonneg hm (hh x).1
    change h x ≤ F at hLocal
    nlinarith
  · change |(1 - taper R h d (x + d)) / (1 - m) - (1 - F) / (1 - m)| ≤ _
    rw [← sub_div, abs_div, abs_of_pos hm']
    apply div_le_div_of_nonneg_right _ hm'.le
    have he : (1 - taper R h d (x + d)) - (1 - F) = -(taper R h d (x + d) - F) := by ring
    rw [he, abs_neg]
    exact taper_step_lipschitz hR hh d x

end HarmoniousTrees.Compact
