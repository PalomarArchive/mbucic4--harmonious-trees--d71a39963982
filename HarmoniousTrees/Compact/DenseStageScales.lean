module

public import HarmoniousTrees.Compact.DenseBranchScales
public import HarmoniousTrees.Compact.DenseScales

@[expose] public section

/-! Compare the sizes used by the preliminary batches and the final matching. -/

open Filter
open scoped Topology

namespace HarmoniousTrees.CompactDense

noncomputable section

theorem eventually_dense_stage_scales {b C : ℝ} (hb : 0 < b) (hb' : b ≤ 1/10000) (hC : 0 ≤ C) :
    ∀ᶠ n : ℕ in atTop,
      let N : ℝ := n
      let δ := 100*b
      let M := (denseDegreeCutoff n δ : ℝ)
      let E := N^(1-δ)
      (1 ≤ M ∧ M ≤ N^(1-50*δ)) ∧ 2*M*(N/M^2) ≤ E ∧
        5*N^(1/2+b) ≤ N^(1/2+δ) ∧ C*E ≤ N^(1-50*b) ∧ C*E ≤ N^(1-20*b) := by
  filter_upwards [eventually_dense_power_gap 2 (show 300*b < 1-50*(100*b) by linarith),
    eventually_dense_power_gap 2 (show 1-300*b < 1-100*b by linarith),
    eventually_dense_power_gap 5 (show 1/2+b < 1/2+100*b by linarith),
    eventually_dense_power_gap C (show 1-100*b < 1-50*b by linarith),
    eventually_dense_power_gap C (show 1-100*b < 1-20*b by linarith),
    eventually_ge_atTop (1 : ℕ)] with n hGrow hSmall hFour hClose hRepair hn
  intro N δ M E
  have hN₁ : 1 ≤ N := by dsimp only [N]; exact_mod_cast hn
  have hN : 0 < N := by linarith
  have hBase : N^(300*b) ≤ M := by
    change N^(300*b) ≤ (⌈N^(3*δ)⌉₊ : ℝ)
    rw [show 300*b=3*δ by dsimp only [δ]; ring]
    exact Nat.le_ceil _
  have hCeil : M < N^(300*b)+1 := by
    change (⌈N^(3*δ)⌉₊ : ℝ) < N^(300*b)+1
    rw [show 300*b=3*δ by dsimp only [δ]; ring]
    exact Nat.ceil_lt_add_one (by positivity)
  have hBase₁ : 1 ≤ N^(300*b) := Real.one_le_rpow hN₁ (by positivity)
  have hM : 1 ≤ M := hBase₁.trans hBase
  have hM₀ : 0 < M := by linarith
  have hBig : M ≤ N^(1-50*δ) := by
    refine (show M ≤ 2*N^(300*b) by linarith).trans ?_
    exact hGrow
  have hS : 2*M*(N/M^2) ≤ E := by
    have hEq : 2*M*(N/M^2)=2*N/M := by field_simp <;> ring
    rw [hEq]
    have hBound : 2*N/N^(300*b) ≤ E := by
      rw [mul_div_assoc]
      change 2*N^(1-300*b) ≤ E at hSmall
      rw [Real.rpow_sub hN, Real.rpow_one] at hSmall
      exact hSmall
    exact (div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hN _) hBase).trans hBound
  exact ⟨⟨hM,hBig⟩,hS,hFour,hClose,hRepair⟩

theorem eventually_dense_dispersed_mark_bound :
    ∀ᶠ n : ℕ in atTop,
      2*(denseFinalSize n (1/10000 : ℝ) : ℝ) ≤ (n : ℝ)^(1-50*(100*(1/100000000 : ℝ))) := by
  filter_upwards [eventually_dense_final_size (b := 1/10000) (by norm_num) (by norm_num),
    eventually_dense_power_gap 2 (show 1-(1/10000 : ℝ)<1-50*(100*(1/100000000 : ℝ)) by norm_num)] with n hM hGap
  exact (mul_le_mul_of_nonneg_left hM.2.1 (by norm_num)).trans hGap

end

end HarmoniousTrees.CompactDense
