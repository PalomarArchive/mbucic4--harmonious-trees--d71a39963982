module

public import HarmoniousTrees.Compact.PaletteProbeSets
public import HarmoniousTrees.Compact.PaletteObservations

@[expose] public section

/-! The common error budget for occupation probes and weighted segment tests. -/

namespace HarmoniousTrees.Compact

open Finset DenseExact RankedAffine

variable {n D : ℕ} [NeZero n]

theorem palette_joint_failure_lt_one (h : D + 1 + D < n ^ 2) :
    (∑ _ : PaletteProbe n D, Real.exp (-(4 * Real.log (n : ℝ)))) +
      (∑ _ : Fin D × ZMod n, Real.exp (-(4 * Real.log (n : ℝ)))) < 1 := by
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  have hCount : Fintype.card (Fin D × ZMod n) ≤ D * n ^ 2 := by
    rw [Fintype.card_prod, Fintype.card_fin, ZMod.card]
    exact Nat.mul_le_mul_left _ (by nlinarith)
  refine (add_le_add (palette_probe_failure_bound hn (paletteProbe_count_le (n := n) (D := D)))
    (palette_probe_failure_bound hn hCount)).trans_lt ?_
  rw [← add_div]
  exact (div_lt_one (by positivity : 0 < (n : ℝ) ^ 2)).mpr (by exact_mod_cast h)

noncomputable def paletteCoreProbeBound (n I s : ℕ) (w : ℝ) : ℝ :=
  w * (36 * (I : ℝ) * s / n) + 4 * Real.log n * 36 / Real.log w

noncomputable def paletteCoreSegmentBound (n I r B : ℕ) (w M : ℝ) : ℝ :=
  w * (4 * (2 * ((r : ℝ) + 1) / n) * (2 * I)) + 4 * Real.log n * (328 * B * M) / Real.log w

theorem palette_core_probe_sum {V : Type*} [DecidableEq V] (batch : ℕ → Finset V)
    (hDisj : ∀ j, Disjoint (stageVertices ∅ batch j) (batch j)) (k s : ℕ) (w : ℝ) :
    w * (∑ j ∈ range k, 36 * ((batch j).card : ℝ) * s / n) + 4 * Real.log n * 36 / Real.log w =
      paletteCoreProbeBound n (stageVertices ∅ batch k).card s w := by
  have hSum : (∑ j ∈ range k, ((batch j).card : ℝ)) = ((stageVertices ∅ batch k).card : ℝ) := by
    exact_mod_cast sum_stage_card batch k (fun j _ => hDisj j)
  unfold paletteCoreProbeBound
  rw [← hSum]
  simp only [mul_sum, sum_mul, sum_div]

theorem palette_core_probe_small {I B r : ℕ} {w : ℝ} (hw : 0 ≤ w)
    (hSmall : paletteCoreProbeBound n I ((r + 1) ^ 2) w ≤ B)
    {s : ℕ} (hs : s ≤ (r + 1) ^ 2) : paletteCoreProbeBound n I s w ≤ B := by
  apply le_trans _ hSmall
  unfold paletteCoreProbeBound
  gcongr

end HarmoniousTrees.Compact
