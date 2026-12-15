module

public import HarmoniousTrees.Compact.BalancedWeights

@[expose] public section

/-! Row and column errors before the palette's weight transfers. -/

namespace HarmoniousTrees.Compact

open Finset

variable {G I : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [Fintype I]

theorem live_normalization_bounds (rows columns : Finset G) (a : G) {m : ℕ}
    (hm : 2 * m < Fintype.card G) (hRows : rows.card + m = Fintype.card G)
    (hCols : columns.card + m = Fintype.card G) :
    0 < (liveShiftRows rows columns a).card ∧
      1 ≤ (rows.card : ℝ) / (liveShiftRows rows columns a).card ∧
      (rows.card : ℝ) / (liveShiftRows rows columns a).card ≤
        1 + m / ((Fintype.card G : ℝ) - 2 * m) := by
  let L := (liveShiftRows rows columns a).card
  obtain ⟨hLower, hUpper⟩ := liveShiftRows_bounds rows columns a
  have hPositive : 0 < L := by dsimp [L]; omega
  have hDen : 0 < (Fintype.card G : ℝ) - 2 * m := by
    have h : 2 * (m : ℝ) < Fintype.card G := by exact_mod_cast hm
    linarith
  have hL : 0 < (L : ℝ) := Nat.cast_pos.mpr hPositive
  have hLe : (L : ℝ) ≤ rows.card := by exact_mod_cast hUpper
  have hLeast : (Fintype.card G : ℝ) - 2 * m ≤ L := by
    have : Fintype.card G ≤ L + 2 * m := by dsimp [L]; omega
    have : (Fintype.card G : ℝ) ≤ (L : ℝ) + 2 * m := by exact_mod_cast this
    linarith
  have hDeficit : (rows.card : ℝ) - L ≤ m := by
    have : rows.card ≤ L + m := by dsimp [L]; omega
    have : (rows.card : ℝ) ≤ (L : ℝ) + m := by exact_mod_cast this
    linarith
  refine ⟨hPositive, (one_le_div hL).mpr hLe, ?_⟩
  change (rows.card : ℝ) / L ≤ _
  rw [← sub_le_iff_le_add', div_sub_one hL.ne']
  exact (div_le_div_of_nonneg_right hDeficit hL.le).trans
    (div_le_div_of_nonneg_left (Nat.cast_nonneg m) hDen hLeast)

private theorem initialLive_margin_error (rows columns : Finset G) (shift : I → G) (μ : I → ℝ)
    (hμ : ∀ i, 0 ≤ μ i) (hTotal : ∑ i, μ i = 1) (site : I → G)
    {err : ℝ} (hErr : 0 ≤ err)
    (hRatio : ∀ i, (rows.card : ℝ) / (liveShiftRows rows columns (shift i)).card ≤ 1 + err) :
    |(∑ i, initialLiveWeights rows columns shift μ i (site i)) - 1| ≤
      (∑ i, if site i ∈ liveShiftRows rows columns (shift i) then 0 else μ i) + err := by
  classical
  let hit (i : I) := site i ∈ liveShiftRows rows columns (shift i)
  let excess (i : I) := if hit i then initialLiveWeights rows columns shift μ i (site i) - μ i else 0
  let lost (i : I) := if hit i then 0 else μ i
  have hEq (i : I) : initialLiveWeights rows columns shift μ i (site i) - μ i = excess i - lost i := by
    by_cases hi : hit i
    · simp only [excess, lost, hi, ite_true, sub_zero]
    · have hNot : site i ∉ liveShiftRows rows columns (shift i) := hi
      simp only [excess, lost, hi, ite_false, zero_sub, initialLiveWeights, ite_eq_right hNot]
  have hExcess (i : I) : 0 ≤ excess i ∧ excess i ≤ err * μ i := by
    by_cases hi : hit i
    · have hLow := initialLiveWeights_entry_ge rows columns shift μ i (site i) hi (hμ i)
      have hBig := mul_le_mul_of_nonneg_right (hRatio i) (hμ i)
      have hVal : initialLiveWeights rows columns shift μ i (site i) =
          ((rows.card : ℝ) / (liveShiftRows rows columns (shift i)).card) * μ i := by
        rw [initialLiveWeights, ite_eq_left hi]
      simp only [excess, hi, ite_true]
      exact ⟨by linarith, by nlinarith [hVal]⟩
    · simp only [excess, hi, ite_false, le_refl, true_and]
      exact mul_nonneg hErr (hμ i)
  have hSum : ∑ i, excess i ≤ err := by
    have h := sum_le_sum (fun i (_ : i ∈ univ) => (hExcess i).2)
    rwa [← mul_sum, hTotal, mul_one] at h
  have hNonneg : 0 ≤ ∑ i, excess i := sum_nonneg (fun i _ => (hExcess i).1)
  have hLost : 0 ≤ ∑ i, lost i := by
    apply sum_nonneg
    intro i _
    dsimp [lost]
    split_ifs
    · exact le_rfl
    · exact hμ i
  rw [← hTotal, ← sum_sub_distrib]
  simp_rw [hEq]
  rw [sum_sub_distrib]
  change |(∑ i, excess i) - ∑ i, lost i| ≤ (∑ i, lost i) + err
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The normalization of the live entries adds at most `err` to the bare deletion errors. -/
theorem initialLive_margin_bounds (rows columns : Finset G) (shift : I → G) (μ : I → ℝ)
    (hμ : ∀ i, 0 ≤ μ i) (hTotal : ∑ i, μ i = 1) {err : ℝ} (hErr : 0 ≤ err)
    (hRatio : ∀ i, (rows.card : ℝ) / (liveShiftRows rows columns (shift i)).card ≤ 1 + err) :
    (∀ x ∈ rows, |rowMargin (initialLiveWeights rows columns shift μ) x - 1| ≤
      (∑ i, if x + shift i ∈ columns then 0 else μ i) + err) ∧
    ∀ y ∈ columns, |columnMargin shift (initialLiveWeights rows columns shift μ) y - 1| ≤
      (∑ i, if y - shift i ∈ rows then 0 else μ i) + err := by
  constructor
  · intro x hx
    simpa only [rowMargin, mem_liveShiftRows, hx, true_and] using
      initialLive_margin_error rows columns shift μ hμ hTotal (fun _ => x) hErr hRatio
  · intro y hy
    simpa only [columnMargin, mem_liveShiftRows, sub_add_cancel, hy, and_true] using
      initialLive_margin_error rows columns shift μ hμ hTotal (fun i => y - shift i) hErr hRatio

end HarmoniousTrees.Compact
