module

public import HarmoniousTrees.Compact.PaletteBalance
public import HarmoniousTrees.Compact.PaletteBudgets
public import HarmoniousTrees.Compact.PaletteScaleArithmetic

@[expose] public section

/-! Instantiate the tapering, weight transfers, and correction at the palette scales. -/

namespace HarmoniousTrees.Compact

open Finset CycleTrades

variable {G I V : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
variable [Fintype I] [DecidableEq I] [Fintype V]
variable {shift : I → G} {row col : V → G}
variable {Sample : Sum V V → Type*} [∀ z, Fintype (Sample z)]

theorem MarginPathFamily.exists_compact_weights_of_path_bounds (P : MarginPathFamily shift row col Sample)
    (hRow : Function.Injective row) (hCol : Function.Injective col)
    (hPath : ∀ z p e, e ∈ P.path z p → isLiveEdge (univ.image row) (univ.image col) e)
    (μ : I → ℝ) (hμ₀ : ∀ i, 0 ≤ μ i) (hμ : ∑ i, μ i = 1)
    {w : ℝ} (hw : 64 ≤ w) {m : ℕ} (hSize : Fintype.card V + m = Fintype.card G)
    (hSparse : (m : ℝ) ≤ (Fintype.card G : ℝ) / w ^ 20)
    (q t : I → ℕ) (hSlots : ∑ i, q i = (∑ i, t i) + Fintype.card V)
    (hQuota : ∀ i, (Fintype.card G : ℝ) * μ i / (16 * w) ≤ q i)
    (hTrade : ∀ i, (t i : ℝ) ≤ (q i : ℝ) / w ^ 21)
    (hUnit : ∀ i x, (∑ r : V, P.meanLoad (.inl r) i x) + ∑ c : V, P.meanLoad (.inr c) i x ≤ w ^ 2 * μ i) :
    let rows := univ.image row
    let columns := univ.image col
    let u (r : V) := ∑ i, if row r + shift i ∈ columns then 0 else μ i
    let v (c : V) := ∑ i, if col c - shift i ∈ rows then 0 else μ i
    (∀ i x, P.weightedLoad u v i x ≤ μ i / 4) →
    (∀ i, ∑ x, P.weightedLoad u v i x ≤ m * w ^ 2 * μ i) →
    ∃ W : I → G → ℝ,
      (∀ r, rowMargin W (row r) = 1) ∧ (∀ c, columnMargin shift W (col c) = 1) ∧
      (∀ i, ∑ x, W i x = (q i : ℝ) - t i) ∧
      (∀ i x, x ∉ liveShiftRows rows columns (shift i) → W i x = 0) ∧
      (∀ i x, x ∈ liveShiftRows rows columns (shift i) → μ i / (64 * w) ≤ W i x) := by
  classical
  intro rows columns u v hCap hTypeLoad
  let N : ℝ := Fintype.card V
  let n : ℝ := Fintype.card G
  let R : ℕ := ⌈w ^ 5⌉₊
  let H := w ^ 2
  let τ := 1 / (32 * w)
  let θ (i : I) := ((q i : ℝ) - t i) / n
  let ε (i : I) := μ i / w ^ 2
  let load := P.weightedLoad u v
  let move := liveMove rows columns shift μ load R
  let η := 25 / w ^ 13
  let α := 1 / (64 * w)
  let J := 2 / (R : ℝ)
  let err := m / (n - 2 * m)
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hw₀ : 0 < w := by linarith
  have hw₁ : 1 ≤ w := by linarith
  have hR₁ : w ^ 5 ≤ (R : ℝ) := Nat.le_ceil _
  have hR₂ : (R : ℝ) ≤ w ^ 5 + 1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ w ^ 5)).le
  have hR : 0 < R := Nat.cast_pos.mp ((pow_pos hw₀ 5).trans_le hR₁)
  have hEta : 0 ≤ η := by dsimp [η]; positivity
  have hEtaHalf : η ≤ 1 / 2 := by
    apply (div_le_iff₀ (pow_pos hw₀ 13)).mpr
    have h := pow_le_pow_right₀ hw₁ (show 1 ≤ 13 by decide)
    rw [pow_one] at h
    linarith
  have hN : N + (m : ℝ) = n := by
    dsimp only [N, n]
    exact_mod_cast hSize
  have hRows : rows.card + m = Fintype.card G := by
    rw [show rows = univ.image row from rfl, card_image_of_injective _ hRow, card_univ, hSize]
  have hCols : columns.card + m = Fintype.card G := by
    rw [show columns = univ.image col from rfl, card_image_of_injective _ hCol, card_univ, hSize]
  obtain ⟨hDen, hContract, hReserve, hBudget⟩ := palette_correction_scales hw hn (Nat.cast_nonneg m) hSparse hR₁
  have hErr : 0 ≤ err := div_nonneg (Nat.cast_nonneg _) hDen.le
  have hSmaller : 2 * m < Fintype.card G := by
    have he : 2 * (m : ℝ) < (Fintype.card G : ℝ) := by
      dsimp only [n] at hDen
      linarith
    exact_mod_cast he
  have hNorm (i : I) := live_normalization_bounds rows columns (shift i) hSmaller hRows hCols
  have hNratio : N / n ≤ 1 := (div_le_one hn).mpr (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hNlow : 3 / 4 ≤ N / n := by
    have hwPow : (4 : ℝ) ≤ w ^ 20 := by
      have h := pow_le_pow_right₀ hw₁ (show 1 ≤ 20 by decide)
      rw [pow_one] at h
      linarith
    have hm : (m : ℝ) ≤ n / 4 := hSparse.trans (div_le_div_of_nonneg_left hn.le (by norm_num) hwPow)
    exact (le_div_iff₀ hn).mpr (by linarith)
  have hTau : 0 ≤ τ := by dsimp [τ]; positivity
  have hTauQuarter : τ ≤ 1 / 4 := by
    apply (div_le_iff₀ (show 0 < 32 * w by positivity)).mpr
    linarith
  have hLoad₀ (i : I) (x : G) : 0 ≤ load i x := by
    have hMean (z : Sum V V) : 0 ≤ P.meanLoad z i x :=
      (abs_nonneg _).trans (P.abs_meanContribution_le z i x)
    have hu (r : V) : 0 ≤ u r := sum_nonneg (fun j _ => by split_ifs <;> first | rfl | exact hμ₀ j)
    have hv (c : V) : 0 ≤ v c := sum_nonneg (fun j _ => by split_ifs <;> first | rfl | exact hμ₀ j)
    exact add_nonneg (sum_nonneg fun x _ => mul_nonneg (hu x) (hMean (.inl x)))
      (sum_nonneg fun x _ => mul_nonneg (hv x) (hMean (.inr x)))
  have hMove (i j : I) (x : G) := liveMove_spec rows columns shift μ load hR hEta hEtaHalf i j x
    (hμ₀ i) (hLoad₀ i) (hCap i)
    ((liveMove_taper_mean_le rows columns shift μ load hR (show 0 ≤ H by positivity) hμ₀ hLoad₀ hCap
      hTypeLoad (by omega) (by omega) i j).trans (palette_taper_bound hw₁ hn (Nat.cast_nonneg m) hSparse
      (Nat.cast_nonneg R) hR₂))
  have hTheta : ∑ i, θ i = N / n := by
    have h : (∑ i, (q i : ℝ)) = (∑ i, (t i : ℝ)) + N := by
      dsimp only [N]
      exact_mod_cast hSlots
    simp only [θ, ← sum_div, sum_sub_distrib, h, add_sub_cancel_left]
  have hSlack (i : I) : τ * μ i + ε i ≤ θ i := by
    have hBox := palette_type_box_above_reserve hw hn (hμ₀ i) (hQuota i) (hTrade i)
      (β := θ i - ε i) (by
        have he : 0 ≤ ε i := div_nonneg (hμ₀ i) (by positivity)
        rw [show θ i - ε i - ((q i : ℝ) - t i) / n = -ε i by dsimp [θ]; ring, abs_neg, abs_of_nonneg he])
    have hτ (i : I) : τ * μ i = μ i / (32 * w) := by dsimp only [τ]; rw [mul_comm, mul_one_div]
    rw [hτ]
    linarith
  have hRemaining : 1 / (40 * w) ≤ 1 - (1 + 2 * η) * (N / n - τ) := by
    have h := palette_taper_reserve hw (show N / n - τ ≤ 1 - 1 / (32 * w) from sub_le_sub_right hNratio _)
    have he : 2 * η = 50 / w ^ 13 := by dsimp only [η]; ring
    rw [he]
    exact h
  have hLoadBudget (i : I) : (∑ x, load i x) + n * ((err + J) * H) * μ i ≤ n * ε i := by
    refine (add_le_add (hTypeLoad i) le_rfl).trans ?_
    have h := mul_le_mul_of_nonneg_right hBudget (mul_nonneg hn.le (hμ₀ i))
    convert h using 1 <;> dsimp only [ε, H, err, J] <;> field_simp [hn.ne', hw₀.ne']
  obtain ⟨W, hRW, hCW, hTW, hOff, hOn⟩ := P.exists_palette_balanced_weights rows columns rfl rfl hRow hCol
    hPath μ θ ε hμ₀ hμ (fun i => div_nonneg (hμ₀ i) (by positivity)) move τ (2 * η) α J H err
    (by positivity) (by positivity) hErr hContract hTheta hSlack (by linarith) (by linarith)
    (hReserve.trans hRemaining) (fun i => (hNorm i).1) (fun i => (hNorm i).2.2)
    (fun i j => (hMove i j 0).1) (fun i j x => (hMove i j x).2.1)
    (fun i j x => (hMove i j x).2.2.1) (fun i j y => by
      have he : y - shift j = (y - shift i) + (shift i - shift j) := by abel
      rw [he]
      exact (hMove i j (y - shift i)).2.2.2.2)
    hUnit (fun i j x => (hMove i j x).2.2.2.1) hLoadBudget
  refine ⟨W, hRW, hCW, fun i => ?_, hOff, fun i x hx => ?_⟩
  · rw [hTW i]
    change n * (((q i : ℝ) - t i) / n) = _
    field_simp [hn.ne']
  · simpa only [α, div_eq_mul_inv, one_mul, mul_comm] using hOn i x hx

end HarmoniousTrees.Compact
