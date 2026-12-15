module

public import HarmoniousTrees.Compact.InitialMargins
public import HarmoniousTrees.Compact.WeightTransfer

@[expose] public section

/-! The tapered redistribution of exact candidate type masses on the live sites. -/

namespace HarmoniousTrees.Compact

open Finset

variable {G I : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [Fintype I]

noncomputable def paletteTransfer (rows columns : Finset G) (shift : I → G) (μ : I → ℝ)
    (move : I → I → G → ℝ) (τ : ℝ) (β : I → ℝ) : I → G → ℝ :=
  transferredWeights (initialLiveWeights rows columns shift μ) μ (fun i => β i - τ * μ i) move

omit [Fintype G] in
theorem paletteTransfer_row (rows columns : Finset G) (shift : I → G) (μ : I → ℝ)
    (move : I → I → G → ℝ) (τ : ℝ) (β : I → ℝ) (x : G) :
    rowMargin (paletteTransfer rows columns shift μ move τ β) x =
      rowMargin (initialLiveWeights rows columns shift μ) x :=
  transferred_row_sum _ _ _ _ x

theorem paletteTransfer_type (rows columns : Finset G) (shift : I → G) (μ : I → ℝ)
    (move : I → I → G → ℝ) (τ : ℝ) (β : I → ℝ) (hμ : ∑ i, μ i = 1)
    (hTotal : ∑ i, β i = (rows.card : ℝ) / Fintype.card G)
    (hMean : ∀ i j, ∑ x, move i j x = (Fintype.card G : ℝ))
    (hLive : ∀ i, 0 < (liveShiftRows rows columns (shift i)).card) (i : I) :
    ∑ x, paletteTransfer rows columns shift μ move τ β i x = (Fintype.card G : ℝ) * β i := by
  let s (i : I) := β i - τ * μ i
  have hs : ∑ i, s i = (rows.card : ℝ) / Fintype.card G - τ := by
    simp only [s, sum_sub_distrib, ← mul_sum, hμ, hTotal, mul_one]
  change ∑ x, transferredWeights (initialLiveWeights rows columns shift μ) μ s move i x = _
  exact transferred_type_exact _ μ s β move hMean
    (fun j => initialLiveWeights_type_sum rows columns shift μ j (hLive j)) hμ hs
    (fun j => by dsimp [s]; ring) i

omit [Fintype G] in
theorem paletteTransfer_zero (rows columns : Finset G) (shift : I → G) (μ : I → ℝ)
    (move : I → I → G → ℝ) (τ : ℝ) (β : I → ℝ)
    (hMove : ∀ i j x, x ∉ liveShiftRows rows columns (shift i) ∩ liveShiftRows rows columns (shift j) →
      move i j x = 0) (i : I) (x : G) (hx : x ∉ liveShiftRows rows columns (shift i)) :
    paletteTransfer rows columns shift μ move τ β i x = 0 := by
  apply transferred_zero
  · simp [initialLiveWeights, hx]
  · intro j
    exact ⟨hMove i j x (fun h => hx (mem_inter.mp h).1),
      hMove j i x (fun h => hx (mem_inter.mp h).2)⟩

omit [Fintype G] in
theorem paletteTransfer_column_lipschitz (rows columns : Finset G) (shift : I → G) (μ : I → ℝ)
    (move : I → I → G → ℝ) (τ : ℝ) (β γ : I → ℝ) (hμ₀ : ∀ i, 0 ≤ μ i)
    (hμ : ∑ i, μ i = 1) {J : ℝ} (y : G)
    (hMove : ∀ i j, |move i j (y - shift j) - move i j (y - shift i)| ≤ J) :
    |columnMargin shift (paletteTransfer rows columns shift μ move τ β) y -
      columnMargin shift (paletteTransfer rows columns shift μ move τ γ) y| ≤
        J * ∑ i, |β i - γ i| := by
  have hsub (i : I) : (β i - τ * μ i) - (γ i - τ * μ i) = β i - γ i := by ring
  simpa only [paletteTransfer, columnMargin, hsub] using
    transferred_column_lipschitz (initialLiveWeights rows columns shift μ) μ
      (fun i => β i - τ * μ i) (fun i => γ i - τ * μ i) move shift y hμ₀ hμ hMove

theorem paletteTransfer_column_error (rows columns : Finset G) (shift : I → G) (μ : I → ℝ)
    (move : I → I → G → ℝ) (τ : ℝ) (β : I → ℝ) (hμ₀ : ∀ i, 0 ≤ μ i)
    (hμ : ∑ i, μ i = 1) {J err : ℝ} (hJ : 0 ≤ J) (y : G) (hy : y ∈ columns)
    (hMove : ∀ i j, |move i j (y - shift j) - move i j (y - shift i)| ≤ J)
    (hTransferMass : (∑ i, |β i - τ * μ i|) ≤ 1)
    (hErr : 0 ≤ err)
    (hRatio : ∀ i, (rows.card : ℝ) / (liveShiftRows rows columns (shift i)).card ≤ 1 + err) :
    |columnMargin shift (paletteTransfer rows columns shift μ move τ β) y - 1| ≤
      (∑ i, if y - shift i ∈ rows then 0 else μ i) + (err + J) := by
  let before := columnMargin shift (initialLiveWeights rows columns shift μ) y
  let after := columnMargin shift (paletteTransfer rows columns shift μ move τ β) y
  have hStart := (initialLive_margin_bounds rows columns shift μ hμ₀ hμ hErr hRatio).2 y hy
  change |before - 1| ≤ _ at hStart
  have hChange : |after - before| ≤ J := by
    calc
      _ ≤ J * ∑ i, |β i - τ * μ i| :=
        transferred_column_bound (initialLiveWeights rows columns shift μ) μ
          (fun i => β i - τ * μ i) move shift y hμ₀ hμ hMove
      _ ≤ _ := (mul_le_mul_of_nonneg_left hTransferMass hJ).trans_eq (mul_one J)
  change |after - 1| ≤ _
  calc
    _ = |(after - before) + (before - 1)| := congrArg abs (by ring)
    _ ≤ |after - before| + |before - 1| := abs_add_le _ _
    _ ≤ _ := by linarith

theorem paletteTransfer_reserve (rows columns : Finset G) (shift : I → G) (μ : I → ℝ)
    (move : I → I → G → ℝ) (τ : ℝ) (β : I → ℝ)
    (hμ : ∀ i, 0 ≤ μ i) (hSlack : ∀ j, τ * μ j ≤ β j) {L η α : ℝ} (hL : 0 ≤ L)
    (hMass : 1 / 2 ≤ ∑ j, (β j - τ * μ j)) (hMargin : α ≤ 1 - (1 + η) * ∑ j, (β j - τ * μ j))
    (i : I) (x : G) (hx : x ∈ liveShiftRows rows columns (shift i))
    (hGain : ∀ j, 0 ≤ move j i x)
    (hCap : ∀ j, μ i * move i j x ≤ μ i * (1 + η) - 2 * L) :
    α * μ i + L ≤ paletteTransfer rows columns shift μ move τ β i x :=
  transferred_entry_lower _ μ _ move i x hL hμ
    (fun j => sub_nonneg.mpr (hSlack j)) hMass hMargin
    (initialLiveWeights_entry_ge rows columns shift μ i x hx (hμ i)) hGain hCap

end HarmoniousTrees.Compact
