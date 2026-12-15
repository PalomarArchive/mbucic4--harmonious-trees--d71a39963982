module

public import HarmoniousTrees.Compact.PaletteTransfer
public import HarmoniousTrees.Compact.PathEnergy

@[expose] public section

/-! Exact doubly stochastic type weights from the live palette's path and transfer bounds. -/

namespace HarmoniousTrees.Compact

open Finset CycleTrades

variable {G I V : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
variable [Fintype I] [DecidableEq I] [Fintype V]
variable {shift : I → G} {row col : V → G}
variable {Sample : Sum V V → Type*} [∀ z, Fintype (Sample z)]

theorem MarginPathFamily.exists_palette_balanced_weights (P : MarginPathFamily shift row col Sample)
    (rows columns : Finset G) (hRows : rows = univ.image row) (hCols : columns = univ.image col)
    (hRow : Function.Injective row) (hCol : Function.Injective col)
    (hPath : ∀ z p e, e ∈ P.path z p → isLiveEdge rows columns e)
    (μ θ ε : I → ℝ) (hμ₀ : ∀ i, 0 ≤ μ i) (hμ : ∑ i, μ i = 1) (hε : ∀ i, 0 ≤ ε i)
    (move : I → I → G → ℝ) (τ η α J H err : ℝ)
    (hJ : 0 ≤ J) (hH : 0 ≤ H) (hErr : 0 ≤ err) (hContract : J * H < 1)
    (hTheta : ∑ i, θ i = (Fintype.card V : ℝ) / Fintype.card G)
    (hSlack : ∀ i, τ * μ i + ε i ≤ θ i)
    (hMassLow : 1 / 2 ≤ (Fintype.card V : ℝ) / Fintype.card G - τ)
    (hMassHigh : (Fintype.card V : ℝ) / Fintype.card G - τ ≤ 1)
    (hMargin : α + (err + J) * H ≤ 1 - (1 + η) * ((Fintype.card V : ℝ) / Fintype.card G - τ))
    (hLive : ∀ i, 0 < (liveShiftRows rows columns (shift i)).card)
    (hRatio : ∀ i, (rows.card : ℝ) / (liveShiftRows rows columns (shift i)).card ≤ 1 + err)
    (hMoveMean : ∀ i j, ∑ x, move i j x = (Fintype.card G : ℝ))
    (hMoveNonneg : ∀ i j x, 0 ≤ move i j x)
    (hMoveZero : ∀ i j x, x ∉ liveShiftRows rows columns (shift i) ∩ liveShiftRows rows columns (shift j) →
      move i j x = 0)
    (hMoveDiff : ∀ i j y, |move i j (y - shift j) - move i j (y - shift i)| ≤ J)
    (hUnit : ∀ i x, (∑ r : V, P.meanLoad (.inl r) i x) + ∑ c : V, P.meanLoad (.inr c) i x ≤ H * μ i) :
    let u (r : V) := ∑ i, if row r + shift i ∈ columns then 0 else μ i
    let v (c : V) := ∑ i, if col c - shift i ∈ rows then 0 else μ i
    (∀ i j x, x ∈ liveShiftRows rows columns (shift i) →
      μ i * move i j x ≤ μ i * (1 + η) - 2 * P.weightedLoad u v i x) →
    (∀ i, (∑ x, P.weightedLoad u v i x) + (Fintype.card G : ℝ) * ((err + J) * H) * μ i ≤
      (Fintype.card G : ℝ) * ε i) →
    ∃ W : I → G → ℝ,
      (∀ r, rowMargin W (row r) = 1) ∧ (∀ c, columnMargin shift W (col c) = 1) ∧
      (∀ i, ∑ x, W i x = (Fintype.card G : ℝ) * θ i) ∧
      (∀ i x, x ∉ liveShiftRows rows columns (shift i) → W i x = 0) ∧
      (∀ i x, x ∈ liveShiftRows rows columns (shift i) → α * μ i ≤ W i x) := by
  classical
  let u (r : V) := ∑ i, if row r + shift i ∈ columns then 0 else μ i
  let v (c : V) := ∑ i, if col c - shift i ∈ rows then 0 else μ i
  dsimp only
  intro hCap hTypeBudget
  let base := paletteTransfer rows columns shift μ move τ
  let N : ℝ := Fintype.card V
  let n : ℝ := Fintype.card G
  have hSize : (rows.card : ℝ) = N := by rw [hRows, card_image_of_injective _ hRow, card_univ]
  have hRowSite (r : V) : row r ∈ rows := hRows.symm ▸ mem_image_of_mem row (mem_univ r)
  have hColSite (c : V) : col c ∈ columns := hCols.symm ▸ mem_image_of_mem col (mem_univ c)
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hβSlack (β : PiLp 1 (fun _ : I => ℝ)) (h : β ∈ typeBox θ ε) (i : I) : τ * μ i ≤ β i := by
    have he := (abs_le.mp (show |β i - θ i| ≤ ε i from h.2 i)).1
    linarith [hSlack i]
  have hβMass (β : PiLp 1 (fun _ : I => ℝ)) (h : β ∈ typeBox θ ε) :
      ∑ i, (β i - τ * μ i) = N / n - τ := by
    have he : (∑ i, β i) = N / n := h.1.trans hTheta
    simp only [sum_sub_distrib, ← mul_sum, hμ, mul_one, he]
  have hWeights (β : PiLp 1 (fun _ : I => ℝ)) (h : β ∈ typeBox θ ε) (i : I) :
      ∑ x, base (fun j => β j) i x = n * β i := by
    have hTotal : (∑ j, β j) = (rows.card : ℝ) / Fintype.card G := by
      rw [h.1, hTheta, hSize]
    exact paletteTransfer_type rows columns shift μ move τ (fun j => β j) hμ hTotal hMoveMean hLive i
  have hZero (β : I → ℝ) (i : I) (x : G) (hx : x ∉ liveShiftRows rows columns (shift i)) :
      base β i x = 0 := paletteTransfer_zero rows columns shift μ move τ β hMoveZero i x hx
  have hSumRow (β : PiLp 1 (fun _ : I => ℝ)) (h : β ∈ typeBox θ ε) :
      ∑ r : V, rowMargin (base (fun j => β j)) (row r) = N := by
    unfold rowMargin
    rw [sum_comm]
    have hOne (i : I) : (∑ r : V, base (fun j => β j) i (row r)) = n * β i := by
      rw [← sum_supported_rows row hRow]
      · exact hWeights β h i
      · intro x hx
        exact hZero _ i x (by simp [hRows, hx])
    simp only [hOne, ← mul_sum]
    have he : (∑ i, β i) = N / n := h.1.trans hTheta
    rw [he, mul_comm, div_mul_cancel₀ _ hn.ne']
  have hSumColumn (β : PiLp 1 (fun _ : I => ℝ)) (h : β ∈ typeBox θ ε) :
      ∑ c : V, columnMargin shift (base (fun j => β j)) (col c) = N := by
    unfold columnMargin
    rw [sum_comm]
    have hOne (i : I) : (∑ c : V, base (fun j => β j) i (col c - shift i)) = n * β i := by
      have hInj : Function.Injective (fun c => col c - shift i) := by
        intro c d he
        exact hCol (by simpa only [sub_add_cancel] using congrArg (fun y => y + shift i) he)
      rw [← sum_supported_rows (fun c => col c - shift i) hInj]
      · exact hWeights β h i
      · intro x hx
        apply hZero _ i x
        intro hCell
        have hcSite : x + shift i ∈ univ.image col := hCols ▸ (mem_liveShiftRows.mp hCell).2
        obtain ⟨c, _, hc⟩ := mem_image.mp hcSite
        exact hx (mem_image.mpr ⟨c, mem_univ c, by rw [hc, add_sub_cancel_right]⟩)
    simp only [hOne, ← mul_sum]
    have he : (∑ i, β i) = N / n := h.1.trans hTheta
    rw [he, mul_comm, div_mul_cancel₀ _ hn.ne']
  have hRowErr (β : I → ℝ) (r : V) : |rowMargin (base β) (row r) - 1| ≤ u r + (err + J) := by
    rw [show rowMargin (base β) (row r) = rowMargin (initialLiveWeights rows columns shift μ) (row r) from
      paletteTransfer_row rows columns shift μ move τ β _]
    exact ((initialLive_margin_bounds rows columns shift μ hμ₀ hμ hErr hRatio).1 _ (hRowSite r)).trans
      (by dsimp [u]; linarith)
  have hColErr (β : PiLp 1 (fun _ : I => ℝ)) (h : β ∈ typeBox θ ε) (c : V) :
      |columnMargin shift (base (fun i => β i)) (col c) - 1| ≤ v c + (err + J) := by
    apply paletteTransfer_column_error rows columns shift μ move τ _ hμ₀ hμ hJ _ (hColSite c)
      (fun i j => hMoveDiff i j (col c)) _ hErr hRatio
    have hAbs (i : I) : |β i - τ * μ i| = β i - τ * μ i := abs_of_nonneg (sub_nonneg.mpr (hβSlack β h i))
    simp only [hAbs, hβMass β h]
    exact hMassHigh
  have hOff (β : I → ℝ) (i : I) (x : G) (hx : x ∉ liveShiftRows rows columns (shift i)) :
      P.balancedWeights (base β) i x = 0 :=
    P.balancedWeights_off_live (base β) rows columns hPath (hZero β) hx
  have hTypeError (β : PiLp 1 (fun _ : I => ℝ)) (h : β ∈ typeBox θ ε) (i : I) :
      (∑ x, |P.correction (fun r => rowMargin (base (fun j => β j)) (row r) - 1)
        (fun c => columnMargin shift (base (fun j => β j)) (col c) - 1) i x|) ≤ n * ε i :=
    (P.sum_abs_correction_le_weightedLoad _ _ u v (add_nonneg hErr hJ) H μ i
      (hRowErr (fun j => β j)) (hColErr β h) (hUnit i)).trans (hTypeBudget i)
  let K : NNReal := ⟨J * H, mul_nonneg hJ hH⟩
  have hK : K < 1 := hContract
  obtain ⟨β, hβ, hExact⟩ := P.exists_balanced_exact_types base θ ε μ hε hJ hK (by rfl) hμ hTheta hRow hUnit
    hWeights hSumRow
    (fun β _ i x hx => hOff (fun j => β j) i x (by simp [hRows, hx])) hTypeError
    (fun β _ γ _ r => (paletteTransfer_row rows columns shift μ move τ (fun j => β j) (row r)).trans
      (paletteTransfer_row rows columns shift μ move τ (fun j => γ j) (row r)).symm)
    (fun β _ γ _ c => paletteTransfer_column_lipschitz rows columns shift μ move τ (fun j => β j)
      (fun j => γ j) hμ₀ hμ (col c) (fun i j => hMoveDiff i j (col c)))
  let W := P.balancedWeights (base (fun j => β j))
  refine ⟨W, P.balancedWeights_row _ hRow (hSumRow β hβ),
    P.balancedWeights_column _ hCol (hSumColumn β hβ), ?_, hOff _, ?_⟩
  · intro i
    have hm := hExact i
    change (∑ x, W i x) / n = θ i at hm
    rw [div_eq_iff hn.ne'] at hm
    simpa only [mul_comm] using hm
  · intro i x hx
    have hLoad₀ : 0 ≤ P.weightedLoad u v i x := by
      have hNorm (z : Sum V V) : 0 ≤ P.meanLoad z i x :=
        (abs_nonneg _).trans (P.abs_meanContribution_le z i x)
      have hu (r : V) : 0 ≤ u r := by
        apply sum_nonneg
        intro j _
        split_ifs
        · exact le_rfl
        · exact hμ₀ j
      have hv (c : V) : 0 ≤ v c := by
        apply sum_nonneg
        intro j _
        split_ifs
        · exact le_rfl
        · exact hμ₀ j
      unfold MarginPathFamily.weightedLoad
      exact add_nonneg (sum_nonneg fun r _ => mul_nonneg (hu r) (hNorm (.inl r)))
        (sum_nonneg fun c _ => mul_nonneg (hv c) (hNorm (.inr c)))
    have hBefore : (α + (err + J) * H) * μ i + P.weightedLoad u v i x ≤ base (fun j => β j) i x :=
      paletteTransfer_reserve rows columns shift μ move τ (fun j => β j) hμ₀ (hβSlack β hβ) hLoad₀
        (by rw [hβMass β hβ]; exact hMassLow) (by rw [hβMass β hβ]; exact hMargin)
        i x hx (fun j => hMoveNonneg j i x) (fun j => hCap i j x hx)
    have hCorrect := P.correction_le_weightedLoad _ _ u v (add_nonneg hErr hJ) H μ i x
      (hRowErr (fun j => β j)) (hColErr β hβ) (hUnit i x)
    have hCorrectLow := (abs_le.mp hCorrect).1
    change α * μ i ≤ base (fun j => β j) i x + P.correction _ _ i x
    nlinarith only [hBefore, hCorrectLow]

end HarmoniousTrees.Compact
