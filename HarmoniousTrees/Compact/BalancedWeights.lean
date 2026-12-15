module

public import HarmoniousTrees.Compact.FlowSupport
public import HarmoniousTrees.Compact.TypeFixedPoint

@[expose] public section

/-! Passing from tapered weights to weights with exact row and column margins. -/

namespace HarmoniousTrees.Compact

open Finset CycleTrades
open scoped BigOperators

variable {G I R C : Type*} [AddCommGroup G] [DecidableEq G] [Fintype I] [DecidableEq I]
variable [Fintype R] [Fintype C] {shift : I → G} {row : R → G} {col : C → G}
variable {Sample : Sum R C → Type*} [∀ z, Fintype (Sample z)]

noncomputable def rowMargin (M : I → G → ℝ) (x : G) : ℝ := ∑ i, M i x

noncomputable def columnMargin (shift : I → G) (M : I → G → ℝ) (y : G) : ℝ :=
  ∑ i, M i (y - shift i)

noncomputable def MarginPathFamily.balancedWeights (P : MarginPathFamily shift row col Sample)
    (M : I → G → ℝ) (i : I) (x : G) : ℝ :=
  M i x + P.correction (fun r => rowMargin M (row r) - 1) (fun c => columnMargin shift M (col c) - 1) i x

theorem MarginPathFamily.balancedWeights_row (P : MarginPathFamily shift row col Sample)
    (M : I → G → ℝ) (hRow : Function.Injective row)
    (hTotal : ∑ r : R, rowMargin M (row r) = (Fintype.card R : ℝ)) (r : R) :
    rowMargin (P.balancedWeights M) (row r) = 1 := by
  have hZero : ∑ r : R, (rowMargin M (row r) - 1) = 0 := by
    simp [sum_sub_distrib, hTotal]
  unfold rowMargin MarginPathFamily.balancedWeights
  rw [sum_add_distrib, P.correction_row_sum _ hZero hRow]
  simp [rowMargin]

theorem MarginPathFamily.balancedWeights_column (P : MarginPathFamily shift row col Sample)
    (M : I → G → ℝ) (hCol : Function.Injective col)
    (hTotal : ∑ c : C, columnMargin shift M (col c) = (Fintype.card C : ℝ)) (c : C) :
    columnMargin shift (P.balancedWeights M) (col c) = 1 := by
  have hZero : ∑ c : C, (columnMargin shift M (col c) - 1) = 0 := by
    simp [sum_sub_distrib, hTotal]
  unfold columnMargin MarginPathFamily.balancedWeights
  rw [sum_add_distrib, P.correction_column_sum _ hZero hCol]
  simp [columnMargin]

theorem MarginPathFamily.balancedWeights_off_live (P : MarginPathFamily shift row col Sample)
    (M : I → G → ℝ) (rows columns : Finset G)
    (hPath : ∀ z p e, e ∈ P.path z p → isLiveEdge rows columns e)
    (hSupports : ∀ i x, x ∉ liveShiftRows rows columns (shift i) → M i x = 0)
    {i : I} {x : G} (hx : x ∉ liveShiftRows rows columns (shift i)) :
    P.balancedWeights M i x = 0 := by
  simp only [MarginPathFamily.balancedWeights, hSupports i x hx, P.correction_zero_off_live rows columns hPath _ _ hx,
    add_zero]

section TypeTotals

variable [Fintype G]

noncomputable def MarginPathFamily.normalizedTypeMass (P : MarginPathFamily shift row col Sample)
    (M : I → G → ℝ) (i : I) : ℝ :=
  (∑ x, P.balancedWeights M i x) / (Fintype.card G : ℝ)

omit [DecidableEq G] in
private theorem group_card_pos : 0 < (Fintype.card G : ℝ) :=
  Nat.cast_pos.mpr Fintype.card_pos

theorem MarginPathFamily.type_mass_change (P : MarginPathFamily shift row col Sample)
    (M : I → G → ℝ) (β : I → ℝ) (i : I)
    (hMass : ∑ x, M i x = (Fintype.card G : ℝ) * β i) :
    P.normalizedTypeMass M i - β i =
      (∑ x, P.correction (fun r => rowMargin M (row r) - 1)
        (fun c => columnMargin shift M (col c) - 1) i x) / (Fintype.card G : ℝ) := by
  unfold MarginPathFamily.normalizedTypeMass MarginPathFamily.balancedWeights
  rw [sum_add_distrib, hMass, add_div]
  have hn : (Fintype.card G : ℝ) ≠ 0 := ne_of_gt (group_card_pos (G := G))
  rw [mul_comm ((Fintype.card G : ℝ)) (β i), mul_div_cancel_right₀ _ hn]
  ring

theorem MarginPathFamily.type_mass_error (P : MarginPathFamily shift row col Sample)
    (M : I → G → ℝ) (β : I → ℝ) (i : I) {E : ℝ}
    (hMass : ∑ x, M i x = (Fintype.card G : ℝ) * β i)
    (hError : (∑ x, |P.correction (fun r => rowMargin M (row r) - 1)
      (fun c => columnMargin shift M (col c) - 1) i x|) ≤ (Fintype.card G : ℝ) * E) :
    |β i - P.normalizedTypeMass M i| ≤ E := by
  rw [abs_sub_comm, P.type_mass_change M β i hMass, abs_div, abs_of_pos (group_card_pos (G := G))]
  apply (div_le_iff₀ (group_card_pos (G := G))).mpr
  exact (abs_sum_le_sum_abs _ _).trans (by simpa only [mul_comm] using hError)

omit [AddCommGroup G] in
theorem sum_supported_rows (row : R → G) (hRow : Function.Injective row) (f : G → ℝ)
    (hOutside : ∀ x ∉ (univ : Finset R).image row, f x = 0) :
    ∑ x, f x = ∑ r, f (row r) := by
  calc
    _ = ∑ x ∈ (univ : Finset R).image row, f x :=
      (sum_subset (subset_univ _) (fun x _ h => hOutside x h)).symm
    _ = _ := sum_image hRow.injOn

theorem MarginPathFamily.normalizedTypeMass_total (P : MarginPathFamily shift row col Sample)
    (M : I → G → ℝ) (hRow : Function.Injective row)
    (hTotal : ∑ r : R, rowMargin M (row r) = (Fintype.card R : ℝ))
    (hSupport : ∀ i x, x ∉ (univ : Finset R).image row → P.balancedWeights M i x = 0) :
    (∑ i, P.normalizedTypeMass M i) = (Fintype.card R : ℝ) / Fintype.card G := by
  unfold MarginPathFamily.normalizedTypeMass
  rw [← sum_div]
  apply congrArg (fun z : ℝ => z / (Fintype.card G : ℝ))
  have hRows (i : I) := sum_supported_rows row hRow (P.balancedWeights M i) (hSupport i)
  simp_rw [hRows]
  rw [sum_comm]
  change (∑ r : R, rowMargin (P.balancedWeights M) (row r)) = _
  simp only [P.balancedWeights_row M hRow hTotal, sum_const, card_univ, nsmul_eq_mul, mul_one]

theorem MarginPathFamily.normalized_change_difference (P : MarginPathFamily shift row col Sample)
    (M M' : I → G → ℝ) (β γ : I → ℝ) (i : I)
    (hMass : ∑ x, M i x = (Fintype.card G : ℝ) * β i)
    (hMass' : ∑ x, M' i x = (Fintype.card G : ℝ) * γ i) :
    (β i - P.normalizedTypeMass M i) - (γ i - P.normalizedTypeMass M' i) =
      -(∑ x, P.correction (fun r => rowMargin M (row r) - rowMargin M' (row r))
        (fun c => columnMargin shift M (col c) - columnMargin shift M' (col c)) i x) / (Fintype.card G : ℝ) := by
  rw [show (β i - P.normalizedTypeMass M i) - (γ i - P.normalizedTypeMass M' i) =
    -((P.normalizedTypeMass M i - β i) - (P.normalizedTypeMass M' i - γ i)) by ring]
  rw [P.type_mass_change M β i hMass, P.type_mass_change M' γ i hMass', ← sub_div, neg_div, ← sum_sub_distrib]
  apply congrArg (fun z : ℝ => -(z / (Fintype.card G : ℝ)))
  apply sum_congr rfl
  intro x _
  rw [P.correction_sub]
  simp only [sub_sub_sub_cancel_right]

theorem MarginPathFamily.normalized_type_response_bound (P : MarginPathFamily shift row col Sample)
    (M M' : I → G → ℝ) (β γ μ : I → ℝ) (i : I) {err H : ℝ} (hErr : 0 ≤ err)
    (hMass : ∑ x, M i x = (Fintype.card G : ℝ) * β i)
    (hMass' : ∑ x, M' i x = (Fintype.card G : ℝ) * γ i)
    (hRow : ∀ r, rowMargin M (row r) = rowMargin M' (row r))
    (hColumn : ∀ c, |columnMargin shift M (col c) - columnMargin shift M' (col c)| ≤ err)
    (hLoad : ∀ x, (∑ r : R, P.meanLoad (.inl r) i x) + ∑ c : C, P.meanLoad (.inr c) i x ≤ H * μ i) :
    |(β i - P.normalizedTypeMass M i) - (γ i - P.normalizedTypeMass M' i)| ≤ err * H * μ i := by
  let f (r : R) := rowMargin M (row r) - rowMargin M' (row r)
  let g (c : C) := columnMargin shift M (col c) - columnMargin shift M' (col c)
  have hf (r : R) : |f r| ≤ 0 + err := by simp [f, hRow, hErr]
  have hg (c : C) : |g c| ≤ 0 + err := by exact (zero_add err).symm ▸ hColumn c
  rw [P.normalized_change_difference M M' β γ i hMass hMass', abs_div, abs_neg,
    abs_of_pos (group_card_pos (G := G))]
  change |∑ x, P.correction f g i x| / (Fintype.card G : ℝ) ≤ _
  apply (div_le_iff₀ (group_card_pos (G := G))).mpr
  apply (abs_sum_le_sum_abs _ _).trans
  have hPoint (x : G) : |P.correction f g i x| ≤ err * H * μ i := by
    have h := P.correction_bound_with_reserve f g (fun _ => 0) (fun _ => 0) i x hf hg
    simp only [zero_mul, sum_const_zero, add_zero, zero_add] at h
    exact h.trans ((mul_le_mul_of_nonneg_left (hLoad x) hErr).trans_eq (by ring))
  exact (sum_le_sum (fun x _ => hPoint x)).trans_eq (by simp [mul_comm])

/-- The compact fixed-point step applied to the corrected edge weights.
The hypotheses are the type totals before correction, the absolute correction
budget, and the sensitivity of the column excesses. -/
theorem MarginPathFamily.exists_balanced_exact_types (P : MarginPathFamily shift row col Sample)
    (base : (I → ℝ) → I → G → ℝ) (θ ε μ : I → ℝ) {H J : ℝ} {K : NNReal}
    (hRadius : ∀ i, 0 ≤ ε i) (hJ : 0 ≤ J) (hK : K < 1) (hKH : (K : ℝ) = J * H)
    (hμ : ∑ i, μ i = 1)
    (hCenter : ∑ i, θ i = (Fintype.card R : ℝ) / Fintype.card G)
    (hRow : Function.Injective row)
    (hLoad : ∀ i x, (∑ r : R, P.meanLoad (.inl r) i x) + ∑ c : C, P.meanLoad (.inr c) i x ≤ H * μ i)
    (hMass : ∀ β ∈ typeBox θ ε, ∀ i, ∑ x, base (fun j => β j) i x = (Fintype.card G : ℝ) * β i)
    (hTotal : ∀ β ∈ typeBox θ ε, ∑ r : R, rowMargin (base (fun j => β j)) (row r) = (Fintype.card R : ℝ))
    (hSupport : ∀ β ∈ typeBox θ ε, ∀ i x, x ∉ (univ : Finset R).image row →
      P.balancedWeights (base (fun j => β j)) i x = 0)
    (hError : ∀ β ∈ typeBox θ ε, ∀ i, (∑ x,
      |P.correction (fun r => rowMargin (base (fun j => β j)) (row r) - 1)
        (fun c => columnMargin shift (base (fun j => β j)) (col c) - 1) i x|) ≤ (Fintype.card G : ℝ) * ε i)
    (hRowSame : ∀ β ∈ typeBox θ ε, ∀ γ ∈ typeBox θ ε, ∀ r,
      rowMargin (base (fun j => β j)) (row r) = rowMargin (base (fun j => γ j)) (row r))
    (hColumn : ∀ β ∈ typeBox θ ε, ∀ γ ∈ typeBox θ ε, ∀ c,
      |columnMargin shift (base (fun j => β j)) (col c) - columnMargin shift (base (fun j => γ j)) (col c)| ≤
        J * ∑ i, |β i - γ i|) :
    ∃ β ∈ typeBox θ ε, ∀ i, P.normalizedTypeMass (base (fun j => β j)) i = θ i := by
  apply exists_exact_type_vector θ ε (fun β => P.normalizedTypeMass (base β)) hRadius hK
  · intro β hβ
    exact (P.normalizedTypeMass_total _ hRow (hTotal β hβ) (hSupport β hβ)).trans hCenter.symm
  · intro β hβ i
    exact P.type_mass_error _ _ i (hMass β hβ i) (hError β hβ i)
  · intro β hβ γ hγ
    let e := J * ∑ j, |β j - γ j|
    have he : 0 ≤ e := mul_nonneg hJ (sum_nonneg (fun _ _ => abs_nonneg _))
    have hPoint (i : I) := P.normalized_type_response_bound _ _ _ _ μ i he
      (hMass β hβ i) (hMass γ hγ i) (hRowSame β hβ γ hγ) (hColumn β hβ γ hγ) (hLoad i)
    refine (sum_le_sum (fun i _ => hPoint i)).trans_eq ?_
    rw [← mul_sum, hμ, mul_one, hKH]
    dsimp [e]
    ring

end TypeTotals

end HarmoniousTrees.Compact
