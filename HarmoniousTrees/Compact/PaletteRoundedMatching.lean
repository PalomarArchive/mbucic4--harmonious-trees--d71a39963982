module

public import HarmoniousTrees.Compact.TypedMatrix
public import HarmoniousTrees.Compact.PaletteRounding

@[expose] public section

/-! Rounding the compact palette's weighted live matching within the reserve budget. -/

namespace HarmoniousTrees.Compact

open Finset

set_option maxRecDepth 8192

variable {G I V : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
variable [Fintype I] [DecidableEq I] [Nonempty I] [Fintype V] [DecidableEq V]
variable {shift : I → G} {row col : V → G}
variable {Sample : Sum V V → Type*} [∀ z, Fintype (Sample z)]

theorem MarginPathFamily.round_compact_palette (P : MarginPathFamily shift row col Sample)
    (hShift : Function.Injective shift) (hRow : Function.Injective row) (hCol : Function.Injective col)
    (W : I → G → ℝ) (μ : I → ℝ) (q t : I → ℕ) (hμ : ∀ i, 0 ≤ μ i)
    (hRows : ∀ x, rowMargin W (row x) = 1) (hCols : ∀ y, columnMargin shift W (col y) = 1)
    (hType : ∀ i, ∑ x, W i x = (q i : ℝ) - t i) (ht : ∀ i, t i ≤ q i)
    (hN : 2 ≤ Fintype.card V) {w : ℝ} (hw : 64 ≤ w) (hQ : ∀ i, w ^ 64 ≤ (q i : ℝ))
    (hLogN : Real.log (Fintype.card V) ≤ w) (hLogI : Real.log (8 * (Fintype.card I : ℝ)) ≤ w)
    {L : ℕ} (hLpos : 1 ≤ L) (hL : (L : ℝ) ≤ w ^ 2)
    (hLength : ∀ r p, (P.path (.inl r) p).length ≤ L)
    (hUniform : ∀ x, P.rowMass x = (∑ s : V, if row s = x then 1 else 0) / (Fintype.card V : ℝ))
    (hPath : ∀ z p e, e ∈ P.path z p → isLiveEdge (univ.image row) (univ.image col) e)
    (hSupport : ∀ i x, x ∉ liveShiftRows (univ.image row) (univ.image col) (shift i) → W i x = 0)
    (hReserve : ∀ i x, x ∈ liveShiftRows (univ.image row) (univ.image col) (shift i) → μ i / (64 * w) ≤ W i x)
    (hLoad : ∀ i x, (∑ r : V, P.meanLoad (.inl r) i x) ≤ w ^ 2 * μ i) :
    ∃ (M : Equiv.Perm V) (type : V → I), (∀ x, row x + shift (type x) = col (M x)) ∧
      ∀ i, |Discrepancy.classCount (fun x _ => type x) (Equiv.refl V) i - ((q i : ℝ) - t i)| ≤
        (⌊(q i : ℝ) / w ^ 24⌋₊ : ℝ) := by
  classical
  let K := 64 * w ^ 3
  have hwPos : 0 < w := by linarith
  have hKpos : 0 < K := by dsimp [K]; positivity
  have hD : 1 ≤ (L : ℝ) * K := by
    have hK : 1 ≤ K := by
      have hw3 : 1 ≤ w ^ 3 := one_le_pow₀ (show 1 ≤ w by linarith)
      dsimp [K]
      linarith
    exact (one_mul (1 : ℝ)).symm.le.trans (mul_le_mul (by exact_mod_cast hLpos) hK zero_le_one (Nat.cast_nonneg L))
  have hNonneg (i : I) (x : G) : 0 ≤ W i x := by
    by_cases hx : x ∈ liveShiftRows (univ.image row) (univ.image col) (shift i)
    · exact (div_nonneg (hμ i) (by positivity)).trans (hReserve i x hx)
    · rw [hSupport i x hx]
  have hCap (i : I) (x : G) : (∑ r : V, P.meanLoad (.inl r) i x) ≤ K * W i x := by
    by_cases hx : x ∈ liveShiftRows (univ.image row) (univ.image col) (shift i)
    · have hμW := (div_le_iff₀ (show 0 < 64 * w by positivity)).mp (hReserve i x hx)
      refine (hLoad i x).trans ((mul_le_mul_of_nonneg_left hμW (by positivity : 0 ≤ w ^ 2)).trans_eq ?_)
      dsimp [K]
      ring
    · simp only [P.meanLoad_zero_off_live _ _ hPath _ hx, sum_const_zero, hSupport i x hx, mul_zero, le_refl]
  obtain ⟨M, type, hValid, hCounts⟩ := P.round_typed_weights hShift hRow hCol hSupport hNonneg hRows hCols
    (fun i => (q i : ℝ) - t i) hType hN hD hLength hCap hUniform
  refine ⟨M, type, hValid, ?_⟩
  have hUpper : (L : ℝ) * K ≤ w ^ 6 := by
    calc
      _ ≤ w ^ 2 * K := mul_le_mul_of_nonneg_right hL hKpos.le
      _ = 64 * w ^ 5 := by dsimp [K]; ring
      _ ≤ _ := by rw [show w ^ 6 = w * w ^ 5 from pow_succ' w 5]; gcongr
  have hDpos : 0 < (L : ℝ) * K := zero_lt_one.trans_le hD
  have hGap : (w ^ 6)⁻¹ ≤ 1 / ((L : ℝ) * K) := by
    simpa only [one_div] using inv_anti₀ hDpos hUpper
  have hR := palette_rounding_length_le (by omega : 1 ≤ Fintype.card V) (by linarith : 16 ≤ w) hGap hLogN
  have hLog : 0 ≤ Real.log (8 * (Fintype.card I : ℝ)) := by
    apply Real.log_nonneg
    have hTypes : (1 : ℝ) ≤ Fintype.card I := by exact_mod_cast Fintype.card_pos (α := I)
    linarith
  intro i
  have hMass : 0 ≤ (q i : ℝ) - t i := sub_nonneg.mpr (by exact_mod_cast ht i)
  have hMassUpper : (q i : ℝ) - t i ≤ q i := sub_le_self _ (Nat.cast_nonneg _)
  exact (hCounts i).trans (palette_rounding_error_le (by linarith : 6 ≤ w) hR hMass hMassUpper (hQ i) hLog hLogI)

end HarmoniousTrees.Compact
