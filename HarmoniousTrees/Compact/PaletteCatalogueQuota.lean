module

public import HarmoniousTrees.Compact.PaletteReserveGroups
public import HarmoniousTrees.Compact.PaletteScales

@[expose] public section

/-! Cycle the representatives and digit groups across a cube sized to the actual rounding bounds. -/

namespace HarmoniousTrees.Compact

open Finset CubeTransfers TradeWalk Filter

noncomputable def paletteCatalogueFactor (D : ℕ) : ℝ :=
  (10 + 24 * (D : ℝ)) * ((4 * (D : ℝ) + 1) * (8 * (D : ℝ) + 1))

theorem paletteCatalogueFactor_nonneg (D : ℕ) : 0 ≤ paletteCatalogueFactor D := by
  unfold paletteCatalogueFactor
  positivity

theorem eventually_palette_catalogue_factor :
    ∀ᶠ n : ℕ in atTop, ∀ H ≤ n, paletteCatalogueFactor paletteDimension *
      (paletteRadix n : ℝ) * ((Nat.log 2 H : ℝ) + 2) ≤ scale n ^ 2 / 64 :=
  eventually_palette_catalogue_cost _ (paletteCatalogueFactor_nonneg _)

private theorem catalogue_coefficient_le (r D H : ℕ) :
    (((6 + 8 * D + (4 + 16 * D) * (Nat.log 2 H + 1)) * r : ℕ) : ℝ) *
      ((4 * (D : ℝ) + 1) * (8 * (D : ℝ) + 1)) ≤
    paletteCatalogueFactor D * r * ((Nat.log 2 H : ℝ) + 2) := by
  let L : ℝ := Nat.log 2 H
  let d : ℝ := D
  have hL : 0 ≤ L := Nat.cast_nonneg _
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have h : 6 + 8 * d + (4 + 16 * d) * (L + 1) ≤ (10 + 24 * d) * (L + 2) := by
    nlinarith [mul_nonneg hd hL]
  unfold paletteCatalogueFactor
  push_cast
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg r))
    (by positivity : 0 ≤ (4 * d + 1) * (8 * d + 1))).trans_eq (by dsimp only [d,L]; ring)

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I] {n r D M : ℕ}
variable [NeZero n] [Nonempty (Fin D)] [Nonempty (Fin M)]

theorem exists_budgeted_palette_words (shift : I → ZMod n) (slot : Fin D × Fin M × Fin 4 ↪ I)
    (hr : 0 < r)
    (hStep : ∀ (j : Fin D) (k : Fin M),
      (shift (slot (j,k,1)) - shift (slot (j,k,0))) + (shift (slot (j,k,3)) - shift (slot (j,k,2))) =
        ((r ^ j.val : ℕ) : ZMod n))
    {w : ℝ} (hw : 2 ≤ w) (q : I → ℕ) (hQ : ∀ i, w ^ 64 ≤ (q i : ℝ))
    (hSum : ∑ i, q i ≤ n)
    (hPath : ∀ i, (n : ℝ) * (palettePathTypeLaw slot).weight i / (16 * w) ≤ q i)
    (hCost : ∀ H ≤ n, paletteCatalogueFactor D * (r : ℝ) * ((Nat.log 2 H : ℝ) + 2) ≤ w ^ 2 / 64) :
    ∃ (dim : ℕ) (mark : Cube dim → Option I) (fallback : I)
      (representative : Cube dim → I) (choose : Cube dim → Fin M),
      (∀ i, (univ.filter fun x => mark x = some i).card = ⌊(q i : ℝ) / w ^ 24⌋₊) ∧
      ∀ i, ((∑ tok : PaletteTradeToken r D mark, wordOccurrences
        (paletteTokenWord shift mark fallback representative (paletteReserveDigitGroups shift slot hStep choose) tok)
          i : ℕ) : ℝ) ≤ (q i : ℝ) / w ^ 21 := by
  classical
  have hw₀ : 0 < w := by linarith
  have hw₁ : 1 ≤ w := by linarith
  let demand (i : I) := ⌊(q i : ℝ) / w ^ 24⌋₊
  let H := ∑ i, demand i
  let dim : ℕ := Nat.log 2 H + 1
  obtain ⟨fallback⟩ := (inferInstance : Nonempty I)
  have hH : 0 < ∑ i, demand i := by
    refine lt_of_lt_of_le (show 0 < demand fallback from ?_)
      (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ fallback))
    apply Nat.floor_pos.mpr
    rw [le_div_iff₀ (pow_pos hw₀ _), one_mul]
    exact (pow_le_pow_right₀ hw₁ (by decide : 24 ≤ 64)).trans (hQ _)
  have hMass : (H : ℝ) ≤ (n : ℝ) / w ^ 24 := by
    rw [show H = ∑ i, demand i from rfl, Nat.cast_sum]
    exact total_reserved_discrepancies_le q hw₀ (by exact_mod_cast hSum)
  have hHn : H ≤ n := by
    exact_mod_cast hMass.trans (div_le_self (Nat.cast_nonneg _) (one_le_pow₀ hw₁))
  obtain ⟨mark, hCube, hMark⟩ := exists_palette_marking demand hH
  have hM : 0 < M := by simpa using Fintype.card_pos (α := Fin M)
  obtain ⟨choose,hChoose⟩ := @exists_cyclic_group_assignment (Cube dim) (cubeFintype dim) M hM
  obtain ⟨j₀⟩ := (inferInstance : Nonempty (Fin D))
  let representative (x : Cube dim) := slot (j₀, choose x, 0)
  let group := paletteReserveDigitGroups shift slot hStep choose
  refine ⟨dim, mark, fallback, representative, choose, hMark, fun i => ?_⟩
  have hμ := (palettePathTypeLaw slot).nonnegative i
  have hCost₀ := paletteCatalogueFactor_nonneg D
  refine palette_catalogue_within_quota hw hμ (Nat.cast_nonneg H) hMass (hPath i) (hQ i)
    (by positivity) (hCost H hHn) ?_
  let a := (6 + 8 * D + (4 + 16 * D) * dim) * r
  have hRaw := palette_catalogue_load_le shift hr mark fallback representative group i
  dsimp only at hRaw
  rw [hMark] at hRaw
  refine (Nat.cast_le.mpr hRaw : (_ : ℝ) ≤ _).trans ?_
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_sum]
  refine add_le_add (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity : 0 ≤ (q i : ℝ) / w ^ 24)) (by norm_num)) ?_
  have hGroup := palette_reserve_group_load_le shift slot hStep j₀ choose (H := H) hCube hChoose i
  refine (mul_le_mul_of_nonneg_left hGroup (Nat.cast_nonneg a)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (catalogue_coefficient_le r D H) (by positivity)

end HarmoniousTrees.Compact
