module

public import HarmoniousTrees.Compact.PaletteCatalogueLoad
public import HarmoniousTrees.Compact.PaletteGroupModel

@[expose] public section

/-! Cycle through the physical four-parent groups when supplying the reserve catalogue. -/

namespace HarmoniousTrees.Compact

open Finset CubeTransfers TradeWalk

variable {I : Type*} [Fintype I] [DecidableEq I] {n r D M dim : ℕ}
variable [NeZero n] [Nonempty (Fin D)] [Nonempty (Fin M)]

def paletteReserveDigitGroups (shift : I → ZMod n) (slot : Fin D × Fin M × Fin 4 ↪ I)
    (hStep : ∀ (j : Fin D) (k : Fin M),
      (shift (slot (j, k, 1)) - shift (slot (j, k, 0))) + (shift (slot (j, k, 3)) - shift (slot (j, k, 2))) =
        ((r ^ j.val : ℕ) : ZMod n))
    (choose : Cube dim → Fin M) (x : Cube dim) (j : Fin D) :
    DigitPathGroup shift ((r ^ j.val) • (1 : ZMod n)) where
  x := slot (j, choose x, 0)
  y := slot (j, choose x, 1)
  z := slot (j, choose x, 2)
  w := slot (j, choose x, 3)
  represents := by simpa only [nsmul_eq_mul, mul_one] using hStep j (choose x)

theorem palette_reserve_group_load_le (shift : I → ZMod n) (slot : Fin D × Fin M × Fin 4 ↪ I)
    (hStep : ∀ (j : Fin D) (k : Fin M),
      (shift (slot (j, k, 1)) - shift (slot (j, k, 0))) + (shift (slot (j, k, 3)) - shift (slot (j, k, 2))) =
        ((r ^ j.val : ℕ) : ZMod n))
    (j₀ : Fin D) (choose : Cube dim → Fin M) {H : ℕ}
    (hCube : Fintype.card (Cube dim) ≤ 2 * H)
    (hChoose : ∀ k, Nat.card {x // choose x = k} ≤ Fintype.card (Cube dim) / M + 1)
    (i : I) :
    let group := paletteReserveDigitGroups shift slot hStep choose
    let representative x := slot (j₀, choose x, 0)
    (∑ x : Cube dim, (((if representative x = i then 1 else 0) +
      ∑ j : Fin D, wordOccurrences (group x j).word i : ℕ) : ℝ)) ≤
      (4 * (D : ℝ) + 1) * (8 * (D : ℝ) + 1) * ((H : ℝ) * (palettePathTypeLaw slot).weight i + 1) := by
  classical
  intro group representative
  let count (x : Cube dim) : ℕ :=
    (if representative x = i then 1 else 0) + ∑ j : Fin D, wordOccurrences (group x j).word i
  have hEach (x : Cube dim) : count x ≤ 4 * D + 1 := by
    have hSum : (∑ j : Fin D, wordOccurrences (group x j).word i) ≤ 4 * D := by
      exact (sum_le_sum (fun j (_ : j ∈ (univ : Finset (Fin D))) =>
        digitPathGroup_occurrences_le (group x j) i)).trans_eq (by simp [nsmul_eq_mul, Nat.mul_comm])
    have hRep : (if representative x = i then 1 else 0) ≤ 1 := by split_ifs <;> omega
    dsimp only [count]
    omega
  have hNone (x : Cube dim) (h : ∀ j s, slot (j, choose x, s) ≠ i) : count x = 0 := by
    have hGroup (j : Fin D) : wordOccurrences (group x j).word i = 0 :=
      digitPathGroup_occurrences_eq_zero (group x j) i (h j 0) (h j 1) (h j 2) (h j 3)
    simp only [count, representative, h j₀ 0, ite_false, hGroup, sum_const_zero, add_zero]
  change (∑ x : Cube dim, (count x : ℝ)) ≤ _
  rw [palettePathTypeLaw_weight]
  by_cases hi : i ∈ Set.range slot
  · rw [ite_eq_left hi]
    obtain ⟨t, ht⟩ := hi
    let S := (univ : Finset (Cube dim)).filter fun x => choose x = t.2.1
    have hCount (x : Cube dim) (hx : x ∉ S) : count x = 0 := by
      apply hNone x
      intro j s he
      have hKey : choose x = t.2.1 := congrArg (fun y : Fin D × Fin M × Fin 4 => y.2.1)
        (slot.injective (he.trans ht.symm))
      exact hx (mem_filter.mpr ⟨mem_univ _, hKey⟩)
    have hCard : S.card ≤ Fintype.card (Cube dim) / M + 1 := by
      let e : S ≃ {x // choose x = t.2.1} := Equiv.subtypeEquivRight (fun x => by simp [S])
      have hEq := Nat.card_congr e
      rw [Nat.card_eq_fintype_card (α := ↥S), Fintype.card_coe] at hEq
      rw [hEq]
      exact hChoose t.2.1
    have hM : (0 : ℝ) < M := Nat.cast_pos.mpr (by simpa using Fintype.card_pos (α := Fin M))
    have hD : (0 : ℝ) < D := Nat.cast_pos.mpr (by simpa using Fintype.card_pos (α := Fin D))
    have hDiv : ((Fintype.card (Cube dim) / M : ℕ) : ℝ) ≤ 2 * H / M := by
      apply (le_div_iff₀ hM).mpr
      exact_mod_cast (Nat.div_mul_le_self (Fintype.card (Cube dim)) M).trans hCube
    have hRealCard : (S.card : ℝ) ≤ 2 * H / M + 1 := by
      have h := (show (S.card : ℝ) ≤ ((Fintype.card (Cube dim) / M : ℕ) : ℝ) + 1 by exact_mod_cast hCard)
      linarith
    calc
      _ = ∑ x ∈ S, (count x : ℝ) := (sum_subset (subset_univ S) (fun x _ hx => by simp [hCount x hx])).symm
      _ ≤ ∑ _x ∈ S, (4 * (D : ℝ) + 1) := sum_le_sum (fun x _ => by exact_mod_cast hEach x)
      _ = (S.card : ℝ) * (4 * (D : ℝ) + 1) := by simp [nsmul_eq_mul]; ring
      _ ≤ (2 * H / M + 1) * (4 * (D : ℝ) + 1) := mul_le_mul_of_nonneg_right hRealCard (by positivity)
      _ ≤ _ := by
        have he : 2 * (H : ℝ) / M + 1 =
            8 * (D : ℝ) * ((H : ℝ) * (1 / (4 * (D : ℝ) * M))) + 1 := by
          field_simp <;> ring
        have hCost : 2 * (H : ℝ) / M + 1 ≤
            (8 * (D : ℝ) + 1) * ((H : ℝ) * (1 / (4 * (D : ℝ) * M)) + 1) := by
          rw [he]
          nlinarith [show 0 ≤ (H : ℝ) * (1 / (4 * (D : ℝ) * M)) by positivity]
        refine (mul_le_mul_of_nonneg_right hCost (show 0 ≤ 4 * (D : ℝ) + 1 by positivity)).trans_eq ?_
        ring
  · simp only [hi, ite_false, mul_zero, zero_add]
    have hZero (x : Cube dim) : count x = 0 :=
      hNone x (fun j s hs => hi ⟨(j, choose x, s), hs⟩)
    simp only [hZero, Nat.cast_zero, sum_const_zero]
    positivity

end HarmoniousTrees.Compact
