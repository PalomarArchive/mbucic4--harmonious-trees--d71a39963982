module

public import HarmoniousTrees.Compact.PaletteSampleLoad
public import HarmoniousTrees.Compact.PaletteBudgets

@[expose] public section

/-! Uniformly sample the actual path types and the disjoint digit groups. -/

namespace HarmoniousTrees.Compact

open Finset DenseExact CycleTrades

variable {I : Type*} [Fintype I] [DecidableEq I] {n D M : ℕ} [NeZero n]

noncomputable def palettePathTypeLaw [Nonempty (Fin D)] [Nonempty (Fin M)]
    (slot : Fin D × Fin M × Fin 4 ↪ I) : FiniteLaw I :=
  (FiniteLaw.uniform (Fin D × Fin M × Fin 4)).map slot

theorem palettePathTypeLaw_weight [Nonempty (Fin D)] [Nonempty (Fin M)]
    (slot : Fin D × Fin M × Fin 4 ↪ I) (i : I) :
    (palettePathTypeLaw slot).weight i = if i ∈ Set.range slot then 1 / (4 * (D : ℝ) * M) else 0 := by
  classical
  rw [← FiniteLaw.probability_atom, palettePathTypeLaw, FiniteLaw.probability_map]
  by_cases hi : i ∈ Set.range slot
  · obtain ⟨s, rfl⟩ := hi
    have he (t : Fin D × Fin M × Fin 4) : slot t = slot s ↔ t = s := slot.injective.eq_iff
    simp_rw [he, FiniteLaw.probability_atom]
    simp only [Set.mem_range_self, ite_true, FiniteLaw.uniform, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul,
      Nat.cast_ofNat, one_div]
    ring_nf
  · rw [ite_eq_right hi]
    unfold FiniteLaw.probability
    exact sum_eq_zero (fun s _ => ite_eq_right (fun h => hi ⟨s, h⟩))

def paletteDigitGroups (shift : I → ZMod n) (r : ℕ) (slot : Fin D × Fin M × Fin 4 ↪ I)
    (hStep : ∀ (j : Fin D) (k : Fin M),
      (shift (slot (j, k, 1)) - shift (slot (j, k, 0))) + (shift (slot (j, k, 3)) - shift (slot (j, k, 2))) =
        ((r ^ j.val : ℕ) : ZMod n))
    (draw : Fin D → Fin M) (j : Fin D) : DigitPathGroup shift ((r ^ j.val : ℕ) : ZMod n) where
  x := slot (j, draw j, 0)
  y := slot (j, draw j, 1)
  z := slot (j, draw j, 2)
  w := slot (j, draw j, 3)
  represents := hStep j (draw j)

omit [Fintype I] [DecidableEq I] [NeZero n] in
theorem paletteDigitGroups_word_types (shift : I → ZMod n) (r : ℕ) (slot : Fin D × Fin M × Fin 4 ↪ I)
    (hStep : ∀ (j : Fin D) (k : Fin M),
      (shift (slot (j, k, 1)) - shift (slot (j, k, 0))) + (shift (slot (j, k, 3)) - shift (slot (j, k, 2))) =
        ((r ^ j.val : ℕ) : ZMod n))
    (draw : Fin D → Fin M) (j : Fin D) (forward : Bool) :
    ((realisedWord shift (paletteDigitGroups shift r slot hStep draw j).word
      (sideVertex forward 0)).map traversalType) =
      [slot (j, draw j, 1), slot (j, draw j, 0), slot (j, draw j, 3), slot (j, draw j, 2)] := by
  cases forward <;> rfl

theorem paletteDigitGroups_expected_count_le [Nonempty (Fin D)] [Nonempty (Fin M)]
    (shift : I → ZMod n) (r : ℕ) (slot : Fin D × Fin M × Fin 4 ↪ I)
    (hStep : ∀ (j : Fin D) (k : Fin M),
      (shift (slot (j, k, 1)) - shift (slot (j, k, 0))) + (shift (slot (j, k, 3)) - shift (slot (j, k, 2))) =
        ((r ^ j.val : ℕ) : ZMod n))
    (forward : Bool) (i : I) :
    let groups := FiniteLaw.product (fun _ : Fin D => FiniteLaw.uniform (Fin M))
    groups.expect (fun draw => ∑ j : Fin D,
      (((realisedWord shift (paletteDigitGroups shift r slot hStep draw j).word (sideVertex forward 0)).map traversalType).count i : ℝ)) ≤
      16 * (D : ℝ) ^ 2 * (palettePathTypeLaw slot).weight i := by
  classical
  intro groups
  simp_rw [paletteDigitGroups_word_types]
  let count (j : Fin D) (k : Fin M) : ℝ :=
    ([slot (j, k, 1), slot (j, k, 0), slot (j, k, 3), slot (j, k, 2)].count i : ℝ)
  change (groups.expect (fun draw => ∑ j, count j (draw j))) ≤ _
  rw [palettePathTypeLaw_weight]
  have hM : 0 < M := by simpa using Fintype.card_pos (α := Fin M)
  have hD : 0 < D := by simpa using Fintype.card_pos (α := Fin D)
  by_cases hi : i ∈ Set.range slot
  · rw [ite_eq_left hi]
    have h := product_group_count_le hM slot count i (show (0 : ℝ) ≤ 4 by norm_num)
      (fun j k => by
        have hLen := List.count_le_length (a := i)
          (l := [slot (j, k, 1), slot (j, k, 0), slot (j, k, 3), slot (j, k, 2)])
        norm_num at hLen
        dsimp only [count]
        exact_mod_cast hLen)
      (fun j k hm => by simp [count, hm])
    refine h.trans_eq ?_
    have hDpos : (D : ℝ) ≠ 0 := (Nat.cast_pos.mpr hD).ne'
    have hMpos : (M : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM).ne'
    field_simp [hDpos, hMpos]
    ring
  · have hZero (j : Fin D) (k : Fin M) : count j k = 0 := by
      have hp (s : Fin 4) : slot (j, k, s) ≠ i := fun hs => hi ⟨_, hs⟩
      simp [count, hp]
    simp only [hZero, sum_const_zero, FiniteLaw.expect_const, hi, ite_false, mul_zero, le_refl]

theorem palettePathTypeLaw_quota_lower [Nonempty (Fin D)] [Nonempty (Fin M)]
    (slot : Fin D × Fin M × Fin 4 ↪ I) (q : I → ℕ) {p N w : ℝ}
    (hw : 0 < w) (hCount : p ≤ 16 * (4 * (D : ℝ) * M))
    (hQuota : ∀ j k s, N / w ≤ p * q (slot (j, k, s))) (i : I) :
    N * (palettePathTypeLaw slot).weight i / (16 * w) ≤ q i := by
  classical
  rw [palettePathTypeLaw_weight]
  by_cases hi : i ∈ Set.range slot
  · obtain ⟨⟨j, k, s⟩, rfl⟩ := hi
    rw [ite_eq_left (Set.mem_range_self (j, k, s))]
    have hD : (0 : ℝ) < D := Nat.cast_pos.mpr (by simpa using Fintype.card_pos (α := Fin D))
    have hM : (0 : ℝ) < M := Nat.cast_pos.mpr (by simpa using Fintype.card_pos (α := Fin M))
    exact path_type_quota_lower hw (by positivity) hCount (hQuota j k s) (Nat.cast_nonneg _)
  · simp only [hi, ite_false, mul_zero, zero_div]
    exact Nat.cast_nonneg _

theorem weighted_palette_draw_load_of_groups [Nonempty (Fin D)] [Nonempty (Fin M)]
    (shift : I → ZMod n) {r : ℕ} (hr : 0 < r) (slot : Fin D × Fin M × Fin 4 ↪ I)
    (hStep : ∀ (j : Fin D) (k : Fin M),
      (shift (slot (j, k, 1)) - shift (slot (j, k, 0))) + (shift (slot (j, k, 3)) - shift (slot (j, k, 2))) =
        ((r ^ j.val : ℕ) : ZMod n))
    (forward : Bool) (i : I) (target : ZMod n) (mass : ZMod n → ℝ) (hMass : ∀ x, 0 ≤ mass x)
    {H : ℝ} (hH : 0 ≤ H)
    (hSegment : ∀ j : Fin D, ∀ v, ∑ x ∈ shiftSegment r v ((r ^ j.val : ℕ) : ZMod n), mass x ≤ H) :
    let initial := palettePathTypeLaw slot
    let groups := FiniteLaw.product (fun _ : Fin D => FiniteLaw.uniform (Fin M))
    (paletteDrawLaw initial groups).expect (fun p => ∑ x, mass x * pathLoad
      (realisedWord shift (paletteDrawWord shift r D (paletteDigitGroups shift r slot hStep) p)
        (sideVertex forward x)) i target) ≤ (2 + 16 * (D : ℝ) ^ 2) * H * initial.weight i := by
  intro initial groups
  have hD : 0 < D := by simpa using Fintype.card_pos (α := Fin D)
  refine (weighted_palette_draw_load_le shift hr hD initial groups (paletteDigitGroups shift r slot hStep)
    forward i target mass hMass H hSegment).trans ?_
  refine (mul_le_mul_of_nonneg_right (add_le_add le_rfl
    (paletteDigitGroups_expected_count_le shift r slot hStep forward i)) hH).trans_eq ?_
  change (2 * initial.weight i + 16 * (D : ℝ) ^ 2 * initial.weight i) * H = _
  ring

end HarmoniousTrees.Compact
