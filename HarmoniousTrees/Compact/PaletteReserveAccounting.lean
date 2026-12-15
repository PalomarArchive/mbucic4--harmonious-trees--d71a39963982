module

public import HarmoniousTrees.Compact.PalettePlacedCycles
public import HarmoniousTrees.Compact.PaletteMatchAssembly
public import HarmoniousTrees.Compact.PaletteBudgets
public import HarmoniousTrees.Compact.PaletteScaleArithmetic

@[expose] public section

/-! Translate the reserve on both sides, accounting for the exact number of deleted sites. -/

namespace HarmoniousTrees.Compact

open Finset CycleTrades TradePlacement

variable {G I : Type*} [AddCommGroup G] [DecidableEq G] {N : ℕ}

def reserveCycleShapes (cycles : Fin N → List (Edge I G)) (k : ℕ) (side : Bool) : Finset G :=
  if h : k < N then cycleReserveShape (cycles ⟨k,h⟩) side else ∅

def placedPaletteCycles (cycles : Fin N → List (Edge I G)) (history : Fin N → G)
    (j : Fin N) : List (Edge I G) :=
  (cycles j).map (edgeTranslation (history j))

def placedPaletteEntries (cycles : Fin N → List (Edge I G)) (history : Fin N → G) :
    List (PaletteEntry I G) :=
  paletteSwitch [] (List.finRange N) (placedPaletteCycles cycles history) (fun _ => false)

theorem reserveCycleShapes_at (cycles : Fin N → List (Edge I G)) (j : Fin N) :
    reserveCycleShapes cycles j.val = cycleReserveShape (cycles j) := by
  funext side
  simp only [reserveCycleShapes, dite_eq_left j.isLt]

theorem reserveCycleShapes_card (cycles : Fin N → List (Edge I G)) (history : Fin N → G)
    (hTrade : ∀ j, MatchingTrade (placedPaletteCycles cycles history j)) (side : Bool) :
    (∑ i ∈ range N, (reserveCycleShapes cycles i side).card) =
      (placedPaletteEntries cycles history).length := by
  classical
  let placed := placedPaletteCycles cycles history
  have hCount (j : Fin N) : (reserveCycleShapes cycles j.val side).card =
      (tradeEntries false (placed j)).length := by
    rw [reserveCycleShapes_at, ← card_translated _ (history j), ← cycleReserveShape_translate]
    have hN : ((tradeEntries false (placed j)).map (paletteEntrySite side)).Nodup := by
      cases side
      · change ((tradeEntries false (placed j)).map PaletteEntry.row).Nodup
        simpa only [rows_tradeEntries, Bool.false_eq_true, ite_false] using (hTrade j).negativeRows_nodup
      · change ((tradeEntries false (placed j)).map PaletteEntry.colour).Nodup
        simpa only [colours_tradeEntries, Bool.false_eq_true, ite_false] using (hTrade j).negativeColumns_nodup
    exact (List.toFinset_card_of_nodup hN).trans (List.length_map _)
  change _ = ((List.finRange N).flatMap (fun j => tradeEntries false (placed j))).length
  rw [List.length_flatMap, ← List.ofFn_id, List.map_ofFn, List.sum_ofFn, ← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl (fun j _ => hCount j)

theorem reserveCycleShapes_sites (cycles : Fin N → List (Edge I G)) (history : Fin N → G)
    (initial : Bool → Finset G) (side : Bool) :
    ((placedPaletteEntries cycles history).map (paletteEntrySite side)).toFinset ⊆
      reserveSites initial (reserveCycleShapes cycles) N history side := by
  intro x hx
  change x ∈ (((List.finRange N).flatMap (fun j => tradeEntries false
    (placedPaletteCycles cycles history j))).map (paletteEntrySite side)).toFinset at hx
  rw [List.map_flatMap, List.mem_toFinset, List.mem_flatMap] at hx
  obtain ⟨j,_,hj⟩ := hx
  apply translated_subset_reserveSites initial (reserveCycleShapes cycles) history side j
  rw [reserveCycleShapes_at, ← cycleReserveShape_translate]
  exact List.mem_toFinset.mpr hj

theorem reserveCycleShapes_size_le (cycles : Fin N → List (Edge I G)) {L : ℕ}
    (hL : ∀ j, (cycles j).length ≤ L) (k : ℕ) (side : Bool) :
    (reserveCycleShapes cycles k side).card ≤ L := by
  by_cases h : k < N
  · let j : Fin N := ⟨k,h⟩
    rw [show k = j.val from rfl, reserveCycleShapes_at, cycleReserveShape]
    refine (List.toFinset_card_le _).trans ?_
    rw [List.length_map]
    exact (List.length_filterMap_le negativeEntry (cycles j)).trans (hL j)
  · simp [reserveCycleShapes,h]

theorem palette_reserve_length_le [Fintype I] [DecidableEq I] (entries : List (PaletteEntry I G))
    (q : I → ℕ) {n : ℕ} {w : ℝ} (hw : 0 < w) (hSum : ∑ i, q i ≤ n)
    (ht : ∀ i, (entryCount entries i : ℝ) ≤ (q i : ℝ) / w ^ 21) :
    (entries.length : ℝ) ≤ (n : ℝ) / w ^ 21 := by
  rw [← sum_palette_entry_counts, Nat.cast_sum]
  refine (sum_le_sum (fun i _ => ht i)).trans ?_
  rw [← sum_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hSum) (by positivity)

theorem palette_reserve_space {n b t r L : ℕ} {w : ℝ} (hw : 3 ≤ w)
    (hB : (b : ℝ) ≤ 2 * (n : ℝ) / w ^ 36)
    (hT : (t : ℝ) ≤ (n : ℝ) / w ^ 21) (hR : (r : ℝ) ≤ 2 * w) (hLarge : 8 * (L : ℝ) ≤ w) :
    ((b + t : ℕ) : ℝ) ≤ (n : ℝ) / w ^ 20 ∧ 2 * (Fintype.card Bool * (L * r * (b + t))) ≤ n := by
  have hM : ((b + t : ℕ) : ℝ) ≤ (n : ℝ) / w ^ 20 := by
    rw [Nat.cast_add]
    exact palette_total_deleted_le hw (Nat.cast_nonneg n) hB hT
  have hSpace := palette_trade_translation_budget (by linarith : 1 ≤ w) (Nat.cast_nonneg n)
    (Nat.cast_nonneg (b+t)) (Nat.cast_nonneg L) (Nat.cast_nonneg (L*r)) hR
    (Nat.cast_mul L r).le hM hLarge
  have h : 4 * (L * r) * (b + t) ≤ n := by exact_mod_cast hSpace
  refine ⟨hM, ?_⟩
  rw [Fintype.card_bool]
  exact le_trans (le_of_eq (by ring)) h

end HarmoniousTrees.Compact
