module

public import HarmoniousTrees.Compact.PaletteRelationTable
public import HarmoniousTrees.Compact.PaletteTradeChanges

@[expose] public section

/-! Realise the catalogue rows by closed words in the available shifts. -/

namespace HarmoniousTrees.Compact

open Finset CubeTransfers DigitTrades TradeWalk CompactDense

variable {I : Type*} {n r D dim : ℕ} [NeZero n] [DecidableEq I]

def paletteRelationWord (shift : I → ZMod n)
    (input representative : Cube dim → I)
    (group : ∀ x : Cube dim, ∀ j : Fin D, DigitPathGroup shift ((r ^ j.val) • (1 : ZMod n))) :
    PaletteRelationRow dim D → List (I × I)
  | .inl x => paletteUnitTrade shift r D (group x) (group x) (input x) (representative x)
  | .inr (.inl x) => batchedDigitWord shift 1 r D n (group x)
  | .inr (.inr (.inl (j, x))) =>
      if hj : j.val + 1 < D then
        (group x j).batchedWord r ++ negateWord (group x ⟨j.val + 1, hj⟩).word
      else []
  | .inr (.inr (.inr (.inl (_, e)))) =>
      paletteUnitTrade shift r D (group e.val.2) (group e.val.1) (representative e.val.2) (representative e.val.1)
  | .inr (.inr (.inr (.inr (j, e)))) =>
      (group e.val.2 j).word ++ negateWord (group e.val.1 j).word

theorem paletteRelationWord_closed (shift : I → ZMod n) (hBase : n < r ^ D)
    (input representative : Cube dim → I)
    (group : ∀ x : Cube dim, ∀ j : Fin D, DigitPathGroup shift ((r ^ j.val) • (1 : ZMod n)))
    (row : PaletteRelationRow dim D) :
    shiftSum shift (paletteRelationWord shift input representative group row) = 0 := by
  rcases row with x | x | ⟨j, x⟩ | ⟨_, e⟩ | ⟨j, e⟩
  · exact paletteUnitTrade_closed shift hBase.le _ _ _ _
  · exact paletteModulusTrade_closed shift hBase _
  · by_cases h : j.val + 1 < D
    · simpa only [paletteRelationWord, dite_eq_left h] using paletteCarryTrade_closed shift (group x) j h
    · simp [paletteRelationWord, h, shiftSum]
  · exact paletteUnitTrade_closed shift hBase.le _ _ _ _
  · exact paletteDigitExchange_closed shift _ _

theorem paletteRelationWord_change (shift : I → ZMod n)
    (input representative : Cube dim → I)
    (group : ∀ x : Cube dim, ∀ j : Fin D, DigitPathGroup shift ((r ^ j.val) • (1 : ZMod n)))
    (active : Cube dim → Bool) (row : PaletteRelationRow dim D) (hRow : 0 < paletteRelationCapacity r active row)
    (i : I) :
    let coords x := paletteCoordinateChange shift (group x) (representative x) i
    let digits (j : ℕ) x := if h : j < D then paletteDigitChange shift (group x) ⟨j, h⟩ i else 0
    TradeWalk.change (paletteRelationWord shift input representative group row) i =
      paletteRelationValue r (shift ∘ input) (fun x => typeUnit (input x) i) coords digits row := by
  intro coords digits
  rcases row with x | x | ⟨j, x⟩ | ⟨_, e⟩ | ⟨j, e⟩
  · simpa only [paletteRelationWord, paletteRelationValue, Function.comp_apply, digits, coords, dite_eq_left,
      Fin.isLt, Fin.eta] using paletteInputTrade_change shift (group x) (input x) (representative x) i
  · simpa only [paletteRelationWord, paletteRelationValue, digits, dite_eq_left, Fin.isLt, Fin.eta,
      paletteDigitChange] using batchedDigitWord_change shift 1 r D n (group x) i
  · have h : j.val + 1 < D := by
      by_contra hn
      simp [paletteRelationCapacity, hn] at hRow
    simpa only [paletteRelationWord, paletteRelationValue, dite_eq_left h, digits, dite_eq_left j.isLt,
      Fin.eta] using paletteCarryTrade_change shift (group x) j h i
  · exact paletteUnitTrade_change shift _ _ _ _ i
  · simpa only [paletteRelationWord, paletteRelationValue, digits, dite_eq_left j.isLt, Fin.eta,
      paletteDigitChange] using paletteDigitExchange_change (group e.val.2 j) (group e.val.1 j) i

def signedPaletteRelationWord (shift : I → ZMod n) (input representative : Cube dim → I)
    (group : ∀ x : Cube dim, ∀ j : Fin D, DigitPathGroup shift ((r ^ j.val) • (1 : ZMod n)))
    (row : PaletteRelationRow dim D) (sign : Bool) : List (I × I) :=
  if sign then paletteRelationWord shift input representative group row
  else negateWord (paletteRelationWord shift input representative group row)

theorem signedPaletteRelationWord_closed (shift : I → ZMod n) (hBase : n < r ^ D)
    (input representative : Cube dim → I)
    (group : ∀ x : Cube dim, ∀ j : Fin D, DigitPathGroup shift ((r ^ j.val) • (1 : ZMod n)))
    (row : PaletteRelationRow dim D) (sign : Bool) :
    shiftSum shift (signedPaletteRelationWord shift input representative group row sign) = 0 := by
  cases sign <;> simp [signedPaletteRelationWord, shiftSum_negateWord, paletteRelationWord_closed shift hBase]

theorem paletteRelationWord_length_le (shift : I → ZMod n) (hr : 0 < r)
    (input representative : Cube dim → I)
    (group : Cube dim → ∀ j : Fin D, DigitPathGroup shift ((r ^ j.val) • (1 : ZMod n)))
    (row : PaletteRelationRow dim D) :
    (paletteRelationWord shift input representative group row).length ≤ (4 * D + 6) * r := by
  have hUnit (left right : Cube dim) (a b : I) :
      (paletteUnitTrade shift r D (group left) (group right) a b).length ≤ (4 * D + 6) * r := by
    have h₁ := batchedDigitWord_length_le shift 1 hr (shift a).val (group left)
    have h₂ := batchedDigitWord_length_le shift 1 hr (shift b).val (group right)
    simp only [paletteUnitTrade, List.length_cons, List.length_append, negateWord, List.length_map, residueTradeWord]
    rw [Nat.add_mul]
    have hR : 1 ≤ 6 * r := by omega
    nlinarith
  rcases row with x | x | ⟨j, x⟩ | ⟨_, e⟩ | ⟨j, e⟩
  · exact hUnit x x _ _
  · have h := batchedDigitWord_length_le shift 1 hr n (group x)
    change (batchedDigitWord shift 1 r D n (group x)).length ≤ _
    exact h.trans (Nat.mul_le_mul_right _ (by omega))
  · by_cases hj : j.val + 1 < D
    · simp only [paletteRelationWord, dite_eq_left hj, List.length_append, DigitPathGroup.length_batchedWord,
        negateWord, List.length_map, DigitPathGroup.word, List.length_cons, List.length_nil]
      rw [Nat.add_mul]
      omega
    · simp [paletteRelationWord, hj]
  · exact hUnit e.val.2 e.val.1 _ _
  · simp only [paletteRelationWord, List.length_append, negateWord, List.length_map, DigitPathGroup.word,
      List.length_cons, List.length_nil]
    rw [Nat.add_mul]
    omega

theorem signedPaletteRelationWord_length_le (shift : I → ZMod n) (hr : 0 < r)
    (input representative : Cube dim → I)
    (group : Cube dim → ∀ j : Fin D, DigitPathGroup shift ((r ^ j.val) • (1 : ZMod n)))
    (row : PaletteRelationRow dim D) (sign : Bool) :
    (signedPaletteRelationWord shift input representative group row sign).length ≤ (4 * D + 6) * r := by
  cases sign <;>
    simpa [signedPaletteRelationWord, negateWord] using
      paletteRelationWord_length_le shift hr input representative group row

abbrev PaletteTradeToken (r D : ℕ) {dim : ℕ} (mark : Cube dim → Option I) :=
  Σ row : PaletteRelationRow dim D, Fin (paletteRelationCapacity r (fun x => (mark x).isSome) row) × Bool

def paletteTokenWord (shift : I → ZMod n) (mark : Cube dim → Option I) (fallback : I)
    (representative : Cube dim → I)
    (group : ∀ x : Cube dim, ∀ j : Fin D, DigitPathGroup shift ((r ^ j.val) • (1 : ZMod n)))
    (tok : PaletteTradeToken r D mark) : List (I × I) :=
  signedPaletteRelationWord shift (fun x => (mark x).getD fallback) representative group tok.1 tok.2.2

theorem paletteTokenWord_closed (shift : I → ZMod n) (hBase : n < r ^ D) (mark : Cube dim → Option I)
    (fallback : I) (representative : Cube dim → I)
    (group : ∀ x : Cube dim, ∀ j : Fin D, DigitPathGroup shift ((r ^ j.val) • (1 : ZMod n)))
    (tok : PaletteTradeToken r D mark) :
    shiftSum shift (paletteTokenWord shift mark fallback representative group tok) = 0 :=
  signedPaletteRelationWord_closed shift hBase _ representative group tok.1 tok.2.2

theorem exists_palette_token_selection [Fintype I] (hr : 2 ≤ r) (hBase : n < r ^ D)
    (shift : I → ZMod n) (mark : Cube dim → Option I) (fallback : I) (representative : Cube dim → I)
    (group : ∀ x : Cube dim, ∀ j : Fin D, DigitPathGroup shift ((r ^ j.val) • (1 : ZMod n)))
    (d : I → ℤ) (hTotal : ∑ i, d i = 0) (hCyclic : ∑ i, (d i : ZMod n) * shift i = 0)
    (hCapacity : ∀ i, |d i| ≤ ((univ.filter fun x => mark x = some i).card : ℤ)) :
    ∃ chosen : Finset (PaletteTradeToken r D mark),
      ∀ i, (∑ tok ∈ chosen, TradeWalk.change (paletteTokenWord shift mark fallback representative group tok) i) =
        d i := by
  classical
  obtain ⟨chosen, hChosen⟩ := palette_relation_table_for_discrepancy hr hBase shift mark fallback d hTotal hCyclic hCapacity
  refine ⟨chosen, fun i => ?_⟩
  let inputType (x : Cube dim) := (mark x).getD fallback
  let coords x := paletteCoordinateChange shift (group x) (representative x) i
  let digits (j : ℕ) x := if h : j < D then paletteDigitChange shift (group x) ⟨j, h⟩ i else 0
  have hWord (tok : PaletteTradeToken r D mark) :
      TradeWalk.change (paletteTokenWord shift mark fallback representative group tok) i =
        signedValue tok.2.2 (paletteRelationValue r (shift ∘ inputType)
          ((typeUnit · i) ∘ inputType) coords digits tok.1) := by
    have hCap : 0 < paletteRelationCapacity r (fun x => (mark x).isSome) tok.1 :=
      (Nat.zero_le _).trans_lt tok.2.1.isLt
    have h := paletteRelationWord_change shift inputType representative group _ tok.1 hCap i
    change TradeWalk.change (paletteRelationWord shift inputType representative group tok.1) i =
      paletteRelationValue r (shift ∘ inputType) ((typeUnit · i) ∘ inputType) coords digits tok.1 at h
    cases ht : tok.2.2 <;> simp [paletteTokenWord, signedPaletteRelationWord, signedValue, ht,
      wordChange_negate, h, inputType]
  simp_rw [hWord]
  rw [hChosen (typeUnit · i) coords digits]
  simp only [typeUnit, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]

end HarmoniousTrees.Compact
