module

public import HarmoniousTrees.Compact.TradeWords

@[expose] public section

/-! Type-count changes of the local words used in the radix relation catalogue. -/

namespace HarmoniousTrees.Compact

open Finset TradeWalk

variable {G I : Type*} [AddCommGroup G] [DecidableEq I]

def typeUnit (i k : I) : ℤ := if i = k then 1 else 0

theorem wordChange_cons (p : I × I) (word : List (I × I)) (i : I) :
    TradeWalk.change (p :: word) i = typeUnit p.1 i - typeUnit p.2 i + TradeWalk.change word i := by
  have he := wordChange_append [p] word i
  rw [List.singleton_append] at he
  rw [he]
  simp only [TradeWalk.change, List.map_cons, List.map_nil, List.count_cons, List.count_nil, zero_add,
    beq_iff_eq, typeUnit]
  by_cases h₁ : p.1 = i <;> by_cases h₂ : p.2 = i <;> simp [h₁, h₂]

variable {n : ℕ} [NeZero n]

def paletteDigitChange (shift : I → ZMod n) {r D : ℕ}
    (group : ∀ j : Fin D, DigitPathGroup shift ((r ^ j.val) • (1 : ZMod n))) (j : Fin D) (i : I) : ℤ :=
  TradeWalk.change (group j).word i

omit [NeZero n] in
theorem residueTradeWord_change (shift : I → ZMod n) {r D : ℕ}
    (group : ∀ j : Fin D, DigitPathGroup shift ((r ^ j.val) • (1 : ZMod n))) (x : ZMod n) (i : I) :
    TradeWalk.change (residueTradeWord shift r D group x) i =
      ∑ j : Fin D, (DigitTrades.digit r x.val j.val : ℤ) * paletteDigitChange shift group j i :=
  batchedDigitWord_change shift 1 r D x.val group i

def paletteCoordinateChange (shift : I → ZMod n) {r D : ℕ}
    (group : ∀ j : Fin D, DigitPathGroup shift ((r ^ j.val) • (1 : ZMod n))) (representative i : I) : ℤ :=
  typeUnit representative i - TradeWalk.change (residueTradeWord shift r D group (shift representative)) i

omit [NeZero n] in
theorem paletteUnitTrade_change (shift : I → ZMod n) {r D : ℕ}
    (left right : ∀ j : Fin D, DigitPathGroup shift ((r ^ j.val) • (1 : ZMod n))) (a b i : I) :
    TradeWalk.change (paletteUnitTrade shift r D left right a b) i =
      paletteCoordinateChange shift left a i - paletteCoordinateChange shift right b i := by
  simp only [paletteUnitTrade, wordChange_cons, wordChange_append, wordChange_negate, paletteCoordinateChange]
  ring

theorem paletteInputTrade_change (shift : I → ZMod n) {r D : ℕ}
    (group : ∀ j : Fin D, DigitPathGroup shift ((r ^ j.val) • (1 : ZMod n))) (input representative i : I) :
    TradeWalk.change (paletteUnitTrade shift r D group group input representative) i =
      typeUnit input i -
        (∑ j : Fin D, (DigitTrades.digit r (shift input).val j.val : ℤ) * paletteDigitChange shift group j i) -
      paletteCoordinateChange shift group representative i := by
  rw [paletteUnitTrade_change, paletteCoordinateChange, residueTradeWord_change]

omit [NeZero n] in
theorem paletteCarryTrade_change (shift : I → ZMod n) {r D : ℕ}
    (group : ∀ j : Fin D, DigitPathGroup shift ((r ^ j.val) • (1 : ZMod n))) (j : Fin D) (hj : j.val + 1 < D)
    (i : I) :
    TradeWalk.change ((group j).batchedWord r ++ negateWord (group ⟨j.val + 1, hj⟩).word) i =
      (r : ℤ) * paletteDigitChange shift group j i - paletteDigitChange shift group ⟨j.val + 1, hj⟩ i := by
  simp only [wordChange_append, DigitPathGroup.change_batchedWord, wordChange_negate,
    sub_eq_add_neg, paletteDigitChange]

theorem paletteDigitExchange_change {shift : I → G} {d : G} (left right : DigitPathGroup shift d) (i : I) :
    TradeWalk.change (left.word ++ negateWord right.word) i =
      TradeWalk.change left.word i - TradeWalk.change right.word i := by
  rw [wordChange_append, wordChange_negate, sub_eq_add_neg]

end HarmoniousTrees.Compact
