module

public import HarmoniousTrees.Compact.DigitPaths
public import HarmoniousTrees.Compact.PaletteTraversal

@[expose] public section

/-! The same digit representatives can be batched into trade words. -/

namespace HarmoniousTrees.Compact

open Finset TradeWalk CycleTrades

variable {I G : Type*} [AddCommGroup G]

def negateWord (word : List (I × I)) : List (I × I) := word.map Prod.swap

theorem shiftSum_negateWord (shift : I → G) (word : List (I × I)) :
    shiftSum shift (negateWord word) = -(shiftSum shift word) := by
  induction word with
  | nil => simp [shiftSum, negateWord]
  | cons p rest ih =>
    obtain ⟨i, j⟩ := p
    calc
      _ = shift j - shift i + shiftSum shift (negateWord rest) := rfl
      _ = _ := by rw [ih]; simp [shiftSum]; abel

def DigitPathGroup.batchedWord {shift : I → G} {d : G} (group : DigitPathGroup shift d) (copies : ℕ) :
    List (I × I) := repeatWord [(group.y, group.x)] copies ++ repeatWord [(group.w, group.z)] copies

theorem DigitPathGroup.shift_batchedWord {shift : I → G} {d : G} (group : DigitPathGroup shift d) (copies : ℕ) :
    shiftSum shift (group.batchedWord copies) = copies • d := by
  have hAdd : shiftSum shift (group.batchedWord copies) =
      shiftSum shift (repeatWord [(group.y, group.x)] copies) +
        shiftSum shift (repeatWord [(group.w, group.z)] copies) := by simp [shiftSum, DigitPathGroup.batchedWord]
  rw [hAdd, shiftSum_repeatWord, shiftSum_repeatWord]
  simp only [shiftSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    ← nsmul_add, group.represents]

@[simp] theorem DigitPathGroup.length_batchedWord {shift : I → G} {d : G}
    (group : DigitPathGroup shift d) (copies : ℕ) : (group.batchedWord copies).length = 2 * copies := by
  simp only [DigitPathGroup.batchedWord, List.length_append, repeatWord_length, List.length_singleton, mul_one]
  omega

theorem DigitPathGroup.batchedWord_regions [DecidableEq G] {shift : I → G} {d : G}
    (group : DigitPathGroup shift d) (x : G) {copies r : ℕ} (hCopies : copies ≤ r) :
    let first := shift group.y - shift group.x
    let second := shift group.w - shift group.z
    let next := x + copies • first
    ∀ e ∈ realisedWord shift (group.batchedWord copies) (.inl x),
      isLiveEdge (shiftSegment r x first ∪ shiftSegment r next second)
        (shiftSegment r (x + shift group.y) first ∪ shiftSegment r (next + shift group.w) second) e := by
  dsimp only
  rw [DigitPathGroup.batchedWord, realisedWord_append]
  have hDisp : shiftSum shift (repeatWord [(group.y, group.x)] copies) = copies • (shift group.y - shift group.x) := by
    rw [shiftSum_repeatWord]
    simp [shiftSum]
  rw [hDisp]
  intro e he
  rcases List.mem_append.mp he with he | he
  · have h := repeatedPair_regions shift x group.y group.x hCopies e he
    cases e <;> exact ⟨mem_union_left _ h.1, mem_union_left _ h.2⟩
  · have h := repeatedPair_regions shift (x + copies • (shift group.y - shift group.x))
      group.w group.z hCopies e he
    cases e <;> exact ⟨mem_union_right _ h.1, mem_union_right _ h.2⟩

def batchedDigitWord (shift : I → G) (unit : G) (r D z : ℕ)
    (group : ∀ j : Fin D, DigitPathGroup shift ((r ^ j.val) • unit)) : List (I × I) :=
  (List.finRange D).flatMap fun j => (group j).batchedWord (DigitTrades.digit r z j.val)

theorem batchedDigitWord_displacement (shift : I → G) (unit : G) {r D z : ℕ} (hz : z < r ^ D)
    (group : ∀ j : Fin D, DigitPathGroup shift ((r ^ j.val) • unit)) :
    shiftSum shift (batchedDigitWord shift unit r D z group) = z • unit := by
  rw [← digitWord_displacement shift unit hz group]
  simp only [batchedDigitWord, digitWord, shiftSum_flatMap, DigitPathGroup.shift_batchedWord,
    shiftSum_repeatWord, DigitPathGroup.shift_of_word]

variable [DecidableEq I]

theorem wordChange_append (left right : List (I × I)) (i : I) :
    change (left ++ right) i = change left i + change right i := by
  simp only [change, List.map_append, List.count_append, Int.natCast_add]
  ring

theorem wordChange_flatMap {A : Type*} (indices : List A) (word : A → List (I × I)) (i : I) :
    change (indices.flatMap word) i = (indices.map (fun j => change (word j) i)).sum := by
  induction indices with
  | nil => simp [change]
  | cons j rest ih =>
    simp only [List.flatMap_cons, wordChange_append, ih, List.map_cons, List.sum_cons]

theorem wordChange_negate (word : List (I × I)) (i : I) : change (negateWord word) i = -change word i := by
  simp only [negateWord, change, List.map_map, Function.comp_def, Prod.fst_swap, Prod.snd_swap]
  ring

theorem wordChange_repeat (word : List (I × I)) (copies : ℕ) (i : I) :
    change (repeatWord word copies) i = copies * change word i := by
  induction copies with
  | zero => simp [repeatWord, change]
  | succ k ih =>
    have hWord : repeatWord word (k + 1) = word ++ repeatWord word k := by
      simp only [repeatWord, List.replicate_succ, List.flatten_cons]
    rw [hWord, wordChange_append, ih, Nat.cast_add, Nat.cast_one]
    ring

theorem DigitPathGroup.change_batchedWord {shift : I → G} {d : G} (group : DigitPathGroup shift d)
    (copies : ℕ) (i : I) : change (group.batchedWord copies) i = copies * change group.word i := by
  rw [DigitPathGroup.batchedWord, wordChange_append, wordChange_repeat, wordChange_repeat]
  have hWord : group.word = [(group.y, group.x)] ++ [(group.w, group.z)] := rfl
  rw [hWord, wordChange_append]
  ring

theorem batchedDigitWord_change (shift : I → G) (unit : G) (r D z : ℕ)
    (group : ∀ j : Fin D, DigitPathGroup shift ((r ^ j.val) • unit)) (i : I) :
    change (batchedDigitWord shift unit r D z group) i =
      ∑ j : Fin D, (DigitTrades.digit r z j.val : ℤ) * change (group j).word i := by
  rw [batchedDigitWord, wordChange_flatMap]
  simp only [DigitPathGroup.change_batchedWord]
  rw [← List.ofFn_id, List.map_ofFn, List.sum_ofFn]
  rfl

theorem batchedDigitWord_length_le (shift : I → G) (unit : G) {r D : ℕ} (hr : 0 < r) (z : ℕ)
    (group : ∀ j : Fin D, DigitPathGroup shift ((r ^ j.val) • unit)) :
    (batchedDigitWord shift unit r D z group).length ≤ 2 * D * r := by
  simp only [batchedDigitWord, List.length_flatMap, DigitPathGroup.length_batchedWord]
  rw [← List.ofFn_id, List.map_ofFn, List.sum_ofFn]
  calc
    _ ≤ ∑ _j : Fin D, 2 * r := by
      apply sum_le_sum
      intro j _
      have hj := (Nat.mod_lt (z / r ^ j.val) hr).le
      change 2 * ((z / r ^ j.val) % r) ≤ 2 * r
      exact Nat.mul_le_mul_left 2 hj
    _ = _ := by simp [Nat.mul_comm, Nat.mul_left_comm]

section Cyclic

variable {n : ℕ} [NeZero n]

def residueTradeWord (shift : I → ZMod n) (r D : ℕ)
    (group : ∀ j : Fin D, DigitPathGroup shift ((r ^ j.val) • (1 : ZMod n))) (x : ZMod n) :
    List (I × I) := batchedDigitWord shift 1 r D x.val group

omit [DecidableEq I] in
theorem residueTradeWord_displacement (shift : I → ZMod n) {r D : ℕ} (hBase : n ≤ r ^ D)
    (group : ∀ j : Fin D, DigitPathGroup shift ((r ^ j.val) • (1 : ZMod n))) (x : ZMod n) :
    shiftSum shift (residueTradeWord shift r D group x) = x := by
  rw [residueTradeWord, batchedDigitWord_displacement shift 1 (x.val_lt.trans_le hBase) group,
    nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]

/-- An input relation is the unit exchange followed by two opposite digit
expansions. The same word realizes an exchange of two unit representatives. -/
def paletteUnitTrade (shift : I → ZMod n) (r D : ℕ)
    (left right : ∀ j : Fin D, DigitPathGroup shift ((r ^ j.val) • (1 : ZMod n))) (i j : I) : List (I × I) :=
  (i, j) :: (negateWord (residueTradeWord shift r D left (shift i)) ++ residueTradeWord shift r D right (shift j))

omit [DecidableEq I] in
theorem paletteUnitTrade_closed (shift : I → ZMod n) {r D : ℕ} (hBase : n ≤ r ^ D)
    (left right : ∀ j : Fin D, DigitPathGroup shift ((r ^ j.val) • (1 : ZMod n))) (i j : I) :
    shiftSum shift (paletteUnitTrade shift r D left right i j) = 0 := by
  change shift i - shift j + shiftSum shift (_ ++ _) = 0
  rw [shiftSum_append, shiftSum_negateWord, residueTradeWord_displacement shift hBase,
    residueTradeWord_displacement shift hBase]
  abel

omit [DecidableEq I] [NeZero n] in
theorem paletteModulusTrade_closed (shift : I → ZMod n) {r D : ℕ} (hBase : n < r ^ D)
    (group : ∀ j : Fin D, DigitPathGroup shift ((r ^ j.val) • (1 : ZMod n))) :
    shiftSum shift (batchedDigitWord shift 1 r D n group) = 0 := by
  rw [batchedDigitWord_displacement shift 1 hBase group, nsmul_eq_mul, mul_one, ZMod.natCast_self]

omit [DecidableEq I] [NeZero n] in
theorem paletteCarryTrade_closed (shift : I → ZMod n) {r D : ℕ}
    (group : ∀ j : Fin D, DigitPathGroup shift ((r ^ j.val) • (1 : ZMod n))) (j : Fin D) (hj : j.val + 1 < D) :
    shiftSum shift ((group j).batchedWord r ++ negateWord (group ⟨j.val + 1, hj⟩).word) = 0 := by
  rw [shiftSum_append, DigitPathGroup.shift_batchedWord, shiftSum_negateWord, DigitPathGroup.shift_of_word,
    ← mul_nsmul]
  simp [pow_succ', mul_comm]

omit [DecidableEq I] in
theorem paletteDigitExchange_closed (shift : I → G) {d : G}
    (left right : DigitPathGroup shift d) : shiftSum shift (left.word ++ negateWord right.word) = 0 := by
  rw [shiftSum_append, shiftSum_negateWord, DigitPathGroup.shift_of_word, DigitPathGroup.shift_of_word, add_neg_cancel]

end Cyclic

end HarmoniousTrees.Compact
