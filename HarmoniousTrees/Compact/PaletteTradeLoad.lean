module

public import HarmoniousTrees.Compact.TradeWords

@[expose] public section

/-! Count both signs of each type in the palette reserve words. -/

namespace HarmoniousTrees.Compact

open Finset TradeWalk

variable {I G : Type*} [DecidableEq I] [AddCommGroup G]

def wordOccurrences (word : List (I × I)) (i : I) : ℕ :=
  (word.map Prod.fst).count i + (word.map Prod.snd).count i

theorem wordOccurrences_append (a b : List (I × I)) (i : I) :
    wordOccurrences (a ++ b) i = wordOccurrences a i + wordOccurrences b i := by
  simp only [wordOccurrences, List.map_append, List.count_append]
  omega

theorem wordOccurrences_negate (word : List (I × I)) (i : I) :
    wordOccurrences (negateWord word) i = wordOccurrences word i := by
  simp only [negateWord, wordOccurrences, List.map_map, Function.comp_def, Prod.fst_swap, Prod.snd_swap]
  exact Nat.add_comm _ _

theorem wordOccurrences_repeat (word : List (I × I)) (k : ℕ) (i : I) :
    wordOccurrences (repeatWord word k) i = k * wordOccurrences word i := by
  induction k with
  | zero => simp [repeatWord, wordOccurrences]
  | succ k ih =>
    rw [show repeatWord word (k + 1) = word ++ repeatWord word k from by
        simp only [repeatWord, List.replicate_succ, List.flatten_cons],
      wordOccurrences_append, ih, Nat.succ_mul, Nat.add_comm]

private theorem wordOccurrences_flatMap {A : Type*} (js : List A) (word : A → List (I × I)) (i : I) :
    wordOccurrences (js.flatMap word) i = (js.map (fun j => wordOccurrences (word j) i)).sum := by
  induction js with
  | nil => rfl
  | cons j js ih => simp only [List.flatMap_cons, wordOccurrences_append, ih, List.map_cons, List.sum_cons]

theorem DigitPathGroup.occurrences_batchedWord {shift : I → G} {d : G} (group : DigitPathGroup shift d)
    (k : ℕ) (i : I) :
    wordOccurrences (group.batchedWord k) i = k * wordOccurrences group.word i := by
  rw [DigitPathGroup.batchedWord, wordOccurrences_append, wordOccurrences_repeat, wordOccurrences_repeat]
  have hWord : group.word = [(group.y, group.x)] ++ [(group.w, group.z)] := rfl
  rw [hWord, wordOccurrences_append, Nat.mul_add]

theorem batchedDigitWord_occurrences_le (shift : I → G) (unit : G) {r D : ℕ}
    (hr : 0 < r) (z : ℕ)
    (group : ∀ j : Fin D, DigitPathGroup shift ((r ^ j.val) • unit)) (i : I) :
    wordOccurrences (batchedDigitWord shift unit r D z group) i ≤
      r * ∑ j : Fin D, wordOccurrences (group j).word i := by
  rw [batchedDigitWord, wordOccurrences_flatMap]
  simp only [DigitPathGroup.occurrences_batchedWord]
  rw [← List.ofFn_id, List.map_ofFn, List.sum_ofFn, mul_sum]
  apply sum_le_sum
  intro j _
  exact Nat.mul_le_mul_right _ (Nat.mod_lt _ hr).le

theorem digitWord_occurrences_le (shift : I → G) (unit : G) {r D : ℕ} (hr : 0 < r) (z : ℕ)
    (group : ∀ j : Fin D, DigitPathGroup shift ((r ^ j.val) • unit)) (i : I) :
    wordOccurrences (digitWord shift unit r D z group) i ≤
      r * ∑ j : Fin D, wordOccurrences (group j).word i := by
  rw [digitWord, wordOccurrences_flatMap]
  simp only [wordOccurrences_repeat]
  rw [← List.ofFn_id, List.map_ofFn, List.sum_ofFn, mul_sum]
  exact sum_le_sum (fun j _ => Nat.mul_le_mul_right _ (Nat.mod_lt _ hr).le)

theorem digitPathGroup_occurrences_le {shift : I → G} {d : G} (group : DigitPathGroup shift d) (i : I) :
    wordOccurrences group.word i ≤ 4 := by
  unfold wordOccurrences
  have hp := List.count_le_length (a := i) (l := group.word.map Prod.fst)
  have hn := List.count_le_length (a := i) (l := group.word.map Prod.snd)
  simp only [List.length_map, DigitPathGroup.word, List.length_cons, List.length_nil] at hp hn ⊢
  omega

theorem digitPathGroup_occurrences_eq_zero {shift : I → G} {d : G} (group : DigitPathGroup shift d) (i : I)
    (hx : group.x ≠ i) (hy : group.y ≠ i) (hz : group.z ≠ i) (hw : group.w ≠ i) :
    wordOccurrences group.word i = 0 := by
  simp [wordOccurrences, DigitPathGroup.word, hx, hy, hz, hw]

theorem wordOccurrences_cons (pair : I × I) (word : List (I × I)) (i : I) :
    wordOccurrences (pair :: word) i =
      (if pair.1 = i then 1 else 0) + (if pair.2 = i then 1 else 0) + wordOccurrences word i := by
  unfold wordOccurrences
  simp only [List.map_cons, List.count_cons, beq_iff_eq]
  omega

variable {n : ℕ} [NeZero n]

theorem paletteUnitTrade_occurrences_le (shift : I → ZMod n) {r D : ℕ} (hr : 0 < r)
    (left right : ∀ j : Fin D, DigitPathGroup shift ((r ^ j.val) • (1 : ZMod n)))
    (a b i : I) :
    wordOccurrences (paletteUnitTrade shift r D left right a b) i ≤
      (if a = i then 1 else 0) + (if b = i then 1 else 0) +
        r * ((∑ j : Fin D, wordOccurrences (left j).word i) + ∑ j : Fin D, wordOccurrences (right j).word i) := by
  simp only [paletteUnitTrade, wordOccurrences_cons, wordOccurrences_append, wordOccurrences_negate, residueTradeWord, mul_add]
  exact Nat.add_le_add_left (Nat.add_le_add
    (batchedDigitWord_occurrences_le shift 1 hr (shift a).val left i)
    (batchedDigitWord_occurrences_le shift 1 hr (shift b).val right i)) _

end HarmoniousTrees.Compact
