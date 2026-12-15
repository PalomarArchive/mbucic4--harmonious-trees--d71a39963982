module

public import HarmoniousTrees.OppositeCounting
public import Mathlib.Data.Finset.Sort

@[expose] public section

/-! Consecutive opposite pairs have only one pair crossing any rank cut. -/

namespace HarmoniousTrees.Compact

open _root_.HarmoniousTrees.Opposite

structure ConsecutivePairs (ranks : Finset ℕ) (last : ℕ) where
  pairs : Finset (ℕ × ℕ)
  ascending : ∀ p ∈ pairs, p.1 < p.2
  first_mem : ∀ p ∈ pairs, p.1 ∈ ranks
  second_mem : ∀ p ∈ pairs, p.2 ∈ ranks ∨ p.2 = last + 1
  separated : ∀ p ∈ pairs, ∀ q ∈ pairs, p ≠ q → p.2 < q.1 ∨ q.2 < p.1
  cover : ∀ r ∈ ranks, ∃! p, p ∈ pairs ∧ (p.1 = r ∨ p.2 = r)
  count : pairs.card = (ranks.card + 1) / 2
  no_tail_when_even : ranks.card % 2 = 0 → ∀ p ∈ pairs, p.2 ∈ ranks

theorem ConsecutivePairs.at_most_one_crossing {ranks : Finset ℕ} {last : ℕ}
    (plan : ConsecutivePairs ranks last) (cut : ℕ) : (crossingAt plan.pairs cut).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro p hp q hq
  by_contra h
  obtain ⟨hp', hpStart, hpEnd⟩ := Finset.mem_filter.mp hp
  obtain ⟨hq', hqStart, hqEnd⟩ := Finset.mem_filter.mp hq
  have hpq := plan.separated p hp' q hq' h
  omega

/-- Pair consecutive ranks within any chosen class, using the final sentinel
only when the class has odd size. -/
theorem exists_consecutive_pairs (ranks : Finset ℕ) (last : ℕ) (hLast : ∀ r ∈ ranks, r ≤ last) :
    Nonempty (ConsecutivePairs ranks last) := by
  let count := ranks.card
  let m := (count + 1) / 2
  let order := ranks.orderEmbOfFin (k := count) rfl
  have hEven (i : Fin m) : 2 * i.val < count := by
    have hi := i.isLt
    unfold m at hi
    omega
  let pair (i : Fin m) : ℕ × ℕ :=
    (order ⟨2 * i.val, hEven i⟩,
      if h : 2 * i.val + 1 < count then order ⟨2 * i.val + 1, h⟩ else last + 1)
  let pairs := Finset.univ.image pair
  have hFirst (i : Fin m) : (pair i).1 ∈ ranks := ranks.orderEmbOfFin_mem rfl _
  have hSecond (i : Fin m) : (pair i).2 ∈ ranks ∨ (pair i).2 = last + 1 := by
    change (if h : 2 * i.val + 1 < count then order ⟨2 * i.val + 1, h⟩ else last + 1) ∈ ranks ∨ _
    by_cases h : 2 * i.val + 1 < count
    · exact Or.inl (by simpa only [dite_eq_left h] using ranks.orderEmbOfFin_mem rfl (⟨2 * i.val + 1, h⟩ : Fin count))
    · exact Or.inr (by simp [pair, h])
  have hAscending (i : Fin m) : (pair i).1 < (pair i).2 := by
    change order ⟨2 * i.val, hEven i⟩ < (if h : 2 * i.val + 1 < count then order ⟨2 * i.val + 1, h⟩ else last + 1)
    by_cases h : 2 * i.val + 1 < count
    · rw [dite_eq_left h]
      exact order.strictMono (show (⟨2 * i.val, hEven i⟩ : Fin count) < ⟨2 * i.val + 1, h⟩ by
        exact Nat.lt_succ_self _)
    · rw [dite_eq_right h]
      exact Nat.lt_succ_of_le (hLast _ (hFirst i))
  have hSep (i j : Fin m) (hij : i < j) : (pair i).2 < (pair j).1 := by
    have hIJ : i.val < j.val := hij
    have h := hEven j
    have hOdd : 2 * i.val + 1 < count := by omega
    change (if h : 2 * i.val + 1 < count then order ⟨2 * i.val + 1, h⟩ else last + 1) < order ⟨2 * j.val, hEven j⟩
    rw [dite_eq_left hOdd]
    exact order.strictMono (show (⟨2 * i.val + 1, hOdd⟩ : Fin count) < ⟨2 * j.val, hEven j⟩ from
      show 2 * i.val + 1 < 2 * j.val by omega)
  have hPairInj : Function.Injective pair := by
    intro i j he
    have h := order.injective (congrArg Prod.fst he)
    have hh := congrArg Fin.val h
    exact Fin.ext (by dsimp at hh; omega)
  refine ⟨⟨pairs, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rintro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    exact hAscending i
  · rintro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    exact hFirst i
  · rintro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    exact hSecond i
  · intro p hp q hq hpq
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hq
    rcases lt_trichotomy i j with h | rfl | h
    · exact Or.inl (hSep i j h)
    · exact (hpq rfl).elim
    · exact Or.inr (hSep j i h)
  · intro r hr
    have hRange : r ∈ Set.range order := (ranks.range_orderEmbOfFin rfl).symm ▸ hr
    obtain ⟨j, rfl⟩ := hRange
    let i : Fin m := ⟨j.val / 2, by have h := j.isLt; unfold m; omega⟩
    have hOwn : (pair i).1 = order j ∨ (pair i).2 = order j := by
      have hj := j.isLt
      by_cases he : 2 * (j.val / 2) = j.val
      · left
        exact congrArg order (Fin.ext he)
      · have hJ : 2 * i.val + 1 = j.val := by dsimp [i]; omega
        have hOdd : 2 * i.val + 1 < count := hJ ▸ hj
        right
        change (if h : 2 * i.val + 1 < count then order ⟨2 * i.val + 1, h⟩ else last + 1) = order j
        rw [dite_eq_left hOdd]
        exact congrArg order (Fin.ext hJ)
    refine ⟨pair i, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hOwn⟩, ?_⟩
    intro q hq
    obtain ⟨qMem, hQOwn⟩ := hq
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp qMem
    have hJPair : (pair i).1 ≤ order j ∧ order j ≤ (pair i).2 := by
      have hStrict := hAscending i
      omega
    have hKPair : (pair k).1 ≤ order j ∧ order j ≤ (pair k).2 := by
      have hStrict := hAscending k
      omega
    rcases lt_trichotomy i k with h | rfl | h
    · exact False.elim ((Nat.not_lt_of_ge (hKPair.1.trans hJPair.2)) (hSep i k h))
    · rfl
    · exact False.elim ((Nat.not_lt_of_ge (hJPair.1.trans hKPair.2)) (hSep k i h))
  · rw [Finset.card_image_of_injective _ hPairInj, Finset.card_univ, Fintype.card_fin]
  · intro h p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    have hi := i.isLt
    unfold m at hi
    have hOdd : 2 * i.val + 1 < count := by
      change count % 2 = 0 at h
      omega
    change (if h : 2 * i.val + 1 < count then order ⟨2 * i.val + 1, h⟩ else last + 1) ∈ ranks
    rw [dite_eq_left hOdd]
    exact ranks.orderEmbOfFin_mem rfl _

end HarmoniousTrees.Compact
