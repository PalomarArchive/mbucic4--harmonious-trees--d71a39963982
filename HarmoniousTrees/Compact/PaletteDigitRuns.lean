module

public import HarmoniousTrees.Compact.PaletteRuns
public import HarmoniousTrees.Compact.TradeWords

@[expose] public section

/-! Each digit expansion has two runs per digit, in either sign. -/

namespace HarmoniousTrees.Compact

open TradeWalk

variable {I G : Type*} [AddCommGroup G]

def paletteDigitRuns (shift : I → G) (unit : G) (r D z : ℕ)
    (group : ∀ j : Fin D, DigitPathGroup shift ((r ^ j.val) • unit)) : List ((I × I) × ℕ) :=
  (List.finRange D).flatMap fun j =>
    let k := DigitTrades.digit r z j.val
    [(((group j).y, (group j).x), k), (((group j).w, (group j).z), k)]

theorem paletteDigitRuns_length (shift : I → G) (unit : G) (r D z : ℕ)
    (group : ∀ j : Fin D, DigitPathGroup shift ((r ^ j.val) • unit)) :
    (paletteDigitRuns shift unit r D z group).length = 2 * D := by
  simp [paletteDigitRuns, List.length_flatMap, List.map_const', Nat.mul_comm]

theorem paletteDigitRuns_word_eq (shift : I → G) (unit : G) (r D z : ℕ)
    (group : ∀ j : Fin D, DigitPathGroup shift ((r ^ j.val) • unit)) :
    paletteRunWord (paletteDigitRuns shift unit r D z group) = batchedDigitWord shift unit r D z group := by
  simp only [paletteRunWord, paletteDigitRuns, batchedDigitWord, List.flatMap_assoc]
  congr 1
  funext j
  simp [DigitPathGroup.batchedWord]

theorem paletteDigitRuns_good (shift : I → G) (unit : G) {r D z : ℕ} (hr : 0 < r)
    (group : ∀ j : Fin D, DigitPathGroup shift ((r ^ j.val) • unit)) (good : G → Prop)
    (hGood : ∀ j, good (shift (group j).y - shift (group j).x) ∧ good (shift (group j).w - shift (group j).z)) :
    ∀ run ∈ paletteDigitRuns shift unit r D z group, run.2 ≤ r ∧ good (shift run.1.1 - shift run.1.2) := by
  intro run h
  obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  obtain rfl | rfl := hj
  · exact ⟨(Nat.mod_lt _ hr).le, (hGood j).1⟩
  · exact ⟨(Nat.mod_lt _ hr).le, (hGood j).2⟩

def negateRuns (runs : List ((I × I) × ℕ)) : List ((I × I) × ℕ) :=
  runs.map (fun q => (q.1.swap, q.2))

theorem paletteRunWord_append (a b : List ((I × I) × ℕ)) :
    paletteRunWord (a ++ b) = paletteRunWord a ++ paletteRunWord b := List.flatMap_append

theorem paletteRunWord_negate (runs : List ((I × I) × ℕ)) :
    paletteRunWord (negateRuns runs) = negateWord (paletteRunWord runs) := by
  induction runs with
  | nil => rfl
  | cons a rest ih =>
    have hRepeat (k : ℕ) : negateWord (repeatWord [a.1] k) = repeatWord [a.1.swap] k := by
      induction k with
      | zero => rfl
      | succ k ih =>
        simp only [repeatWord, List.replicate_succ, List.flatten_cons] at ih ⊢
        simp only [negateWord, List.map_append, List.map_cons, List.map_nil] at ih ⊢
        rw [ih]
    have he : paletteRunWord (negateRuns (a :: rest)) =
        repeatWord [a.1.swap] a.2 ++ paletteRunWord (negateRuns rest) := rfl
    rw [he, ih, ← hRepeat]
    exact (List.map_append ..).symm

theorem negateRuns_good (shift : I → G) (runs : List ((I × I) × ℕ)) (r : ℕ) (good : G → Prop)
    (hNeg : ∀ d, good d → good (-d))
    (hRuns : ∀ run ∈ runs, run.2 ≤ r ∧ (1 < run.2 → good (shift run.1.1 - shift run.1.2))) :
    ∀ run ∈ negateRuns runs, run.2 ≤ r ∧ (1 < run.2 → good (shift run.1.1 - shift run.1.2)) := by
  intro run h
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
  refine ⟨(hRuns a ha).1, fun hCount => ?_⟩
  rw [show shift a.1.swap.1 - shift a.1.swap.2 = -(shift a.1.1 - shift a.1.2) by
    simp only [Prod.fst_swap, Prod.snd_swap, neg_sub]]
  exact hNeg _ ((hRuns a ha).2 hCount)

end HarmoniousTrees.Compact
