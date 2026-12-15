module

public import HarmoniousTrees.Compact.PaletteTraversal
public import HarmoniousTrees.Compact.Segments

@[expose] public section

/-! A trade word built from repeated pairs has a bounded segment cover. -/

namespace HarmoniousTrees.Compact

open Finset CycleTrades TradeWalk

variable {G I : Type*} [AddCommGroup G] [DecidableEq G]

def paletteRunWord (runs : List ((I × I) × ℕ)) : List (I × I) :=
  runs.flatMap (fun run => repeatWord [run.1] run.2)

def traversalColumn (e : Edge I G) : G :=
  match e with
  | .positive _ _ y | .negative _ _ y => y

private theorem zeroSegment (r : ℕ) (x : G) : shiftSegment r x 0 = {x} := by
  ext y
  simp only [shiftSegment, mem_image, nsmul_zero, add_zero, mem_singleton]
  exact ⟨fun ⟨_, _, h⟩ => h.symm, fun h => ⟨0, mem_range.mpr (Nat.zero_lt_succ _), h.symm⟩⟩

private theorem one_run_segments (shift : I → G) (x : G) (a b : I) {k r : ℕ} (hk : k ≤ r)
    (good : G → Prop) (hGood : 1 < k → good (shift a - shift b)) :
    ∃ rows cols : List (G × G), rows.length ≤ 2 ∧ cols.length ≤ 2 ∧
      (∀ p ∈ rows ++ cols, p.2 = 0 ∨ good p.2) ∧
      ∀ e ∈ realisedWord shift (repeatWord [(a, b)] k) (.inl x),
        (∃ p ∈ rows, traversalRow e ∈ shiftSegment r p.1 p.2) ∧
        (∃ p ∈ cols, traversalColumn e ∈ shiftSegment r p.1 p.2) := by
  let d := shift a - shift b
  by_cases h : 1 < k
  · refine ⟨[(x, d)], [(x + shift a, d)], by simp, by simp, ?_, fun e he => ?_⟩
    · simp [d, hGood h]
    · have hRegion := repeatedPair_regions shift x a b hk e he
      have ht : traversalRow e ∈ shiftSegment r x d ∧ traversalColumn e ∈ shiftSegment r (x + shift a) d := by
        cases e <;> exact hRegion
      exact ⟨⟨_, List.mem_singleton.mpr rfl, ht.1⟩, ⟨_, List.mem_singleton.mpr rfl, ht.2⟩⟩
  · refine ⟨[(x, 0), (x + shift a - shift b, 0)], [(x + shift a, 0)], by simp, by simp,
      by simp, fun e he => ?_⟩
    have hK : k = 0 ∨ k = 1 := by omega
    rcases hK with rfl | rfl
    · simp [repeatWord, realisedWord, steps] at he
    · simp only [repeatWord, List.replicate_one, List.flatten_cons, List.flatten_nil, List.append_nil,
        realisedWord, steps, arcs, List.flatMap_cons, List.flatMap_nil, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> simp [traversalRow, traversalColumn, zeroSegment]

theorem paletteRunWord_segments (shift : I → G) (runs : List ((I × I) × ℕ)) (x : G) (r : ℕ)
    (good : G → Prop)
    (hBound : ∀ run ∈ runs, run.2 ≤ r)
    (hGood : ∀ run ∈ runs, 1 < run.2 → good (shift run.1.1 - shift run.1.2)) :
    ∃ rows cols : List (G × G), rows.length ≤ 2 * runs.length ∧ cols.length ≤ 2 * runs.length ∧
      (∀ p ∈ rows ++ cols, p.2 = 0 ∨ good p.2) ∧
      ∀ e ∈ realisedWord shift (paletteRunWord runs) (.inl x),
        (∃ p ∈ rows, traversalRow e ∈ shiftSegment r p.1 p.2) ∧
        (∃ p ∈ cols, traversalColumn e ∈ shiftSegment r p.1 p.2) := by
  induction runs generalizing x with
  | nil =>
    exact ⟨[], [], le_rfl, le_rfl, by simp, by simp [paletteRunWord, realisedWord, steps]⟩
  | cons run rest ih =>
    obtain ⟨⟨a, b⟩, k⟩ := run
    let head := repeatWord [(a, b)] k
    obtain ⟨rows, cols, hRows, hCols, hSteps, hSites⟩ := one_run_segments shift x a b
      (hBound _ (List.mem_cons_self ..)) good (hGood _ (List.mem_cons_self ..))
    obtain ⟨rows', cols', hRows', hCols', hSteps', hSites'⟩ := ih (x + shiftSum shift head)
      (fun j hj => hBound j (List.mem_cons_of_mem _ hj)) (fun j hj => hGood j (List.mem_cons_of_mem _ hj))
    refine ⟨rows ++ rows', cols ++ cols', by simp only [List.length_append, List.length_cons]; omega,
      by simp only [List.length_append, List.length_cons]; omega, ?_, ?_⟩
    · intro p hp
      simp only [List.mem_append] at hp
      rcases hp with (hp | hp) | (hp | hp)
      · exact hSteps p (List.mem_append_left _ hp)
      · exact hSteps' p (List.mem_append_left _ hp)
      · exact hSteps p (List.mem_append_right _ hp)
      · exact hSteps' p (List.mem_append_right _ hp)
    · intro e he
      change e ∈ realisedWord shift (head ++ paletteRunWord rest) (.inl x) at he
      rw [realisedWord_append] at he
      rcases List.mem_append.mp he with he | he
      · obtain ⟨⟨a, ha, hA⟩, ⟨b, hb, hB⟩⟩ := hSites e he
        exact ⟨⟨a, List.mem_append_left _ ha, hA⟩, ⟨b, List.mem_append_left _ hb, hB⟩⟩
      · obtain ⟨⟨a, ha, hA⟩, ⟨b, hb, hB⟩⟩ := hSites' e he
        exact ⟨⟨a, List.mem_append_right _ ha, hA⟩, ⟨b, List.mem_append_right _ hb, hB⟩⟩

end HarmoniousTrees.Compact
