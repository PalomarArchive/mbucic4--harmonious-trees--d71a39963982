module

public import HarmoniousTrees.Compact.DigitPaths
public import HarmoniousTrees.TradePlacement

@[expose] public section

/-! A digit word realised as a walk from either side of the palette graph. -/

namespace HarmoniousTrees.Compact

open Finset TradeWalk CycleTrades WalkCycles DenseExact TradePlacement

variable {G I : Type*} [AddCommGroup G]

def swapEdge : Edge I G → Edge I G
  | .positive i x y => .negative i y x
  | .negative i x y => .positive i y x

omit [AddCommGroup G] in
@[simp] private theorem swapEdge_source (e : Edge I G) : (swapEdge e).source = e.source.swap := by
  cases e <;> rfl

omit [AddCommGroup G] in
@[simp] private theorem swapEdge_target (e : Edge I G) : (swapEdge e).target = e.target.swap := by
  cases e <;> rfl

omit [AddCommGroup G] in
private theorem swapEdge_traces (path : List (Edge I G)) {u v : Sum G G}
    (h : Traces Edge.source Edge.target path u v) :
    Traces Edge.source Edge.target (path.map swapEdge) u.swap v.swap := by
  induction path generalizing u with
  | nil => exact congrArg Sum.swap h
  | cons e es ih =>
    change u = e.source ∧ Traces Edge.source Edge.target es e.target v at h
    change u.swap = (swapEdge e).source ∧
      Traces Edge.source Edge.target (es.map swapEdge) (swapEdge e).target v.swap
    rw [swapEdge_source, swapEdge_target]
    exact ⟨congrArg Sum.swap h.1, ih h.2⟩

private theorem swapEdge_valid (shift : I → G) {e : Edge I G} (h : e.valid (fun i => -shift i)) :
    (swapEdge e).valid shift := by
  cases e <;> simp only [swapEdge, Edge.valid] at *
  all_goals rw [← h]; abel

def realisedWord (shift : I → G) (pairs : List (I × I)) : Sum G G → List (Edge I G)
  | .inl x => (steps shift x pairs).flatMap arcs
  | .inr y => ((steps (fun i => -shift i) y pairs).flatMap arcs).map swapEdge

def realisedFinish (d : G) : Sum G G → Sum G G
  | .inl x => .inl (x + d)
  | .inr y => .inr (y - d)

def sideVertex (forward : Bool) (x : G) : Sum G G :=
  if forward then .inl x else .inr x

private theorem shiftSum_negated (shift : I → G) (pairs : List (I × I)) :
    shiftSum (fun i => -shift i) pairs = -(shiftSum shift pairs) := by
  induction pairs with
  | nil => simp [shiftSum]
  | cons p rest ih =>
    obtain ⟨i, j⟩ := p
    simp only [shiftSum, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    abel

theorem realisedWord_traces (shift : I → G) (pairs : List (I × I)) (start : Sum G G) :
    Traces Edge.source Edge.target (realisedWord shift pairs start) start
      (realisedFinish (shiftSum shift pairs) start) := by
  cases start with
  | inl x => exact legalPathTraces (stepsLegal shift x pairs)
  | inr y =>
    have h := swapEdge_traces _ (legalPathTraces (stepsLegal (fun i => -shift i) y pairs))
    simpa only [realisedWord, realisedFinish, Sum.swap_inl, shiftSum_negated, sub_eq_add_neg] using h

theorem realisedWord_valid (shift : I → G) (pairs : List (I × I)) (start : Sum G G) :
    ∀ e ∈ realisedWord shift pairs start, e.valid shift := by
  cases start with
  | inl x => exact legalPathArcsValid (stepsLegal shift x pairs)
  | inr y =>
    intro e he
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
    exact swapEdge_valid shift (legalPathArcsValid (stepsLegal (fun i => -shift i) y pairs) f hf)

private theorem steps_arcs_length (shift : I → G) (x : G) (pairs : List (I × I)) :
    ((steps shift x pairs).flatMap arcs).length = 2 * pairs.length := by
  induction pairs generalizing x with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨i, j⟩ := p
    simp only [steps, List.flatMap_cons, arcs, List.length_append, List.length_cons, List.length_nil]
    change 2 + ((steps shift (x + shift i - shift j) rest).flatMap arcs).length = 2 * (rest.length + 1)
    rw [ih]
    omega

theorem realisedWord_length (shift : I → G) (pairs : List (I × I)) (start : Sum G G) :
    (realisedWord shift pairs start).length = 2 * pairs.length := by
  cases start <;> simp only [realisedWord, List.length_map, steps_arcs_length]

private theorem steps_append (shift : I → G) (left right : List (I × I)) (x : G) :
    steps shift x (left ++ right) =
      steps shift x left ++ steps shift (x + shiftSum shift left) right := by
  induction left generalizing x with
  | nil => simp [steps, shiftSum]
  | cons p rest ih =>
    obtain ⟨i, j⟩ := p
    have hShift : (x + shift i - shift j) + shiftSum shift rest =
        x + shiftSum shift ((i, j) :: rest) := by
      simp only [shiftSum, List.map_cons, List.sum_cons]
      abel
    simp only [List.cons_append, steps, ih, hShift]

theorem realisedWord_append (shift : I → G) (left right : List (I × I)) (start : Sum G G) :
    realisedWord shift (left ++ right) start = realisedWord shift left start ++
      realisedWord shift right (realisedFinish (shiftSum shift left) start) := by
  cases start <;> simp only [realisedWord, steps_append, List.flatMap_append, realisedFinish,
    List.map_append, shiftSum_negated, sub_eq_add_neg]

private theorem stepsArcs_translate (shift : I → G) (pairs : List (I × I)) (x t : G) :
    (steps shift (x + t) pairs).flatMap arcs = ((steps shift x pairs).flatMap arcs).map (edgeTranslation t) := by
  induction pairs generalizing x with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨i, j⟩ := p
    have h₁ : x + t + shift i = x + shift i + t := by abel
    have h₂ : x + shift i + t - shift j = (x + shift i - shift j) + t := by abel
    simp only [steps, List.flatMap_cons, arcs, List.map_append, List.map_cons, edgeTranslation,
      List.map_nil, h₂, h₁, ih]

theorem realisedWord_translate (shift : I → G) (pairs : List (I × I)) (start : Sum G G) (t : G) :
    realisedWord shift pairs (vertexTranslation t start) =
      (realisedWord shift pairs start).map (edgeTranslation t) := by
  cases start with
  | inl x => exact stepsArcs_translate shift pairs x t
  | inr y =>
    change (((steps (fun i => -shift i) (y + t) pairs).flatMap arcs).map swapEdge) = _
    rw [stepsArcs_translate]
    simp only [realisedWord, List.map_map, Function.comp_def]
    congr 1
    funext e
    cases e <;> rfl

/-- Repetitions start at consecutive multiples of the displacement, on either side of the graph. -/
theorem realisedWord_repeat (shift : I → G) (word : List (I × I)) (k : ℕ) (start : Sum G G) :
    realisedWord shift (repeatWord word k) start = (List.range k).flatMap
      (fun j => realisedWord shift word (realisedFinish (j • shiftSum shift word) start)) := by
  induction k with
  | zero => cases start <;> rfl
  | succ k ih =>
    have hRepeat : repeatWord word (k + 1) = repeatWord word k ++ word := by
      simp only [repeatWord, List.replicate_succ', List.flatten_append, List.flatten_cons,
        List.flatten_nil, List.append_nil]
    rw [hRepeat, realisedWord_append, ih, shiftSum_repeatWord, List.range_succ, List.flatMap_append,
      List.flatMap_singleton]

/-- Each copy of a repeated word is a translated copy of the same initial walk. -/
theorem realisedWord_repeat_as_translates (shift : I → G) (word : List (I × I)) (k : ℕ)
    (forward : Bool) (x d : G) (hShift : shiftSum shift word = d) :
    let step := if forward then d else -d
    realisedWord shift (repeatWord word k) (sideVertex forward x) =
      (List.range k).flatMap (fun j => (realisedWord shift word (sideVertex forward 0)).map
        (edgeTranslation (x + j • step))) := by
  dsimp only
  rw [realisedWord_repeat, hShift]
  congr 1
  funext j
  have hStart : realisedFinish (j • d) (sideVertex forward x) =
      vertexTranslation (x + j • (if forward then d else -d)) (sideVertex forward 0) := by
    cases forward
    · change (.inr (x - j • d) : Sum G G) = .inr (0 + (x + j • (-d)))
      simp [sub_eq_add_neg]
    · change (.inl (x + j • d) : Sum G G) = .inl (0 + (x + j • d))
      simp
  rw [hStart, realisedWord_translate]

variable {n : ℕ} [NeZero n]

def paletteWord (shift : I → ZMod n) (r D : ℕ) (first : I × I) (z : ZMod n)
    (group : ∀ j : Fin D, DigitPathGroup shift (r ^ j.val : ℕ)) : List (I × I) :=
  first :: digitWord shift 1 r D z.val (fun j => by simpa [nsmul_eq_mul] using group j)

theorem paletteWord_displacement (shift : I → ZMod n) {r D : ℕ} (hBase : n ≤ r ^ D)
    (first : I × I) (z : ZMod n) (group : ∀ j : Fin D, DigitPathGroup shift (r ^ j.val : ℕ)) :
    shiftSum shift (paletteWord shift r D first z group) = shift first.1 - shift first.2 + z := by
  have hz : z.val < r ^ D := z.val_lt.trans_le hBase
  have hWord := digitWord_displacement shift 1 hz (fun j => by simpa [nsmul_eq_mul] using group j)
  simp only [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val] at hWord
  simpa only [paletteWord, shiftSum, List.map_cons, List.sum_cons] using
    congrArg (fun s => shift first.1 - shift first.2 + s) hWord

omit [NeZero n] in
theorem paletteWord_path_length (shift : I → ZMod n) {r D : ℕ} (hr : 0 < r)
    (first : I × I) (z : ZMod n) (group : ∀ j : Fin D, DigitPathGroup shift (r ^ j.val : ℕ))
    (start : Sum (ZMod n) (ZMod n)) :
    (realisedWord shift (paletteWord shift r D first z group) start).length ≤ 2 + 4 * D * (r - 1) := by
  rw [realisedWord_length]
  have hWord := digitWord_length_le (D := D) (z := z.val) shift 1 hr
    (fun j => by simpa [nsmul_eq_mul] using group j)
  simp only [paletteWord, List.length_cons]
  nlinarith

/-- The first two types and the digit representatives may be arbitrarily dependent.
Independence is only needed for the uniform residue expanded in base `r`. -/
theorem paletteWord_uniform_finish {A : Type*} [Fintype A]
    (shift : I → ZMod n) {r D : ℕ} (hBase : n ≤ r ^ D) (law : FiniteLaw A)
    (first : A → I × I) (group : A → ∀ j : Fin D, DigitPathGroup shift (r ^ j.val : ℕ))
    (start : Sum (ZMod n) (ZMod n)) (target : ZMod n) :
    (law.pair (FiniteLaw.uniform (ZMod n))).probability (fun p =>
      realisedFinish (shiftSum shift (paletteWord shift r D (first p.1) p.2 (group p.1))) start =
        (match start with | .inl _ => .inl target | .inr _ => .inr target)) =
      1 / (Fintype.card (ZMod n) : ℝ) := by
  let initial (a : A) := shift (first a).1 - shift (first a).2
  have he (p : A × ZMod n) :
      shiftSum shift (paletteWord shift r D (first p.1) p.2 (group p.1)) = initial p.1 + p.2 :=
    paletteWord_displacement shift hBase _ _ _
  cases start with
  | inl x =>
    simp only [he, realisedFinish, Sum.inl.injEq, ← add_assoc]
    exact shifted_uniform_endpoint law (fun a => x + initial a) target
  | inr y =>
    simp only [he, realisedFinish, Sum.inr.injEq, sub_add_eq_sub_sub]
    simpa only [Equiv.neg_apply, sub_eq_add_neg] using
      shifted_permuted_uniform_endpoint law (fun a => y - initial a) (Equiv.neg _) target

end HarmoniousTrees.Compact
