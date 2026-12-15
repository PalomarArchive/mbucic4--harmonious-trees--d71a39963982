module

public import HarmoniousTrees.ShallowBranches
public import HarmoniousTrees.ParentSchedule

@[expose] public section

/-!
The alternating-extreme procedure with chronological parent indices, so that
its recovered colours can be matched to actual rooted-tree incidences.
-/

namespace HarmoniousTrees.ShallowBranches

open RootedChains

/-- Translate chronological parent indices into slots in the newest-first list. -/
def relativeSlots (seen : Nat) : List Nat → List Nat
  | [] => []
  | p :: rest => (seen - 1 - p) :: relativeSlots (seen + 1) rest

theorem relativeSlots_valid {parents : List Nat} {seen : Nat} (h : ValidParents seen parents) :
    ValidSlots seen (relativeSlots seen parents) := by
  induction parents generalizing seen with
  | nil => trivial
  | cons p rest ih =>
    obtain ⟨hp, hRest⟩ := h
    exact ⟨by omega, ih hRest⟩

@[simp] theorem relativeSlots_length (seen : Nat) (parents : List Nat) :
    (relativeSlots seen parents).length = parents.length := by
  induction parents generalizing seen with
  | nil => rfl
  | cons _ _ ih => simp [relativeSlots, ih]

@[simp] theorem extremeRun_rows_length (x y : Int) (seen : List Int) (slots : List Nat) :
    (extremeRun x y seen slots).rows.length = slots.length := by
  induction slots generalizing x y seen with
  | nil => rfl
  | cons _ _ ih => simp [extremeRun, ih]

@[simp] theorem extremeRun_colours_length (x y : Int) (seen : List Int) (slots : List Nat) :
    (extremeRun x y seen slots).colours.length = slots.length := by
  induction slots generalizing x y seen with
  | nil => rfl
  | cons _ _ ih => simp [extremeRun, ih]

/-- Colours of an extreme run equal the endpoint sums in chronological order. -/
theorem extremeRun_chronological_edges (x y : Int) (seen : List Int) {parents : List Nat}
    (h : ValidParents seen.length parents) :
    let run := extremeRun x y seen (relativeSlots seen.length parents)
    let final := seen.reverse ++ run.rows
    run.colours = run.rows.zipWith (· + ·) (parents.map fun i => final[i]?.getD 0) := by
  induction parents generalizing x y seen with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨hp, hRest⟩ := h
    let parent := seen[seen.length - 1 - p]?.getD 0
    let s := extremeStep x y parent
    let tail := extremeRun s.high s.depth (s.row :: seen) (relativeSlots (seen.length + 1) rest)
    let final := seen.reverse ++ s.row :: tail.rows
    have hParent : final[p]?.getD 0 = parent := by
      unfold final parent
      rw [List.getElem?_append_left (by simpa using hp), List.getElem?_reverse hp]
    have hTail := ih s.high s.depth (s.row :: seen) (by simpa using hRest)
    change tail.colours = tail.rows.zipWith (· + ·)
      (rest.map fun i => ((s.row :: seen).reverse ++ tail.rows)[i]?.getD 0) at hTail
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at hTail
    change s.colour :: tail.colours =
      (s.row :: tail.rows).zipWith (· + ·) ((p :: rest).map fun i => final[i]?.getD 0)
    simp only [List.map_cons, List.zipWith_cons_cons, hParent]
    have hStep : s.colour = s.row + parent := extreme_step_colour _ _ _
    rw [hStep, hTail]

@[simp] theorem negativeLeaves_length (parent depth : Int) (n : Nat) :
    (negativeLeaves parent depth n).length = n := by
  induction n generalizing depth with
  | zero => rfl
  | succ _ ih => simp [negativeLeaves, ih]

end HarmoniousTrees.ShallowBranches
