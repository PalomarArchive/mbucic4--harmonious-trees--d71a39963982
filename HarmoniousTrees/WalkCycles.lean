module

public import Mathlib.Data.List.Nodup

@[expose] public section

namespace HarmoniousTrees.WalkCycles

variable {E V : Type*}

/-- An edge list traces a walk from its initial vertex to its final vertex. -/
def Traces (source target : E → V) : List E → V → V → Prop
  | [], start, finish => start = finish
  | edge :: rest, start, finish => start = source edge ∧ Traces source target rest (target edge) finish

theorem tracesAppend (source target : E → V) (left right : List E) (start finish : V) :
    Traces source target (left ++ right) start finish ↔
      ∃ middle, Traces source target left start middle ∧ Traces source target right middle finish := by
  induction left generalizing start with
  | nil =>
    constructor
    · exact fun h => ⟨start, rfl, h⟩
    · rintro ⟨middle, h, ht⟩
      exact h ▸ ht
  | cons edge left ih =>
    change (start = source edge ∧ Traces source target (left ++ right) (target edge) finish) ↔
      ∃ middle, (start = source edge ∧ Traces source target left (target edge) middle) ∧
        Traces source target right middle finish
    rw [ih]
    constructor
    · rintro ⟨hs, middle, hl, hr⟩
      exact ⟨middle, ⟨hs, hl⟩, hr⟩
    · rintro ⟨middle, ⟨hs, hl⟩, hr⟩
      exact ⟨hs, middle, hl, hr⟩

private theorem repeatedSource (source : E → V) (walk : List E)
    (h : ¬(walk.map source).Nodup) :
    ∃ (front middle back : List E) (first second : E),
      walk = front ++ first :: middle ++ second :: back ∧ source first = source second := by
  classical
  induction walk with
  | nil => simp at h
  | cons edge rest ih =>
    by_cases hm : source edge ∈ rest.map source
    · obtain ⟨second, hs, hSource⟩ := List.mem_map.1 hm
      obtain ⟨middle, back, hr⟩ := List.append_of_mem hs
      exact ⟨[], middle, back, edge, second, by simp [hr], hSource.symm⟩
    · have hrest : ¬(rest.map source).Nodup := by simpa [hm] using h
      obtain ⟨front, middle, back, first, second, hr, hSource⟩ := ih hrest
      exact ⟨edge :: front, middle, back, first, second, by simp [hr], hSource⟩

/-- A closed directed walk partitions into simple closed walks, counting
each original edge occurrence once. The vertices of each cycle are the
sources of its edges, with no duplicated closing vertex in that list. -/
theorem decomposeClosedWalk (source target : E → V) (walk : List E) (start : V)
    (hClosed : Traces source target walk start start) :
    ∃ cycles : List (List E), cycles.flatten.Perm walk ∧
      ∀ cycle ∈ cycles, cycle ≠ [] ∧ (cycle.map source).Nodup ∧
        ∃ root, Traces source target cycle root root := by
  classical
  by_cases hEmpty : walk = []
  · subst walk
    exact ⟨[], .nil, by simp⟩
  by_cases hSimple : (walk.map source).Nodup
  · refine ⟨[walk], by simp, ?_⟩
    intro cycle hc
    obtain rfl : cycle = walk := by simpa using hc
    exact ⟨hEmpty, hSimple, start, hClosed⟩
  obtain ⟨front, middle, back, first, second, hWalk, hSource⟩ := repeatedSource source walk hSimple
  let inner := first :: middle
  let outer := front ++ second :: back
  have hWhole : walk = front ++ (inner ++ second :: back) := by
    simpa [inner] using hWalk
  have hSplit := (tracesAppend source target front (inner ++ second :: back) start start).1
    (hWhole ▸ hClosed)
  obtain ⟨entry, hFront, hRest⟩ := hSplit
  obtain ⟨exit, hInner, hBack⟩ :=
    (tracesAppend source target inner (second :: back) entry start).1 hRest
  have he : entry = exit := hInner.1.trans (hSource.trans hBack.1.symm)
  subst exit
  have hOuter : Traces source target outer start start :=
    (tracesAppend source target front (second :: back) start start).2 ⟨entry, hFront, hBack⟩
  have hInnerShort : inner.length < walk.length := by
    simp [hWhole, inner]
    omega
  have hOuterShort : outer.length < walk.length := by
    simp [hWhole, inner, outer]
    omega
  obtain ⟨innerCycles, hInnerPerm, hInnerCycles⟩ := decomposeClosedWalk source target inner entry hInner
  obtain ⟨outerCycles, hOuterPerm, hOuterCycles⟩ := decomposeClosedWalk source target outer start hOuter
  refine ⟨innerCycles ++ outerCycles, ?_, ?_⟩
  · rw [List.flatten_append]
    refine (hInnerPerm.append hOuterPerm).trans ?_
    have hPerm : (inner ++ front).Perm (front ++ inner) := List.perm_append_comm
    simpa only [hWhole, outer, List.append_assoc] using hPerm.append_right (second :: back)
  · intro cycle hc
    rcases List.mem_append.1 hc with hi | ho
    · exact hInnerCycles cycle hi
    · exact hOuterCycles cycle ho
termination_by walk.length

end HarmoniousTrees.WalkCycles
