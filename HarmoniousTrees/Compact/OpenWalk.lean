module

public import HarmoniousTrees.WalkCycles
public import HarmoniousTrees.RootedChains
public import Mathlib.Tactic

@[expose] public section

/-! Separating repeated positions of an ordinary exposed-vertex chain. -/

namespace HarmoniousTrees.WalkCycles

variable {E V : Type*}

private theorem repeated_source (source : E → V) (walk : List E)
    (h : ¬(walk.map source).Nodup) :
    ∃ (front middle back : List E) (first second : E),
      walk = front ++ first :: middle ++ second :: back ∧ source first = source second := by
  classical
  induction walk with
  | nil => simp at h
  | cons edge rest ih =>
    by_cases hm : source edge ∈ rest.map source
    · obtain ⟨second, hs, hSource⟩ := List.mem_map.mp hm
      obtain ⟨middle, back, hr⟩ := List.append_of_mem hs
      exact ⟨[], middle, back, edge, second, by simp [hr], hSource.symm⟩
    · obtain ⟨front, middle, back, first, second, hr, hSource⟩ := ih (by simpa [hm] using h)
      exact ⟨edge :: front, middle, back, first, second, by simp [hr], hSource⟩

/-- A walk partitions into a simple path including its final position and
simple cycles. Every original edge occurrence belongs to exactly one part. -/
theorem decompose_open_walk (source target : E → V) (walk : List E) {start finish : V}
    (hWalk : Traces source target walk start finish) :
    ∃ (path : List E) (cycles : List (List E)),
      (path ++ cycles.flatten).Perm walk ∧ Traces source target path start finish ∧
      (path.map source ++ [finish]).Nodup ∧
      ∀ cycle ∈ cycles, cycle ≠ [] ∧ (cycle.map source).Nodup ∧
        ∃ root, Traces source target cycle root root := by
  classical
  by_cases hSources : (walk.map source).Nodup
  · by_cases hFinish : finish ∈ walk.map source
    · obtain ⟨e, he, hEntry⟩ := List.mem_map.mp hFinish
      obtain ⟨front,back,heq⟩ := List.append_of_mem he
      have ⟨mid,hFront,hBack⟩ :=
        (tracesAppend source target front (e :: back) start finish).mp (heq ▸ hWalk)
      have hm : mid = finish := hBack.1.trans hEntry
      subst mid
      obtain ⟨parts,hPerm,hParts⟩ := decomposeClosedWalk source target (e :: back) finish hBack
      have hNodup : (front.map source ++ [finish]).Nodup := by
        have h := hSources
        rw [heq,List.map_append,List.nodup_append] at h
        refine List.nodup_append.mpr ⟨h.1, by simp,?_⟩
        intro a ha b hb hab
        subst b
        exact h.2.2 a ha a (by simp [List.mem_cons,hEntry,List.mem_singleton.mp hb]) rfl
      exact ⟨front,parts,(hPerm.append_left front).trans (.of_eq heq.symm),hFront,hNodup,hParts⟩
    · refine ⟨walk,[],by simp,hWalk,List.nodup_append.mpr ⟨hSources,by simp,?_⟩,by simp⟩
      intro a ha b hb hab
      have hb' : b = finish := List.mem_singleton.mp hb
      exact hFinish ((hab.trans hb') ▸ ha)
  · obtain ⟨front,middle,back,first,second,hSplit,hSame⟩ := repeated_source source walk hSources
    let inner := first :: middle
    let suffix := second :: back
    let outer := front ++ suffix
    have hEq : walk = front ++ (inner ++ suffix) := by simpa [inner,suffix] using hSplit
    obtain ⟨entry,hFront,hRest⟩ :=
      (tracesAppend source target front (inner ++ suffix) start finish).mp (hEq ▸ hWalk)
    obtain ⟨exit,hInner,hSuffix⟩ :=
      (tracesAppend source target inner suffix entry finish).mp hRest
    have hClose : entry = exit := hInner.1.trans (hSame.trans hSuffix.1.symm)
    subst exit
    have hOuter : Traces source target outer start finish :=
      (tracesAppend source target front suffix start finish).mpr ⟨entry,hFront,hSuffix⟩
    have hShort : outer.length < walk.length := by simp [hEq,outer,inner]
    obtain ⟨path,outerParts,hOuterPerm,hPath,hPathN,hOuterParts⟩ :=
      decompose_open_walk source target outer hOuter
    obtain ⟨innerParts,hInnerPerm,hInnerParts⟩ :=
      decomposeClosedWalk source target inner entry hInner
    refine ⟨path,outerParts ++ innerParts,?_,hPath,hPathN,?_⟩
    · rw [List.flatten_append,← List.append_assoc]
      apply (hOuterPerm.append hInnerPerm).trans
      rw [hEq]
      simpa only [outer,List.append_assoc] using (List.perm_append_comm (l₁ := suffix) (l₂ := inner)).append_left front
    · intro cycle hc
      rcases List.mem_append.mp hc with hc | hc
      · exact hOuterParts cycle hc
      · exact hInnerParts cycle hc
termination_by walk.length

end HarmoniousTrees.WalkCycles

namespace HarmoniousTrees.Compact

open RootedChains WalkCycles

def shiftEdges (w : ℤ) : List ℤ → List (ℤ × ℤ)
  | [] => []
  | d :: rest => (w,w+d) :: shiftEdges (w+d) rest

def stepShifts (rows : List (ℤ × ℤ)) : List ℤ := rows.map (fun e => e.2-e.1)

theorem stepShifts_shiftEdges (w : ℤ) (steps : List ℤ) :
    stepShifts (shiftEdges w steps) = steps := by
  induction steps generalizing w with
  | nil => rfl
  | cons d rest ih =>
    change (w+d-w) :: stepShifts (shiftEdges (w+d) rest) = d :: rest
    rw [ih]
    simp

theorem shiftEdges_trace (w : ℤ) (steps : List ℤ) :
    Traces Prod.fst Prod.snd (shiftEdges w steps) w (output Int.add w steps) := by
  induction steps generalizing w with
  | nil => rfl
  | cons d rest ih => exact ⟨rfl,ih (w+d)⟩

theorem traces_stepShifts {rows : List (ℤ × ℤ)} {w z : ℤ}
    (h : Traces Prod.fst Prod.snd rows w z) :
    labels Int.add w (stepShifts rows) = rows.map Prod.fst ∧
    output Int.add w (stepShifts rows) = z := by
  induction rows generalizing w with
  | nil => exact ⟨rfl,h⟩
  | cons p rest ih =>
    rcases p with ⟨a,b⟩
    rcases h with ⟨rfl,h⟩
    obtain ⟨hl,ho⟩ := ih h
    exact ⟨by simpa [stepShifts,labels] using hl, by simpa [stepShifts,output] using ho⟩

private theorem flatten_map_stepShifts (cycles : List (List (ℤ × ℤ))) :
    (cycles.map stepShifts).flatten = stepShifts cycles.flatten := by
  induction cycles with
  | nil => rfl
  | cons cycle rest ih =>
    change stepShifts cycle ++ (rest.map stepShifts).flatten = stepShifts (cycle ++ rest.flatten)
    rw [ih]
    exact List.map_append.symm

/-- The original shift occurrences can be allocated to simple neutral cycles
and one simple path, preserving the path's final displacement. -/
theorem exists_simple_shift_chains (steps : List ℤ) :
    ∃ (path : List ℤ) (cycles : List (List ℤ)),
      (path ++ cycles.flatten).Perm steps ∧
      output Int.add 0 path = output Int.add 0 steps ∧
      (labels Int.add 0 path ++ [output Int.add 0 steps]).Nodup ∧
      ∀ cycle ∈ cycles, cycle ≠ [] ∧
        ∃ w : ℤ, output Int.add w cycle = w ∧ (labels Int.add w cycle).Nodup := by
  obtain ⟨P,C,hPerm,hTr,hP,hC⟩ :=
    decompose_open_walk Prod.fst Prod.snd (shiftEdges 0 steps) (shiftEdges_trace 0 steps)
  obtain ⟨hLabels,hOutput⟩ := traces_stepShifts hTr
  refine ⟨stepShifts P,C.map stepShifts,?_,hOutput,hLabels ▸ hP,?_⟩
  · rw [flatten_map_stepShifts]
    have h : (stepShifts (P ++ C.flatten)).Perm (stepShifts (shiftEdges 0 steps)) := by
      unfold stepShifts
      exact hPerm.map (fun e : ℤ × ℤ => e.2-e.1)
    rw [stepShifts_shiftEdges] at h
    simpa only [stepShifts,List.map_append] using h
  · intro cycle hc
    obtain ⟨c,hc',rfl⟩ := List.mem_map.mp hc
    obtain ⟨hn,hd,w,hw⟩ := hC c hc'
    obtain ⟨hl,ho⟩ := traces_stepShifts hw
    exact ⟨by simpa [stepShifts] using hn,w,ho,hl ▸ hd⟩

end HarmoniousTrees.Compact
