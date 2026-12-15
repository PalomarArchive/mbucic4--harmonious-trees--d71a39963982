module

public import HarmoniousTrees.Compact.IntervalPlaces
public import HarmoniousTrees.Compact.PreparedBare

@[expose] public section

/-! A concrete 24-edge place supplies the vertices and two bridges of
the bare gadget. -/

namespace HarmoniousTrees.Compact.PathPlace

variable {V : Type*} {parent : V → V} (P : PathPlace parent)

theorem atPos_injective {i j : ℕ} (hi : i < 25) (hj : j < 25)
    (h : P.atPos i = P.atPos j) : i = j := by
  have hFin := P.injective h
  simpa only [atPos,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] using congrArg Fin.val hFin

def bareInternal : List V := [P.atPos 12,P.atPos 13] ++ P.middleVertices 1 ++ P.middleVertices 13

theorem bareInternal_perm :
    P.bareInternal.Perm ((List.range 22).map (fun i => P.atPos (i+2))) := by
  have hIndex : ([12,13] ++ (List.range 10).map (fun i => 1+i+1) ++
    (List.range 10).map (fun i => 13+i+1)).Perm ((List.range 22).map (fun i => i+2)) := by decide
  simpa only [bareInternal,middleVertices,List.map_append,List.map_cons,List.map_nil,List.map_map,
    Function.comp_def] using hIndex.map P.atPos

theorem bareInternal_nodup : P.bareInternal.Nodup := by
  apply P.bareInternal_perm.nodup_iff.mpr
  apply List.Nodup.map_on _ List.nodup_range
  intro i hi j hj he
  have hI := List.mem_range.mp hi
  have hJ := List.mem_range.mp hj
  have hEq := P.atPos_injective (by omega) (by omega) he
  omega

theorem mem_bareInternal {v : V} :
    v ∈ P.bareInternal ↔ ∃ i, 2 ≤ i ∧ i ≤ 23 ∧ P.atPos i = v := by
  rw [P.bareInternal_perm.mem_iff,List.mem_map]
  constructor
  · rintro ⟨i,hi,rfl⟩
    refine ⟨i+2,by omega,?_,rfl⟩
    have := List.mem_range.mp hi
    omega
  · rintro ⟨i,hi,hj,rfl⟩
    refine ⟨i-2,List.mem_range.mpr (by omega),?_⟩
    rw [Nat.sub_add_cancel hi]

def prepareBare [DecidableEq V] {root : V} (old : PartialRows parent root)
    (hp : P.atPos 1 ∈ old.used) (hq : P.atPos 24 ∈ old.used)
    (hp₀ : old.value (P.atPos 1) ≠ 0) (hq₀ : old.value (P.atPos 24) ≠ 0) :
    PreparedClosing old :=
  old.prepareBareClosing (P.middleVertices 1) (P.middleVertices 13) P.bareInternal_nodup
    (by simp [middleVertices]) (by simp [middleVertices]) hp hq hp₀ hq₀
    P.bare_middle_edge P.bare_first_gap P.bare_second_gap

end HarmoniousTrees.Compact.PathPlace
