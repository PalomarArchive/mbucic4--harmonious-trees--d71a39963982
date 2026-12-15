module

public import HarmoniousTrees.Compact.TrunkPlaces

@[expose] public section

/-! A chosen 24-edge place is either bare in its interior or supplies a
three-edge segment with a side branch. -/

namespace HarmoniousTrees.Compact

variable {V : Type*}

structure PathPlace (parent : V → V) where
  vertex : Fin 25 → V
  injective : Function.Injective vertex
  step : ∀ i : Fin 24, parent (vertex i.succ) = vertex i.castSucc

namespace PathPlace

variable {parent : V → V} (P : PathPlace parent)

def atPos (i : ℕ) : V := P.vertex ⟨i % 25,Nat.mod_lt i (by decide)⟩

theorem adjacent_positions {i : ℕ} (h : i+1 < 25) :
    parent (P.atPos (i+1)) = P.atPos i := by
  have hi : i < 24 := by omega
  have hP := P.step ⟨i,hi⟩
  change parent (P.vertex ⟨i+1,h⟩) = P.vertex ⟨i,by omega⟩ at hP
  simpa only [atPos,Nat.mod_eq_of_lt h,Nat.mod_eq_of_lt (show i < 25 by omega)] using hP

structure Bare where
  no_side_child : ∀ i, 2 ≤ i → i ≤ 23 → ∀ w, parent w = P.atPos i → w = P.atPos (i+1)

structure Side where
  second : ℕ
  lower_bound : 2 ≤ second
  upper_bound : second ≤ 23
  witness : V
  witness_parent : parent witness = P.atPos second
  witness_off : witness ≠ P.atPos (second+1)

theorem bare_or_side : Nonempty P.Bare ∨ Nonempty P.Side := by
  classical
  by_cases h : ∀ i, 2 ≤ i → i ≤ 23 → ∀ w, parent w = P.atPos i → w = P.atPos (i+1)
  · exact Or.inl ⟨⟨h⟩⟩
  · push Not at h
    obtain ⟨i,hi,h'i,w,hw,h'w⟩ := h
    exact Or.inr ⟨⟨i,hi,h'i,w,hw,h'w⟩⟩

theorem Side.segment {P : PathPlace parent} (S : P.Side) :
    parent (P.atPos (S.second-1)) = P.atPos (S.second-2) ∧
    parent (P.atPos S.second) = P.atPos (S.second-1) ∧
    parent (P.atPos (S.second+1)) = P.atPos S.second := by
  have hLo := S.lower_bound
  have hHi := S.upper_bound
  refine ⟨?_,?_,P.adjacent_positions (by omega)⟩
  · have h := P.adjacent_positions (i := S.second-2) (by omega)
    rwa [show S.second-2+1 = S.second-1 by omega] at h
  · have h := P.adjacent_positions (i := S.second-1) (by omega)
    rwa [show S.second-1+1 = S.second by omega] at h

def middleVertices (start : ℕ) : List V :=
  (List.range 10).map (fun i => P.atPos (start+i+1))

theorem middleVertices_chain {start : ℕ} (hEnd : start+11 < 25) :
    (P.atPos start :: P.middleVertices start ++ [P.atPos (start+11)]).IsChain
      (fun a b => parent b = a) := by
  have hList : P.atPos start :: P.middleVertices start ++ [P.atPos (start+11)] =
      (List.range 12).map (fun i => P.atPos (start+i)) := by
    unfold middleVertices
    have hR : List.range 12 = 0 :: (List.range 10).map (fun i => i+1) ++ [11] := by decide
    rw [hR]
    simp [List.map_map,Function.comp_def,Nat.add_assoc]
  rw [hList,List.isChain_iff_getElem]
  intro i hi
  have hi' : i+1 < 12 := by simpa using hi
  simp only [List.getElem_map,List.getElem_range]
  rw [← Nat.add_assoc]
  exact P.adjacent_positions (by omega)

theorem bare_middle_edge : parent (P.atPos 13) = P.atPos 12 := P.adjacent_positions (by decide)

theorem bare_first_gap :
    (P.atPos 1 :: P.middleVertices 1 ++ [P.atPos 12]).IsChain
      (fun a b => parent b = a) := P.middleVertices_chain (by decide)

theorem bare_second_gap :
    (P.atPos 13 :: P.middleVertices 13 ++ [P.atPos 24]).IsChain
      (fun a b => parent b = a) := P.middleVertices_chain (by decide)

end PathPlace

namespace ParentDepth

variable [Fintype V] [DecidableEq V] (P : ParentDepth V) {D H : Finset V}

noncomputable def concretePlace (hRoot : P.root ∈ P.splitVertices D H) {s : V × ℕ}
    (hs : s ∈ P.pathPlaces hRoot) : PathPlace P.parent := by
  let vertex (j : Fin 25) := P.ancestor (placeEnd s.2-j.val) s.1
  have hEndPoint := (Finset.mem_filter.mp (Finset.mem_filter.mp hs).2.1).1
  have hDepth : 0 < P.depth s.1 :=
    Nat.pos_of_ne_zero (fun e => (Finset.mem_erase.mp hEndPoint).1 (P.eq_root s.1 e))
  have hBound := P.runLength_le_depth hRoot hDepth
  have hEnd := (place_bounds (Finset.mem_filter.mp hs).2.2).2.2
  have hGap : placeEnd s.2 = placeStart s.2+24 := rfl
  refine ⟨vertex,?_,?_⟩
  · intro i j h
    have hI : placeEnd s.2-i.val ≤ P.depth s.1 := by omega
    have hJ : placeEnd s.2-j.val ≤ P.depth s.1 := by omega
    have he := congrArg P.depth h
    change P.depth (P.ancestor _ _) = P.depth (P.ancestor _ _) at he
    rw [P.depth_ancestor hI,P.depth_ancestor hJ] at he
    apply Fin.ext
    have hi := i.isLt
    have hj := j.isLt
    omega
  · intro i
    change P.parent (P.ancestor (placeEnd s.2-(i.val+1)) s.1) =
      P.ancestor (placeEnd s.2-i.val) s.1
    have hi := i.isLt
    rw [← P.ancestor_succ,show placeEnd s.2-(i.val+1)+1 = placeEnd s.2-i.val by omega]

end ParentDepth

end HarmoniousTrees.Compact
