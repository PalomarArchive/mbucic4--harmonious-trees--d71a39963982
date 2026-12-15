module

public import HarmoniousTrees.Compact.TrunkRuns

@[expose] public section

/-! Enumerate every unassigned interior vertex between two marked
positions of a split trunk path. -/

namespace HarmoniousTrees.Compact.ParentDepth

variable {V : Type*} [Fintype V] [DecidableEq V] (P : ParentDepth V)

def gapMiddle (endpoint : V) (lower upper : ℕ) : List V :=
  (List.range (upper-lower-1)).map (fun i => P.ancestor (upper-1-i) endpoint)

@[simp] theorem gapMiddle_length (endpoint : V) (lower upper : ℕ) :
    (P.gapMiddle endpoint lower upper).length = upper-lower-1 := by simp [gapMiddle]

theorem gapMiddle_mem {endpoint v : V} {lower upper : ℕ} :
    v ∈ P.gapMiddle endpoint lower upper ↔
      ∃ i, lower < i ∧ i < upper ∧ P.ancestor i endpoint = v := by
  simp only [gapMiddle,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨upper-1-i,by omega,by omega,rfl⟩
  · rintro ⟨i,hi,hj,rfl⟩
    refine ⟨upper-1-i,by omega,?_⟩
    rw [show upper-1-(upper-1-i) = i by omega]

theorem gapMiddle_nodup {endpoint : V} {lower upper : ℕ} (hd : upper ≤ P.depth endpoint) :
    (P.gapMiddle endpoint lower upper).Nodup := by
  apply List.Nodup.map_on _ List.nodup_range
  intro i hi j hj h
  have hi' := List.mem_range.mp hi
  have hj' := List.mem_range.mp hj
  have he := congrArg P.depth h
  rw [P.depth_ancestor (by omega),P.depth_ancestor (by omega)] at he
  omega

theorem gapMiddle_chain {endpoint : V} {lower upper : ℕ} (hlu : lower < upper) :
    (P.ancestor upper endpoint :: P.gapMiddle endpoint lower upper ++ [P.ancestor lower endpoint]).IsChain
      (fun a b => P.parent b = a) := by
  let len := upper-lower
  let idx := fun i => P.ancestor (upper-i) endpoint
  have hCentre : P.gapMiddle endpoint lower upper =
      (List.range (len-1)).map (fun i => idx (i+1)) := by
    apply List.map_congr_left
    intro i hi
    simp only [idx]
    rw [show upper-1-i = upper-(i+1) by omega]
  have h₂ : (List.range (len+1)).map idx =
      P.ancestor upper endpoint :: P.gapMiddle endpoint lower upper ++
        [P.ancestor lower endpoint] := by
    have hLen : len-1+1 = len := by dsimp [len]; omega
    have hPrefix : List.range len = 0 :: (List.range (len-1)).map (fun i => i+1) := by
      conv_lhs => rw [← hLen]
      exact List.range_succ_eq_map
    conv_lhs => rw [List.range_succ,List.map_append,hPrefix]
    simp only [List.map_append,List.map_cons,List.map_nil,List.map_map,Function.comp_def]
    rw [hCentre]
    simp only [idx,Nat.sub_zero,List.cons_append]
    rw [show upper-len = lower by dsimp [len]; omega]
  rw [← h₂,List.isChain_iff_getElem]
  intro i hi
  have hI : i+1 < len+1 := by simpa using hi
  simp only [List.getElem_map,List.getElem_range,idx]
  rw [← P.ancestor_succ,show upper-(i+1)+1 = upper-i by dsimp [len] at *; omega]

theorem gapMiddle_disjoint {endpoint : V} {l₁ u₁ l₂ u₂ : ℕ}
    (hBefore : u₁ ≤ l₂) (hDepth : u₂ ≤ P.depth endpoint) :
    (P.gapMiddle endpoint l₁ u₁).Disjoint (P.gapMiddle endpoint l₂ u₂) := by
  intro v hv hw
  obtain ⟨i,hil,hiu,hi⟩ := P.gapMiddle_mem.mp hv
  obtain ⟨j,hjl,hju,hj⟩ := P.gapMiddle_mem.mp hw
  have he := congrArg P.depth (hi.trans hj.symm)
  rw [P.depth_ancestor (by omega),P.depth_ancestor (by omega)] at he
  omega

end HarmoniousTrees.Compact.ParentDepth
