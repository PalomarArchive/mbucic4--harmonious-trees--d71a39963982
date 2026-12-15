module

public import HarmoniousTrees.Compact.SideActivation
public import HarmoniousTrees.Compact.SideSeedRows
public import HarmoniousTrees.Compact.GraphClosingRound

@[expose] public section

/-! Activate three short side passages and their attached forest as one
graph closing group. -/

namespace HarmoniousTrees.Compact.SidePaths.Place

noncomputable section

open RootedChains TwoRootedChains

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V} {c : ℕ}
  (P : Place parent c)

def seedIndices (c : ℕ) : List (Fin 3 × Fin c) :=
  (Finset.univ : Finset (Fin 3 × Fin c)).toList

def seedKeys : List V := (seedIndices c).map (fun s => P.children s.1 s.2)

def seedRows (c : ℕ) (a b : ℤ) : List RawRow :=
  (seedIndices c).map (fun s => seed c a b s.1 s.2)

theorem seedRows_nodup {a b : ℤ}
    (hOffsets : ∀ i j, 0 < j → j ≤ c → y c a b 0 (i+1) j ≠ y c a b 0 i j) :
    (seedRows c a b).Nodup :=
  (Finset.nodup_toList _).map (seed_injective hOffsets)

theorem seedRows_positive (a b : ℤ) (r : RawRow) (h : r ∈ seedRows c a b) :
    r.coeff.1 = 0 ∧ 0 < r.coeff.2 := by
  obtain ⟨⟨i,j⟩,_,rfl⟩ := List.mem_map.mp h
  exact seed_slope_positive c a b i j

variable {T : SimpleGraph V} {O : RootedOrientation T root}
  {order : List {v : V // v ≠ root}}

def closingGroup (a b : ℤ)
    (hOffsets : ∀ i j, 0 < j → j ≤ c → y c a b 0 (i+1) j ≠ y c a b 0 i j)
    (schedule : O.BoundaryOrderedForest P.seedKeys order) (hOrder : order ≠ []) : ClosingGroup :=
  ClosingForest.group schedule (seedRows c a b) (by simp [seedKeys,seedRows])
    (seedRows_nodup hOffsets) (seedRows_positive a b) hOrder

theorem install_closing_group (old : PartialRows parent root)
    (hActual : ∀ v : {v : V // v ≠ root}, parent v.val = O.parent v)
    (hc : 0 < c) (a b : ℤ)
    (hOffsets : ∀ i j, 0 < j → j ≤ c → y c a b 0 (i+1) j ≠ y c a b 0 i j)
    (schedule : O.BoundaryOrderedForest P.seedKeys order) (hOrder : order ≠ [])
    (w x : ℤ)
    (hUp : ∀ i, P.upper i ∈ old.used ∧ old.value (P.upper i) = p a b i)
    (hLow : ∀ i, P.lower i ∈ old.temporary ∧ old.value (P.lower i) = q c a b i)
    (hLowN : P.lowerVertices.Nodup)
    (hKeyN : P.newVertices.Nodup) (hKeyFresh : ∀ v ∈ P.newVertices, v ∉ old.used)
    (hValN : ((P.sideRows a b x).map Prod.snd).Nodup)
    (hValFresh : ∀ t ∈ (P.sideRows a b x).map Prod.snd, t ∉ old.rows.map Prod.snd)
    (hDistinct : (order.map Subtype.val).Nodup)
    (hNewKeys : ∀ v ∈ order.map Subtype.val, v ∉ old.used ∧ v ∉ P.newVertices)
    (hChainN : ((P.closingGroup a b hOffsets schedule hOrder).chainLabels.map
      (evalRaw w x)).Nodup)
    (hChainFresh : ∀ t ∈ (P.closingGroup a b hOffsets schedule hOrder).chainLabels.map
        (evalRaw w x), t ∉ old.rows.map Prod.snd ∧ t ∉ (P.sideRows a b x).map Prod.snd) :
    ∃ Q : old.Patch, Q.newRows.map Prod.fst = P.newVertices ++ order.map Subtype.val ∧
      Q.newRows.map Prod.snd = (P.sideRows a b x).map Prod.snd ++
        (P.closingGroup a b hOffsets schedule hOrder).chainLabels.map (evalRaw w x) ∧
      Q.restore = P.lowerVertices.toFinset ∧ Q.newTemporary = ∅ ∧
      Q.Transfer [w] [evalRaw w x (P.closingGroup a b hOffsets schedule hOrder).terminal] := by
  obtain ⟨Q,hPreRows,hPreRestore,hPreTemp,hPre⟩ :=
    P.activate old hc a b x hUp hLow hLowN hKeyN hKeyFresh hValN hValFresh
  let g := P.closingGroup a b hOffsets schedule hOrder
  have hSeedLabels : P.seedKeys.map Q.apply.value = (seedRows c a b).map (evalRaw w x) := by
    simp only [seedKeys,seedRows,List.map_map,Function.comp_def]
    apply List.map_congr_left
    rintro ⟨i,j⟩ _
    rw [seed_evaluation]
    exact Q.value_added _ _ (hPreRows.symm ▸ P.sideRows_child_mem a b x i j)
  have hSeedsReady (v : V) (hv : v ∈ P.seedKeys) : v ∈ Q.apply.used := by
    obtain ⟨⟨i,j⟩,_,rfl⟩ := List.mem_map.mp hv
    rw [Q.used_append,hPreRows]
    exact List.mem_append_right _
      (List.mem_map_of_mem (f := Prod.fst) (P.sideRows_child_mem a b x i j))
  have hOrderReady (v : V) (hv : v ∈ order.map Subtype.val) : v ∉ Q.apply.used := by
    rw [Q.used_append,hPreRows,P.row_keys,List.mem_append]
    exact not_or_intro (hNewKeys v hv).1 (hNewKeys v hv).2
  have hValReady (t : ℤ) (ht : t ∈ g.chainLabels.map (evalRaw w x)) :
      t ∉ Q.apply.rows.map Prod.snd := by
    rw [Q.values_append,hPreRows,List.mem_append]
    exact not_or_intro (hChainFresh t ht).1 (hChainFresh t ht).2
  obtain ⟨R,hForestKeys,hForestVals,hRestore,hTemp,hCols⟩ :=
    ClosingForest.exists_forest_patch Q.apply hActual schedule (seedRows c a b) w x
      hSeedLabels hSeedsReady hDistinct hOrderReady hChainN hValReady
  have hTransfer : R.Transfer [w] [evalRaw w x g.terminal] :=
    PartialRows.Patch.forest_transfer R _ w x hRestore hForestVals hCols
  refine ⟨Q.compose R,?_,?_,?_,?_,?_⟩
  · change (Q.newRows ++ R.newRows).map Prod.fst = _
    rw [List.map_append,hForestKeys,hPreRows,P.row_keys]
  · change (Q.newRows ++ R.newRows).map Prod.snd = _
    rw [List.map_append,hForestVals,hPreRows]
    rfl
  · change Q.restore ∪ (R.restore ∩ old.temporary) = _
    rw [hPreRestore,hRestore,Finset.empty_inter,Finset.union_empty]
  · change (Q.newTemporary \ R.restore) ∪ R.newTemporary = _
    rw [hPreTemp,hRestore,hTemp,Finset.sdiff_empty,Finset.union_empty]
  · simpa only [List.nil_append] using PartialRows.Patch.transfer_compose hPre hTransfer

end

end HarmoniousTrees.Compact.SidePaths.Place
