module

public import HarmoniousTrees.Compact.ArrowPatch
public import HarmoniousTrees.Compact.LeastExtension

@[expose] public section

/-! Draw the leaves for a bounded interval from the two available hub
quotas, then install the resulting arrow patch. -/

namespace HarmoniousTrees.Compact

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V}

theorem exists_keys_for_two_shifts (shift : V → ℤ) (positives negatives : List V)
    (hKeys : (positives ++ negatives).Nodup) (wanted : List ℤ)
    {A B : ℤ} (hAB : B ≠ -A)
    (hPos : ∀ v ∈ positives, shift v = B) (hNeg : ∀ v ∈ negatives, shift v = -A)
    (hWanted : ∀ p ∈ wanted, p = B ∨ p = -A)
    (hPosSize : (wanted.filter (fun s => s == B)).length ≤ positives.length)
    (hNegSize : (wanted.filter (fun s => s == -A)).length ≤ negatives.length) :
    ∃ keys : List V, keys.Nodup ∧
      (∀ v ∈ keys, v ∈ positives ∨ v ∈ negatives) ∧
      (keys.map shift).Perm wanted := by
  let first := wanted.filter (fun s => s == B)
  let second := wanted.filter (fun s => s == -A)
  let keys := positives.take first.length ++ negatives.take second.length
  have hN := List.nodup_append.mp hKeys
  have hKey : keys.Nodup := List.nodup_append.mpr
    ⟨hN.1.take,hN.2.1.take,fun v hv w hw he => hN.2.2 v (List.mem_of_mem_take hv) w
      (List.mem_of_mem_take hw) he⟩
  have hP : (positives.take first.length).map shift = first := by
    apply List.ext_getElem
    · have h : first.length ≤ positives.length := hPosSize
      simp [h]
    · intro i hi hj
      have hp : i < (positives.take first.length).length := by simpa using hi
      simp only [List.getElem_map]
      have hP := hPos _ (List.mem_of_mem_take (List.getElem_mem hp))
      have hS : first[i] = B := beq_iff_eq.mp
        ((List.mem_filter.mp (List.getElem_mem hj)).2)
      exact hP.trans hS.symm
  have hN' : (negatives.take second.length).map shift = second := by
    apply List.ext_getElem
    · have h : second.length ≤ negatives.length := hNegSize
      simp [h]
    · intro i hi hj
      have hp : i < (negatives.take second.length).length := by simpa using hi
      simp only [List.getElem_map]
      have hN := hNeg _ (List.mem_of_mem_take (List.getElem_mem hp))
      have hS : second[i] = -A := beq_iff_eq.mp
        ((List.mem_filter.mp (List.getElem_mem hj)).2)
      exact hN.trans hS.symm
  have hSecond : wanted.filter (fun s => !(s == B)) = second := by
    apply List.filter_congr
    intro s hs
    rcases hWanted s hs with rfl | rfl
    · simp [hAB]
    · simp [hAB.symm]
  refine ⟨keys,hKey,?_,?_⟩
  · intro v hv
    exact (List.mem_append.mp hv).imp List.mem_of_mem_take List.mem_of_mem_take
  · change ((positives.take first.length ++ negatives.take second.length).map shift).Perm wanted
    rw [List.map_append,hP,hN',← hSecond]
    exact List.filter_append_perm _ _

namespace PartialRows

theorem install_least_extension (P : PartialRows parent root) {A B z upper p : ℤ}
    (L : LeastExtension A B z upper p) (keys : List V) (hKeys : keys.Nodup)
    (hFresh : ∀ v ∈ keys, v ∉ P.used) (hParents : ∀ v ∈ keys, parent v ∈ P.used)
    (hShift : (keys.map (P.value ∘ parent)).Perm
      (p :: L.arrows.map (fun e => e.2-e.1)))
    (hOld : P.Balanced z) (hBounds : ∀ x ∈ P.rows.map Prod.snd, z ≤ x ∧ x ≤ upper) :
    ∃ Q : P.Patch, (Q.newRows.map Prod.fst).Perm keys ∧
      Q.restore = ∅ ∧ Q.newTemporary = ∅ ∧ Q.apply.Balanced L.least ∧
      ∀ x ∈ Q.apply.rows.map Prod.snd, L.least ≤ x ∧ x ≤ upper+|p|+A*B+1 := by
  let arrows := (L.child,L.child+p) :: L.arrows
  have hShift' : (keys.map (P.value ∘ parent)).Perm (arrows.map (fun e => e.2-e.1)) := by
    simpa [arrows] using hShift
  have hVal : (arrows.map Prod.fst).Nodup := L.nodup
  have hF : ∀ x ∈ arrows.map Prod.fst, x ∉ P.rows.map Prod.snd := by
    intro x hx hOld
    have h := hBounds x hOld
    exact (L.fresh x hx).elim (not_lt_of_ge h.1) (not_lt_of_ge h.2)
  obtain ⟨Q,hK,hVals,hRestore,hTemp,hCols⟩ :=
    P.exists_arrow_patch keys hKeys hFresh hParents arrows hShift' hVal hF
  have hArrow : (L.least :: arrows.map Prod.snd).Perm (z :: arrows.map Prod.fst) := L.balance
  refine ⟨Q,hK,hRestore,hTemp,P.balance_arrow_patch hRestore _ hVals hCols hOld hArrow,?_⟩
  intro x hx
  rw [Q.values_append,hVals] at hx
  rcases List.mem_append.mp hx with h|h
  · have hOld := hBounds x h
    have hLB := L.old_lower
    have hUse := L.uses
    have hNat : (0:ℤ) ≤ L.arrows.length := by positivity
    exact ⟨hLB.trans hOld.1,by omega⟩
  · exact L.new_bounds x h

end PartialRows

end HarmoniousTrees.Compact
