module

public import HarmoniousTrees.Compact.RestoreGap

@[expose] public section

/-! Restore both actual bridges around an already assigned middle edge. -/

namespace HarmoniousTrees.Compact.PartialRows

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V}

theorem restore_repair_bridges (P : PartialRows parent root)
    {upper lower head child : V} (left right : List V)
    (hKeys : (left ++ right).Nodup)
    (hL : ∀ v ∈ left ++ right, v ∉ P.used)
    (hlLen : left.length = 10) (hrLen : right.length = 10)
    (hUpper : upper ∈ P.used) (hLower : lower ∈ P.temporary)
    (hHead : head ∈ P.temporary) (hChild : child ∈ P.used) (hNe : lower ≠ head)
    (hU₀ : P.value upper ≠ 0) (hL₀ : P.value lower ≠ 0)
    (hH₀ : P.value head ≠ 0) (hC₀ : P.value child ≠ 0)
    (hLeft : (upper :: left ++ [head]).IsChain (fun a b => parent b = a))
    (hRight : (child :: right ++ [lower]).IsChain (fun a b => parent b = a))
    (reserve : Finset ℤ) :
    ∃ Q : P.Patch, Q.newRows.map Prod.fst = left ++ right ∧ Q.restore = {head,lower} ∧
      Q.newTemporary = ∅ ∧ Q.Transfer [] [] ∧
      ∀ y ∈ Q.newRows.map Prod.snd, y ∉ reserve ∧
        |y| ≤ 5*((20*(20+(P.rows.map Prod.snd).toFinset.card+reserve.card)+1 : ℕ) : ℤ) +
          6*(|P.value upper|+|P.value lower|+|P.value head|+|P.value child|) := by
  have hN := List.nodup_append.mp hKeys
  obtain ⟨L,hLK,hLR,hLT,hLTransfer,hLBound⟩ :=
    P.exists_restore_short_gap_transfer left hN.1 (fun v hv => hL v (List.mem_append_left _ hv))
      hUpper hHead hU₀ hH₀ hLeft hlLen reserve
  have hRightFresh (v : V) (hv : v ∈ right) : v ∉ L.apply.used := by
    rw [L.used_append,hLK,List.mem_append]
    exact not_or_intro (hL v (List.mem_append_right _ hv)) (fun h => hN.2.2 v h v hv rfl)
  have hLowerUsed := (P.temporary_used lower hLower).1
  have hLowerTemp : lower ∈ L.apply.temporary := by
    change lower ∈ (P.temporary \ L.restore) ∪ L.newTemporary
    rw [hLR,hLT,Finset.union_empty,Finset.mem_sdiff,Finset.mem_singleton]
    exact ⟨hLower,hNe⟩
  have hChildUsed : child ∈ L.apply.used := by
    rw [L.used_append]
    exact List.mem_append_left _ hChild
  obtain ⟨R,hRK,hRR,hRT,hRTransfer,hRBound⟩ := L.apply.exists_restore_short_gap_transfer right
    hN.2.1 hRightFresh hChildUsed hLowerTemp ((L.value_kept _ hChild).symm ▸ hC₀)
    ((L.value_kept _ hLowerUsed).symm ▸ hL₀) hRight hrLen reserve
  have hValueCard (W : PartialRows parent root) :
      (W.rows.map Prod.snd).toFinset.card = W.used.length := by
    rw [List.toFinset_card_of_nodup W.values_nodup]
    simp [PartialRows.used]
  have hCard : (L.apply.rows.map Prod.snd).toFinset.card =
      (P.rows.map Prod.snd).toFinset.card+10 := by
    rw [hValueCard,hValueCard,L.used_append,hLK,List.length_append,hlLen]
  refine ⟨L.compose R,?_,?_,?_,?_,?_⟩
  · change (L.newRows ++ R.newRows).map Prod.fst = _
    rw [List.map_append,hLK,hRK]
  · change L.restore ∪ (R.restore ∩ P.temporary) = _
    rw [hLR,hRR,Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hLower)]
    ext v
    simp
  · change (L.newTemporary \ R.restore) ∪ R.newTemporary = _
    simp [hLT,hRT]
  · exact Patch.transfer_compose hLTransfer hRTransfer
  · intro y hy
    change y ∈ (L.newRows ++ R.newRows).map Prod.snd at hy
    rw [List.map_append,List.mem_append] at hy
    rcases hy with hy|hy
    · obtain ⟨hFresh,hBound⟩ := hLBound y hy
      refine ⟨hFresh,hBound.trans ?_⟩
      push_cast
      linarith [abs_nonneg (P.value lower),abs_nonneg (P.value child)]
    · obtain ⟨hFresh,hBound⟩ := hRBound y hy
      rw [hCard,L.value_kept _ hChild,L.value_kept _ hLowerUsed] at hBound
      refine ⟨hFresh,hBound.trans ?_⟩
      push_cast
      linarith [abs_nonneg (P.value upper),abs_nonneg (P.value head)]

end HarmoniousTrees.Compact.PartialRows
