module

public import HarmoniousTrees.Compact.RestoreGap

@[expose] public section

/-! Assign chosen boundary labels as temporary zero edges. -/

namespace HarmoniousTrees.Compact.PartialRows

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V}

theorem exists_temporary_rows (P : PartialRows parent root) (rows : List (V × ℤ))
    (hKeyN : (rows.map Prod.fst).Nodup) (hValN : (rows.map Prod.snd).Nodup)
    (hFresh : ∀ v ∈ rows.map Prod.fst, v ∉ P.used)
    (hVals : ∀ a ∈ rows.map Prod.snd, a ∉ P.rows.map Prod.snd) :
    ∃ Q : P.Patch, Q.newRows = rows ∧ Q.restore = ∅ ∧
      Q.newTemporary = (rows.map Prod.fst).toFinset ∧ Q.Transfer [] [] := by
  let Q : P.Patch := ⟨rows,∅,(rows.map Prod.fst).toFinset,hKeyN,hValN,hFresh,hVals,
    Finset.empty_subset _,fun _ h => (Finset.notMem_empty _ h).elim,
    fun _ h => List.mem_toFinset.mp h,fun _ h hn => (hn (List.mem_toFinset.mpr h)).elim⟩
  refine ⟨Q,rfl,rfl,rfl,?_⟩
  have hEmpty : Q.restoredChildren = [] := by simp [Patch.restoredChildren,Q]
  have hC : (rows.map Prod.fst).map Q.apply.colour = rows.map Prod.snd := by
    rw [List.map_map]
    apply List.map_congr_left
    rintro ⟨v,a⟩ hv
    change Q.apply.colour v = a
    have ht : v ∈ Q.newTemporary := List.mem_toFinset.mpr (List.mem_map_of_mem hv)
    exact (Q.new_temporary_colour ht).trans (Q.value_added _ _ hv)
  change ([] ++ (Q.restoredChildren ++ rows.map Prod.fst).map Q.apply.colour).Perm
    (Q.restoredChildren.map P.colour ++ rows.map Prod.snd ++ [])
  simp only [hEmpty,List.nil_append,List.map_nil,List.append_nil,hC,List.Perm.refl]

theorem exists_fresh_temporary_rows (P : PartialRows parent root) (keys : List V)
    (hKeys : keys.Nodup) (hFresh : ∀ v ∈ keys, v ∉ P.used) (reserve : Finset ℤ) :
    ∃ Q : P.Patch, Q.newRows.map Prod.fst = keys ∧ Q.restore = ∅ ∧
      Q.newTemporary = keys.toFinset ∧ Q.Transfer [] [] ∧
      ∀ a ∈ Q.newRows.map Prod.snd, a ∉ reserve ∧
        0 < a ∧ a ≤ (((P.rows.map Prod.snd).toFinset.card+reserve.card+keys.length : ℕ) : ℤ) := by
  classical
  let N := (P.rows.map Prod.snd).toFinset.card+reserve.card+keys.length
  let choices := Finset.Icc 1 (N:ℤ)
  let avoid := (P.rows.map Prod.snd).toFinset ∪ reserve
  have hCard : choices.card = N := positive_interval_card _
  have hAvoid : avoid.card ≤ (P.rows.map Prod.snd).toFinset.card+reserve.card := Finset.card_union_le _ _
  have hHave : keys.length ≤ (choices \ avoid).card := by
    have hc := Finset.card_sdiff_add_card_inter choices avoid
    have ha := Finset.card_le_card (Finset.inter_subset_right (s₁ := choices) (s₂ := avoid))
    dsimp [N] at hCard
    omega
  obtain ⟨labels,hSub,hSize⟩ := Finset.exists_subset_card_eq hHave
  let vals := labels.toList
  have hLen : vals.length = keys.length := by simpa only [vals,Finset.length_toList] using hSize
  let rows := keys.zip vals
  have hk : rows.map Prod.fst = keys := List.map_fst_zip hLen.ge
  have hv : rows.map Prod.snd = vals := List.map_snd_zip hLen.le
  have hOk (z : ℤ) (hz : z ∈ vals) : z ∈ choices ∧ z ∉ avoid :=
    Finset.mem_sdiff.mp (hSub (Finset.mem_toList.mp hz))
  obtain ⟨Q,hR,hRest,hTemp,hTransfer⟩ := P.exists_temporary_rows rows (hk.symm ▸ hKeys)
    (hv.symm ▸ labels.nodup_toList) (fun v h => hFresh v (hk ▸ h))
    (fun z hz h => (hOk z (hv ▸ hz)).2 (Finset.mem_union_left _ (List.mem_toFinset.mpr h)))
  refine ⟨Q,(congrArg (List.map Prod.fst) hR).trans hk,hRest,?_,hTransfer,?_⟩
  · rwa [hk] at hTemp
  · intro z hz
    rw [hR,hv] at hz
    obtain ⟨hc,ha⟩ := hOk z hz
    have hi := Finset.mem_Icc.mp hc
    exact ⟨fun he => ha (Finset.mem_union_right _ he),by omega,hi.2⟩

end HarmoniousTrees.Compact.PartialRows
