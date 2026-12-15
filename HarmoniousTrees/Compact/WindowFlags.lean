module

public import HarmoniousTrees.Compact.PreparedRepair

@[expose] public section

/-! Remove temporary flags on actual children of zero, while keeping
the lower endpoints of selected subpaths pending. -/

namespace HarmoniousTrees.Compact.PartialRows

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V}

def keepFlags (P : PartialRows parent root) (flags : Finset V) (hSub : flags ⊆ P.temporary)
    (hRoot : ∀ v ∈ P.temporary, v ∉ flags → parent v = root) : PartialRows parent root where
  rows := P.rows
  temporary := flags
  keys_nodup := P.keys_nodup
  values_nodup := P.values_nodup
  root_row := P.root_row
  temporary_used := fun v hv => P.temporary_used _ (hSub hv)
  parent_used := by
    intro v hv hn h
    by_cases ht : v ∈ P.temporary
    · rw [hRoot v ht h]
      exact P.root_used
    · exact P.parent_used v hv hn ht

theorem keepFlags_balance (P : PartialRows parent root) (flags : Finset V) (hSub : flags ⊆ P.temporary)
    (hRoot : ∀ v ∈ P.temporary, v ∉ flags → parent v = root)
    {z : ℤ} (hP : P.Balanced z) : (P.keepFlags flags hSub hRoot).Balanced z := by
  have he : (P.keepFlags flags hSub hRoot).colour = P.colour := by
    funext v
    change (if v ∈ flags then P.value v else P.value v + P.value (parent v)) = _
    by_cases h : v ∈ flags
    · simp [colour,h,hSub h]
    by_cases hv : v ∈ P.temporary
    · simp [colour,h,hv,hRoot _ hv h,P.root_value]
    · simp [colour,h,hv]
  unfold Balanced colours
  rw [he]
  exact hP

end HarmoniousTrees.Compact.PartialRows
