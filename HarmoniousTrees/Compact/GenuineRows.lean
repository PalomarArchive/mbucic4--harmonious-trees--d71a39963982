module

public import HarmoniousTrees.Compact.PreparedRepair

@[expose] public section

/-! A temporary edge whose actual parent already has value zero is genuine.
Clearing all such flags preserves both the labels and the colour multiset. -/

namespace HarmoniousTrees.Compact.PartialRows

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V}

def genuine (P : PartialRows parent root) (h : ∀ v ∈ P.temporary, parent v = root) :
    PartialRows parent root where
  rows := P.rows
  temporary := ∅
  keys_nodup := P.keys_nodup
  values_nodup := P.values_nodup
  root_row := P.root_row
  temporary_used := by simp
  parent_used := by
    intro v hv hn _
    by_cases ht : v ∈ P.temporary
    · rw [h v ht]
      exact P.root_used
    · exact P.parent_used v hv hn ht

theorem genuine_balance (P : PartialRows parent root) (h : ∀ v ∈ P.temporary, parent v = root)
    {z : ℤ} (hb : P.Balanced z) : (P.genuine h).Balanced z := by
  have he : (P.genuine h).colour = P.colour := by
    funext v
    change (if v ∈ (∅ : Finset V) then P.value v else P.value v + P.value (parent v)) = _
    by_cases hv : v ∈ P.temporary
    · simp [colour,hv,h _ hv,P.root_value]
    · simp [colour,hv]
  unfold Balanced colours
  rw [he]
  exact hb

end HarmoniousTrees.Compact.PartialRows
