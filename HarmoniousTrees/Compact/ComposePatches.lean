module

public import HarmoniousTrees.Compact.PartialRows

@[expose] public section

/-! Compose consecutive patches before checking their global colour
balance. A temporary edge introduced by one patch may be restored by the
next. -/

namespace HarmoniousTrees.Compact.PartialRows.Patch

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V}
  {P : PartialRows parent root} (Q : P.Patch) (R : Q.apply.Patch)

theorem used_apply : Q.apply.used = P.used ++ Q.newRows.map Prod.fst := by
  simp [PartialRows.used,apply]

def compose : P.Patch where
  newRows := Q.newRows ++ R.newRows
  restore := Q.restore ∪ (R.restore ∩ P.temporary)
  newTemporary := (Q.newTemporary \ R.restore) ∪ R.newTemporary
  new_keys_nodup := by
    rw [List.map_append]
    refine List.nodup_append.mpr ⟨Q.new_keys_nodup,R.new_keys_nodup,?_⟩
    intro u hu v hv he
    subst v
    exact R.fresh_keys u hv (by rw [Q.used_apply]; exact List.mem_append_right _ hu)
  new_values_nodup := by
    rw [List.map_append]
    refine List.nodup_append.mpr ⟨Q.new_values_nodup,R.new_values_nodup,?_⟩
    intro u hu v hv he
    subst v
    exact R.fresh_values u hv (by
      change u ∈ (P.rows ++ Q.newRows).map Prod.snd
      rw [List.map_append]
      exact List.mem_append_right _ hu)
  fresh_keys := by
    intro v hv
    rw [List.map_append] at hv
    rcases List.mem_append.mp hv with h|h
    · exact Q.fresh_keys v h
    · intro he
      exact R.fresh_keys v h (by rw [Q.used_apply]; exact List.mem_append_left _ he)
  fresh_values := by
    intro y hy
    rw [List.map_append] at hy
    rcases List.mem_append.mp hy with h|h
    · exact Q.fresh_values y h
    · intro he
      apply R.fresh_values y h
      change y ∈ (P.rows ++ Q.newRows).map Prod.snd
      rw [List.map_append]
      exact List.mem_append_left _ he
  restore_subset := Finset.union_subset Q.restore_subset Finset.inter_subset_right
  restored_parent := by
    intro v hv
    rw [List.map_append,← List.append_assoc]
    rcases Finset.mem_union.mp hv with h|h
    · exact List.mem_append_left _ (Q.restored_parent v h)
    · simpa only [Q.used_apply] using R.restored_parent v (Finset.mem_inter.mp h).1
  new_temp_used := by
    intro v hv
    rw [List.map_append]
    rcases Finset.mem_union.mp hv with h|h
    · exact List.mem_append_left _ (Q.new_temp_used v (Finset.mem_sdiff.mp h).1)
    · exact List.mem_append_right _ (R.new_temp_used v h)
  new_parent_used := by
    intro v hv hn
    rw [List.map_append] at hv ⊢
    rw [← List.append_assoc]
    rcases List.mem_append.mp hv with hv|hv
    · by_cases hr : v ∈ R.restore
      · simpa only [Q.used_apply] using R.restored_parent v hr
      · have hQ : v ∉ Q.newTemporary := fun h => hn (Finset.mem_union_left _
          (Finset.mem_sdiff.mpr ⟨h,hr⟩))
        exact List.mem_append_left _ (Q.new_parent_used v hv hQ)
    · have hR : v ∉ R.newTemporary := fun h => hn (Finset.mem_union_right _ h)
      simpa only [Q.used_apply] using R.new_parent_used v hv hR

theorem compose_rows : (Q.compose R).apply.rows = R.apply.rows := by
  change P.rows ++ (Q.newRows ++ R.newRows) = (P.rows ++ Q.newRows) ++ R.newRows
  exact (List.append_assoc _ _ _).symm

theorem compose_temporary : (Q.compose R).apply.temporary = R.apply.temporary := by
  ext v
  simp only [compose,apply,Finset.mem_union,Finset.mem_sdiff,Finset.mem_inter]
  tauto

theorem compose_apply : (Q.compose R).apply = R.apply := by
  have hRows := Q.compose_rows R
  have hTemp := Q.compose_temporary R
  cases h₁ : (Q.compose R).apply
  cases h₂ : R.apply
  rw [h₁,h₂] at hRows hTemp
  cases hRows
  cases hTemp
  rfl

end HarmoniousTrees.Compact.PartialRows.Patch
