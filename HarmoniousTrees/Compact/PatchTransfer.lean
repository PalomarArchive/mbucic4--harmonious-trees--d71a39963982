module

public import HarmoniousTrees.Compact.MergePatches
public import HarmoniousTrees.Compact.ComposePatches

@[expose] public section

/-! Keep track of open chain endpoints while several graph patches are
assembled into one neutral closing round. -/

namespace HarmoniousTrees.Compact.PartialRows.Patch

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V}
  {P : PartialRows parent root}

def Transfer (Q : P.Patch) (input output : List ℤ) : Prop :=
  (input ++ Q.support.map Q.apply.colour).Perm
    (Q.restoredChildren.map P.colour ++ Q.newRows.map Prod.snd ++ output)

theorem transfer_merge {Q R : P.Patch} (H : Compatible Q R)
    {input₁ input₂ output₁ output₂ : List ℤ}
    (hQ : Q.Transfer input₁ output₁) (hR : R.Transfer input₂ output₂) :
    (Q.merge R H).Transfer (input₁ ++ input₂) (output₁ ++ output₂) := by
  apply List.perm_iff_count.mpr
  intro a
  have h₁ := List.perm_iff_count.mp hQ a
  have h₂ := List.perm_iff_count.mp hR a
  have hNew := List.perm_iff_count.mp (Q.merge_support_colours R H) a
  have hOld := List.perm_iff_count.mp ((Q.merge_restored_children R H).map P.colour) a
  simp only [List.count_append,List.map_append] at h₁ h₂ hNew hOld
  have hVal : (Q.merge R H).newRows.map Prod.snd =
      Q.newRows.map Prod.snd ++ R.newRows.map Prod.snd := List.map_append
  simp only [List.count_append,hVal]
  omega

theorem Transfer.balance {Q : P.Patch} {input output : List ℤ}
    (h : Q.Transfer input output) {missing missing' : ℤ} (hP : P.Balanced missing)
    (hEnds : (missing' :: output).Perm (missing :: input)) : Q.apply.Balanced missing' := by
  apply Q.balance hP
  apply List.perm_iff_count.mpr
  intro a
  have h₁ := List.perm_iff_count.mp h a
  have h₂ := List.perm_iff_count.mp hEnds a
  simp only [List.count_append,List.count_cons,support] at h₁ h₂ ⊢
  omega

theorem transfer_from_lists {Q : P.Patch} {input output rows cols restored : List ℤ}
    (hRows : (Q.newRows.map Prod.snd).Perm rows)
    (hCols : (Q.support.map Q.apply.colour).Perm cols)
    (hRestore : (Q.restoredChildren.map P.colour).Perm restored)
    (hBalance : (input ++ cols).Perm (restored ++ rows ++ output)) :
    Q.Transfer input output :=
  (hCols.append_left input).trans (hBalance.trans ((hRestore.symm.append hRows.symm).append_right output))

theorem transfer_iff_global (Q : P.Patch) (input output : List ℤ) :
    Q.Transfer input output ↔
      (input ++ Q.apply.colours ++ P.rows.map Prod.snd).Perm
        (P.colours ++ Q.apply.rows.map Prod.snd ++ output) := by
  unfold Transfer
  simp only [List.perm_iff_count]
  constructor <;> intro h a
  all_goals
    have hOld := List.perm_iff_count.mp Q.old_colours_split a
    have hNew := List.perm_iff_count.mp Q.new_colours_split a
    have hH := h a
    simp only [List.count_append,Q.values_append,support] at hOld hNew hH ⊢
    omega

theorem transfer_compose {Q : P.Patch} {R : Q.apply.Patch}
    {input₁ input₂ output₁ output₂ : List ℤ}
    (hQ : Q.Transfer input₁ output₁) (hR : R.Transfer input₂ output₂) :
    (Q.compose R).Transfer (input₁ ++ input₂) (output₁ ++ output₂) := by
  rw [transfer_iff_global] at hQ hR ⊢
  rw [Q.compose_apply R]
  apply List.perm_iff_count.mpr
  intro a
  have h₁ := List.perm_iff_count.mp hQ a
  have h₂ := List.perm_iff_count.mp hR a
  simp only [List.count_append] at h₁ h₂ ⊢
  omega

theorem balanced_transfer {Q : P.Patch} {missing : ℤ}
    (h₁ : P.Balanced missing) (h₂ : Q.apply.Balanced missing) :
    Q.Transfer [] [] := by
  rw [transfer_iff_global]
  apply List.perm_iff_count.mpr
  intro a
  have h := List.perm_iff_count.mp h₁ a
  have h' := List.perm_iff_count.mp h₂ a
  simp only [List.count_append,List.count_cons,List.nil_append,List.append_nil] at h h' ⊢
  omega

end HarmoniousTrees.Compact.PartialRows.Patch
