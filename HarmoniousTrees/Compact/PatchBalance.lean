module

public import Mathlib.Tactic

@[expose] public section

/-! Glue local repairs and restored temporary edges by counting their colours
with multiplicity. -/

namespace HarmoniousTrees.Compact

/-- A local patch replaces the colours on old edges in its support and
introduces new edges. The patch may also change the missing label. -/
theorem replace_colours_balance {A : Type*} [DecidableEq A] (miss oldMiss : A)
    (oldRows newRows unchanged oldColours patchColours : List A)
    (hOld : (oldMiss :: unchanged ++ oldColours).Perm oldRows)
    (hPatch : (miss :: patchColours).Perm (oldMiss :: oldColours ++ newRows)) :
    (miss :: unchanged ++ patchColours).Perm (oldRows ++ newRows) := by
  apply List.perm_iff_count.mpr
  intro a
  have h₁ := List.perm_iff_count.mp hOld a
  have h₂ := List.perm_iff_count.mp hPatch a
  simp only [List.count_cons,List.count_append] at h₁ h₂ ⊢
  omega

/-- Every current discrepancy can be handled by one repair. The original
labels and fixed-edge colours are given separately, with shared sites
listed among unchanged colours. -/
theorem repair_requests_balance {A : Type*} [DecidableEq A]
    (oldRows newRows unchanged requestRows requestColours repairColours : List A)
    (hRows : oldRows.Perm (unchanged ++ requestRows))
    (hRepairs : (requestColours ++ repairColours).Perm (requestRows ++ newRows)) :
    (unchanged ++ requestColours ++ repairColours).Perm (oldRows ++ newRows) := by
  exact (List.Perm.of_eq (List.append_assoc _ _ _)).trans
    ((hRepairs.append_left unchanged).trans
      ((List.Perm.of_eq (List.append_assoc _ _ _).symm).trans (hRows.symm.append_right _)))

end HarmoniousTrees.Compact
