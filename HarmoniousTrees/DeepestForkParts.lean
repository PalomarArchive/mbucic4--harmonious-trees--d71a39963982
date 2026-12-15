module

public import HarmoniousTrees.DeepestForkSchedule

@[expose] public section

/-!
The ordered vertex blocks at the deepest fork cover its entire branch exactly once.
-/

namespace HarmoniousTrees.RootedOrientation

open Relation

variable {V : Type*} {G : SimpleGraph V} {g : V} {O : RootedOrientation G g} {b : O.Branch}

namespace ParentRegion.Indexed

variable {R : O.ParentRegion b} {n : ℕ}

def properVertices (C : R.Indexed n) : List (O.BranchVertex b) :=
  List.ofFn fun i : Fin n => (C.vertex i.succ).val

theorem properVertices_mem (C : R.Indexed n) (w : O.BranchVertex b) :
    w ∈ C.properVertices ↔ R.contains w ∧ w ≠ R.center := by
  have hCenter : (C.vertex 0).val = R.center := congrArg Subtype.val C.first
  rw [properVertices, List.mem_ofFn]
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨(C.vertex i.succ).property, fun he => i.succ_ne_zero ?_⟩
    exact C.vertex.injective (Subtype.ext (he.trans hCenter.symm))
  · rintro ⟨hw, hNe⟩
    obtain ⟨i, hi⟩ := C.vertex.surjective ⟨w, hw⟩
    revert hi
    refine Fin.cases ?_ (fun j hj => ⟨j, congrArg Subtype.val hj⟩) i
    intro he
    exact (hNe ((congrArg Subtype.val he).symm.trans hCenter)).elim

theorem properVertices_nodup (C : R.Indexed n) : C.properVertices.Nodup := by
  rw [properVertices, List.nodup_ofFn]
  intro i j he
  exact Fin.succ_injective _ (C.vertex.injective (Subtype.ext he))

end ParentRegion.Indexed

namespace DeepestForkChart.Schedules

variable {D : O.DeepestForkChart b}

def specialVertices (D : O.DeepestForkChart b) : List (O.BranchVertex b) :=
  [D.u, D.z, D.v]

def properZVertices (S : D.Schedules) : List (O.BranchVertex b) :=
  S.belowZ.properVertices

def properVVertices (S : D.Schedules) : List (O.BranchVertex b) :=
  S.belowV.properVertices

theorem specialVertices_mem (D : O.DeepestForkChart b) (w : O.BranchVertex b) :
    w ∈ specialVertices D ↔ w = D.u ∨ w = D.z ∨ w = D.v := by
  simp [specialVertices]

theorem properZVertices_mem (S : D.Schedules) (w : O.BranchVertex b) :
    w ∈ S.properZVertices ↔ ProperBelow O D.z w :=
  S.belowZ.properVertices_mem w

theorem properVVertices_mem (S : D.Schedules) (w : O.BranchVertex b) :
    w ∈ S.properVVertices ↔ ProperBelow O D.v w :=
  S.belowV.properVertices_mem w

theorem properZVertices_nodup (S : D.Schedules) : S.properZVertices.Nodup :=
  S.belowZ.properVertices_nodup

theorem properVVertices_nodup (S : D.Schedules) : S.properVVertices.Nodup :=
  S.belowV.properVertices_nodup

private theorem z_descends_u (D : O.DeepestForkChart b) : O.Descends D.z D.u :=
  ReflTransGen.single D.zChild

private theorem u_ne_z (D : O.DeepestForkChart b) : D.u ≠ D.z := by
  have hr := childOf_rank D.zChild
  intro he
  rw [he] at hr
  omega

private theorem z_ne_v (D : O.DeepestForkChart b) : D.z ≠ D.v := by
  intro he
  exact D.subtrees_disjoint (z_descends_u D) (he.symm ▸ ReflTransGen.refl)

theorem specialVertices_nodup (D : O.DeepestForkChart b) : (specialVertices D).Nodup := by
  simp [specialVertices, u_ne_z D, D.uNeV, z_ne_v D]

private theorem properZ_ne_special {w : O.BranchVertex b} (hw : ProperBelow O D.z w) :
    w ≠ D.u ∧ w ≠ D.z ∧ w ≠ D.v := by
  refine ⟨?_, hw.2, ?_⟩
  · intro he
    have hDepth := descends_rank_le hw.1
    have hStep := childOf_rank D.zChild
    rw [he] at hDepth
    omega
  · intro he
    exact D.subtrees_disjoint (hw.1.trans (z_descends_u D)) (he.symm ▸ ReflTransGen.refl)

private theorem properV_ne_special {w : O.BranchVertex b} (hw : ProperBelow O D.v w) :
    w ≠ D.u ∧ w ≠ D.z ∧ w ≠ D.v := by
  refine ⟨?_, ?_, hw.2⟩
  · intro he
    exact D.subtrees_disjoint (he.symm ▸ ReflTransGen.refl) hw.1
  · intro he
    exact D.subtrees_disjoint (he.symm ▸ z_descends_u D) hw.1

private theorem residual_ne_special {w : O.BranchVertex b} (hw : D.ResidualLeaf w) :
    w ≠ D.u ∧ w ≠ D.z ∧ w ≠ D.v := by
  refine ⟨?_, hw.2, ?_⟩
  · intro he
    have hStep := childOf_rank hw.1
    rw [he] at hStep
    omega
  · intro he
    exact D.subtrees_disjoint (ReflTransGen.single hw.1) (he.symm ▸ ReflTransGen.refl)

private theorem properZ_not_residual {w : O.BranchVertex b} (hz : ProperBelow O D.z w)
    (hr : D.ResidualLeaf w) : False := by
  have hDepth := descends_rank_lt hz.1 hz.2
  have hzDepth := childOf_rank D.zChild
  have hwDepth := childOf_rank hr.1
  omega

noncomputable def branchVertices (S : D.Schedules) : List (O.BranchVertex b) :=
  S.retainedVertices ++ (specialVertices D ++ (S.properZVertices ++ (S.properVVertices ++ S.residual)))

theorem branchVertices_mem (S : D.Schedules) (w : O.BranchVertex b) : w ∈ S.branchVertices := by
  simp only [branchVertices, List.mem_append, S.retainedVertices_mem, specialVertices_mem,
    S.properZVertices_mem, S.properVVertices_mem, S.residualMem]
  rcases D.partition w with hr | hz | hv | hl | hu | hz | hv
  · exact Or.inl hr
  · exact Or.inr (Or.inr (Or.inl hz))
  · exact Or.inr (Or.inr (Or.inr (Or.inl hv)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr hl)))
  · exact Or.inr (Or.inl (Or.inl hu))
  · exact Or.inr (Or.inl (Or.inr (Or.inl hz)))
  · exact Or.inr (Or.inl (Or.inr (Or.inr hv)))

theorem retained_disjoint_other (S : D.Schedules) :
    S.retainedVertices.Disjoint
      (specialVertices D ++ (S.properZVertices ++ (S.properVVertices ++ S.residual))) := by
  apply List.disjoint_left.mpr
  intro w hRet hOther
  have hr := (S.retainedVertices_mem w).mp hRet
  simp only [List.mem_append, specialVertices_mem, S.properZVertices_mem,
    S.properVVertices_mem, S.residualMem] at hOther
  rcases hOther with (rfl | rfl | rfl) | hz | hv | hl
  · exact hr.1 ReflTransGen.refl
  · exact hr.1 (z_descends_u D)
  · exact hr.2 ReflTransGen.refl
  · exact hr.1 (hz.1.trans (z_descends_u D))
  · exact hr.2 hv.1
  · exact hr.1 (ReflTransGen.single hl.1)

theorem special_disjoint_proper (S : D.Schedules) :
    (specialVertices D).Disjoint (S.properZVertices ++ (S.properVVertices ++ S.residual)) := by
  apply List.disjoint_left.mpr
  intro w hSpecial hOther
  have hNe : w ≠ D.u ∧ w ≠ D.z ∧ w ≠ D.v := by
    simp only [List.mem_append, S.properZVertices_mem, S.properVVertices_mem, S.residualMem] at hOther
    rcases hOther with hz | hv | hl
    · exact properZ_ne_special hz
    · exact properV_ne_special hv
    · exact residual_ne_special hl
  rcases (specialVertices_mem D w).mp hSpecial with hu | hz | hv
  · exact hNe.1 hu
  · exact hNe.2.1 hz
  · exact hNe.2.2 hv

theorem properZ_disjoint_after (S : D.Schedules) :
    S.properZVertices.Disjoint (S.properVVertices ++ S.residual) := by
  apply List.disjoint_left.mpr
  intro w hZ hOther
  have hz := (S.properZVertices_mem w).mp hZ
  simp only [List.mem_append, S.properVVertices_mem, S.residualMem] at hOther
  rcases hOther with hv | hl
  · exact D.subtrees_disjoint (hz.1.trans (z_descends_u D)) hv.1
  · exact properZ_not_residual hz hl

theorem properV_disjoint_residual (S : D.Schedules) : S.properVVertices.Disjoint S.residual := by
  apply List.disjoint_left.mpr
  intro w hV hR
  exact D.subtrees_disjoint (ReflTransGen.single ((S.residualMem w).mp hR).1)
    ((S.properVVertices_mem w).mp hV).1

theorem branchVertices_nodup (S : D.Schedules) : S.branchVertices.Nodup :=
  S.retainedVertices_nodup.append
    ((specialVertices_nodup D).append
      (S.properZVertices_nodup.append
        (S.properVVertices_nodup.append S.residualNodup S.properV_disjoint_residual)
        S.properZ_disjoint_after)
      S.special_disjoint_proper)
    S.retained_disjoint_other

end DeepestForkChart.Schedules

end HarmoniousTrees.RootedOrientation
