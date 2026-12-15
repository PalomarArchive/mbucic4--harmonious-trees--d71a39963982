module

public import HarmoniousTrees.Compact.WindowTable
public import HarmoniousTrees.Compact.WindowSideClosing
public import HarmoniousTrees.Compact.WindowHull

@[expose] public section

/-! Local conditions for restoring a group of marked intervals. -/

namespace HarmoniousTrees.Compact

variable {V : Type*} [DecidableEq V] [Fintype V] {D : ParentDepth V}
  {R : PartialRows D.parent D.root} {m : MarkedPath D.parent} {hull : Finset V}

structure LocalWindow (D : ParentDepth V) (R : PartialRows D.parent D.root)
    (m : MarkedPath D.parent) (hull : Finset V) : Prop where
  upper : m.upper ∈ R.used
  lower : m.lower ∈ R.used
  fresh : ∀ v ∈ m.inside, v ∉ R.used
  only : ∀ j, m.slice.first < j → j < m.slice.last → ∀ v, D.parent v = m.path.atPos j →
    v ∈ R.used → v = m.path.atPos (j+1) ∧ j+1 = m.slice.last
  held : D.heldSet R.used.toFinset m.inside ⊆ hull

namespace LocalWindow

variable (W : LocalWindow D R m hull)

include W in
theorem in_hull {v : V} (hv : v ∈ m.inside) : v ∈ hull :=
  W.held (ParentDepth.mem_heldSet.mpr (D.held_not_fixed_start hv
    (fun h => W.fresh v hv (List.mem_toFinset.mp h))))

include W in
theorem bare (hLong : m.slice = PathSlice.long) (hBare : m.path.Bare)
    (hp : R.value m.upper ≠ 0) (hq : R.value m.lower ≠ 0) (K : ℕ) :
    ReusableClosing R (D.heldSet R.used.toFinset m.inside) {m.lower} (windowWidth K) := by
  have hEq := m.long_inside hLong
  have hP := W.upper
  have hQ := W.lower
  rw [m.upper_of_long hLong] at hp hP
  rw [m.lower_of_long hLong] at hq hQ ⊢
  have hBareHeld := m.path.bare_held_exact D hBare rfl R.used.toFinset
    (List.mem_toFinset.mpr R.root_used) (fun v hv hf =>
      W.fresh v (hEq.symm ▸ List.mem_toFinset.mpr hv) (List.mem_toFinset.mp hf))
    (List.mem_toFinset.mpr hQ)
  have he : D.heldSet R.used.toFinset m.inside = m.path.bareInternal.toFinset := by
    ext v
    rw [ParentDepth.mem_heldSet,List.mem_toFinset]
    constructor
    · apply D.heldRegion_subset (region := {v | v ∈ m.path.bareInternal})
      · intro w hw
        rw [hEq] at hw
        exact List.mem_toFinset.mp hw
      · intro w hd hn hp'
        rw [← hBareHeld] at hp' ⊢
        exact D.parent_held_of_not_fixed hn hd hp'
    · intro hv
      exact D.held_not_fixed_start (hEq.symm ▸ List.mem_toFinset.mpr hv)
        (fun h => W.fresh _ (hEq.symm ▸ List.mem_toFinset.mpr hv) (List.mem_toFinset.mp h))
  rw [he]
  exact m.path.reusable_bare R hP hQ hp hq K

variable (S : m.path.Side) (hShort : m.slice = PathSlice.short S)

include hShort in
theorem short_inside {v : V} : v ∈ m.inside ↔
    v = m.path.atPos (S.second-1) ∨ v = m.path.atPos S.second := by
  have hlo := S.lower_bound
  rw [m.inside_iff,hShort]
  simp only [PathSlice.short]
  constructor
  · rintro ⟨j,hj,hj',rfl⟩
    have he : j = S.second-1 ∨ j = S.second := by omega
    rcases he with rfl|rfl <;> simp
  · rintro (rfl|rfl)
    · exact ⟨_,by omega,by omega,rfl⟩
    · exact ⟨_,by omega,by omega,rfl⟩

include W hShort in
theorem child_fresh {v : V} (hv : D.parent v = m.path.atPos (S.second-1)) :
    v ∉ R.used ∧ v ∈ hull := by
  have hlo := S.lower_bound
  have hf : v ∉ R.used := by
    intro hu
    have h := (W.only (S.second-1) (by rw [hShort]; simp only [PathSlice.short]; omega)
      (by rw [hShort]; simp only [PathSlice.short]; omega) v hv hu).2
    rw [hShort] at h
    simp only [PathSlice.short] at h
    omega
  have hn : v ∉ R.used.toFinset := fun h => hf (List.mem_toFinset.mp h)
  have hd := Nat.pos_of_ne_zero (fun h => hf ((D.eq_root v h).symm ▸ R.root_used))
  have hInside : D.parent v ∈ m.inside := (short_inside S hShort).mpr (.inl hv)
  exact ⟨hf,W.held (ParentDepth.mem_heldSet.mpr (D.parent_held_of_not_fixed hn hd
    (D.held_not_fixed_start hInside (fun h => W.fresh _ hInside (List.mem_toFinset.mp h)))))⟩

include W hShort in
theorem witness_fresh : S.witness ∉ R.used := by
  intro h
  have hlo := S.lower_bound
  exact S.witness_off (W.only S.second (by rw [hShort]; simp only [PathSlice.short]; omega)
    (by rw [hShort]; simp only [PathSlice.short]; omega) _ S.witness_parent h).1

end LocalWindow
end HarmoniousTrees.Compact
