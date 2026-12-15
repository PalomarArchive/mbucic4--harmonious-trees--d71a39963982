module

public import HarmoniousTrees.Compact.BareGeometry
public import HarmoniousTrees.Compact.HeldRegions

@[expose] public section

/-! A bare interval holds exactly its twenty-two internal vertices. -/

namespace HarmoniousTrees.Compact.PathPlace

variable {V : Type*} [Fintype V] [DecidableEq V] {parent : V → V}
  (P : PathPlace parent) (depth : ParentDepth V)

theorem bare_held_exact (B : P.Bare) (hParent : depth.parent = parent)
    (fixed : Finset V) (hRoot : depth.root ∈ fixed)
    (hInterior : ∀ v ∈ P.bareInternal, v ∉ fixed) (hEnd : P.atPos 24 ∈ fixed) :
    depth.heldRegion fixed ({P.atPos 2} : Finset V) = {v | v ∈ P.bareInternal} := by
  ext v
  constructor
  · apply depth.heldRegion_subset (region := {v | v ∈ P.bareInternal}) _ _
    · intro w hw
      rcases Finset.mem_singleton.mp hw with rfl
      exact P.mem_bareInternal.mpr ⟨2,by decide,by decide,rfl⟩
    · intro w hD hFix hp
      obtain ⟨i,hi,hj,he⟩ := P.mem_bareInternal.mp hp
      rw [hParent] at he
      have hW := B.no_side_child i hi hj w he.symm
      by_cases hI : i = 23
      · subst i
        exact (hFix (hW.symm ▸ hEnd)).elim
      · exact P.mem_bareInternal.mpr ⟨i+1,by omega,by omega,hW.symm⟩
  · intro hv
    obtain ⟨i,hi,hj,rfl⟩ := P.mem_bareInternal.mp hv
    have hI : ∀ j, 2 ≤ j → j ≤ 23 → P.atPos j ∈ depth.heldRegion fixed ({P.atPos 2} : Finset V) := by
      intro j
      induction j using Nat.strong_induction_on with
      | ind j ih =>
        intro hLo hHi
        have hN : P.atPos j ∉ fixed := hInterior _ (P.mem_bareInternal.mpr ⟨j,hLo,hHi,rfl⟩)
        by_cases hJ : j = 2
        · subst j
          exact depth.held_not_fixed_start (Finset.mem_singleton_self _) hN
        · have hd : 0 < depth.depth (P.atPos j) :=
            Nat.pos_of_ne_zero (fun h => hN ((depth.eq_root _ h).symm ▸ hRoot))
          have hp : depth.parent (P.atPos j) = P.atPos (j-1) := by
            rw [hParent]
            have h := P.adjacent_positions (i := j-1) (by omega)
            rwa [show j-1+1 = j by omega] at h
          exact depth.parent_held_of_not_fixed hN hd
            (hp.symm ▸ ih (j-1) (by omega) (by omega) (by omega))
    exact hI i hi hj

end HarmoniousTrees.Compact.PathPlace
