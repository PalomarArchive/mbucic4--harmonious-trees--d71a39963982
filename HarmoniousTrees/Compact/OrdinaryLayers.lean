module

public import HarmoniousTrees.Compact.HeldRegions
public import HarmoniousTrees.Compact.OrdinaryOrientation
public import HarmoniousTrees.Compact.LayerAllocation

@[expose] public section

/-! Take B+1 layers of exposed vertices outside the assigned trunk.
An exposed parent is fixed or lies in a strictly earlier batch layer. -/

namespace HarmoniousTrees.Compact.ParentDepth

variable {V : Type*} [Fintype V] [DecidableEq V] (P : ParentDepth V)

theorem full_layer_bound {core : Set V} [Fintype core]
    (hRoot : P.root ∈ core) (hClosed : ∀ v ∈ core, P.parent v ∈ core)
    (hLeaf : ∀ v, v ∉ core → P.parent v ∈ core)
    (trunk : Finset core) (hTrunk : (P.restrict core hRoot hClosed).root ∈ trunk) {B : ℕ}
    (hBound : ∀ v : core, (P.restrict core hRoot hClosed).layer hTrunk v ≤ B) :
    let D := trunk.image Subtype.val
    let hD : P.root ∈ D := Finset.mem_image_of_mem Subtype.val hTrunk
    (∀ v ∈ core, P.layer hD v ≤ B) ∧ ∀ v, P.layer hD v ≤ B+1 := by
  intro D hD
  have hCoreLayer (v : V) (hv : v ∈ core) : P.layer hD v ≤ B := by
    rw [P.restrict_layer core hRoot hClosed trunk hTrunk ⟨v,hv⟩]
    exact hBound ⟨v,hv⟩
  refine ⟨hCoreLayer,fun v => ?_⟩
  by_cases h : v ∈ core
  · exact (hCoreLayer v h).trans (Nat.le_succ _)
  · have hOut : v ∉ D := by
      intro hv
      obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hv
      exact h w.property
    rw [← P.layer_parent hD hOut]
    exact Nat.add_le_add_right (hCoreLayer _ (hLeaf _ h)) _

noncomputable def ordinaryRemaining (ambient fixed starts : Finset V) : Finset V := by
  classical
  exact (ambient \ fixed).filter (fun v => v ∉ P.heldRegion fixed starts)

theorem mem_ordinaryRemaining {ambient fixed starts : Finset V} {v : V} :
    v ∈ P.ordinaryRemaining ambient fixed starts ↔
      v ∈ ambient ∧ v ∉ fixed ∧ v ∉ P.heldRegion fixed starts := by
  classical
  simp [ordinaryRemaining,and_assoc]

theorem ordinaryRemaining_layer_pos {ambient fixed starts D : Finset V}
    (hg : P.root ∈ D)
    (hTrunk : ∀ v ∈ D, v ∉ P.heldRegion fixed starts → v ∈ fixed)
    {v : V} (hv : v ∈ P.ordinaryRemaining ambient fixed starts) :
    0 < P.layer hg v := by
  obtain ⟨_,hFix,hHeld⟩ := P.mem_ordinaryRemaining.mp hv
  exact Nat.pos_of_ne_zero (fun he => hFix (hTrunk _ ((P.layer_zero_iff hg v).mp he) hHeld))

theorem ordinaryRemaining_parent {ambient fixed starts D : Finset V}
    (hg : P.root ∈ D)
    (hTrunk : ∀ v ∈ D, v ∉ P.heldRegion fixed starts → v ∈ fixed)
    (hParent : ∀ v ∈ ambient, P.parent v ∈ ambient ∨ P.parent v ∈ fixed)
    {v : V} (hv : v ∈ P.ordinaryRemaining ambient fixed starts) :
    P.parent v ∈ fixed ∨
      (P.parent v ∈ P.ordinaryRemaining ambient fixed starts ∧ P.layer hg (P.parent v) < P.layer hg v) := by
  obtain ⟨ha,hFix,hHeld⟩ := P.mem_ordinaryRemaining.mp hv
  rcases P.ordinary_parent_earlier hg hTrunk hFix hHeld with h|⟨hP,hL⟩
  · exact Or.inl h
  by_cases hPf : P.parent v ∈ fixed
  · exact Or.inl hPf
  · exact Or.inr ⟨P.mem_ordinaryRemaining.mpr ⟨(hParent v ha).resolve_right hPf,hPf,hP⟩,by omega⟩

noncomputable def ordinaryLevel {ambient fixed starts D : Finset V} {B : ℕ}
    (hg : P.root ∈ D) (hBound : ∀ v, P.layer hg v ≤ B+1)
    (v : P.ordinaryRemaining ambient fixed starts) : Fin (B+1) :=
  ⟨P.layer hg v.val-1,by have := hBound v.val; omega⟩

theorem ordinaryLevel_before {ambient fixed starts D : Finset V} {B : ℕ}
    (hg : P.root ∈ D) (hTrunk : ∀ v ∈ D, v ∉ P.heldRegion fixed starts → v ∈ fixed)
    (hBound : ∀ v, P.layer hg v ≤ B+1)
    {w v : P.ordinaryRemaining ambient fixed starts} (he : P.layer hg w.val < P.layer hg v.val) :
    P.ordinaryLevel hg hBound w < P.ordinaryLevel hg hBound v := by
  have hw := P.ordinaryRemaining_layer_pos hg hTrunk w.property
  change P.layer hg w.val-1 < P.layer hg v.val-1
  omega

end HarmoniousTrees.Compact.ParentDepth
