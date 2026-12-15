module

public import HarmoniousTrees.Compact.TripleAllocation
public import HarmoniousTrees.Compact.HeldBranchClosing

@[expose] public section

/-! A partition of the held forest into closing assignments and the
saved place supplies the entire ordinary layer execution. -/

namespace HarmoniousTrees.Compact

variable {V J : Type*} [Fintype V] [DecidableEq V]

structure HeldAllocation (J : Type*) (D : ParentDepth V) (base : PartialRows D.parent D.root)
    (target saved boundary : Finset V) (K : ℕ) where
  starts : Finset V
  keys : J × Fin 3 → Finset V
  restore : J × Fin 3 → Finset V
  prepared : ∀ i, ReusableClosing base (keys i) (restore i) K
  keysDisjoint : Pairwise (fun i j => Disjoint (keys i) (keys j))
  restoreDisjoint : Pairwise (fun i j => Disjoint (restore i) (restore j))
  targetKeys : ∀ i, keys i ⊆ target
  targetSaved : saved ⊆ target
  away : ∀ i, Disjoint saved (keys i)
  held : ∀ v, v ∈ D.heldRegion base.used.toFinset starts ↔ v ∈ saved ∨ ∃ i, v ∈ keys i
  temporary : ∀ i, restore i ⊆ base.temporary
  left : ∀ v, v ∈ boundary ↔ v ∈ base.temporary ∧ ¬ ∃ i, v ∈ restore i

namespace HeldAllocation

variable {D : ParentDepth V} {base : PartialRows D.parent D.root}
  {target saved boundary ambient : Finset V} {K : ℕ}

noncomputable def fields (R : HeldAllocation J D base target saved boundary K) :
    ClosingFields J base target (D.ordinaryRemaining target base.used.toFinset R.starts) K where
  keys := R.keys
  restore := R.restore
  prepared := R.prepared
  keysDisjoint := R.keysDisjoint
  restoreDisjoint := R.restoreDisjoint
  targetKeys := R.targetKeys
  fresh := fun i v hv hu => D.held_avoids_fixed ((R.held v).mpr (.inr ⟨i,hv⟩)) (List.mem_toFinset.mpr hu)
  temporary := R.temporary
  exposed := fun i => Finset.disjoint_left.mpr (fun v hv hk =>
    (D.mem_ordinaryRemaining.mp hv).2.2 ((R.held v).mpr (.inr ⟨i,hk⟩)))
  targetExposed := fun _ hv => (D.mem_ordinaryRemaining.mp hv).1
  free := fun _ hv he => (D.mem_ordinaryRemaining.mp hv).2.1 (List.mem_toFinset.mpr he)

set_option maxHeartbeats 600000 in
theorem finish {levels batches M : ℕ} (R : HeldAllocation (Fin (levels+1) × Fin batches)
      D base target saved boundary K)
    {A B c : ℤ} (L : TripleSupplies (Fin (levels+1) × Fin batches) base target ambient K A B c)
    (trunk : Finset V) (hg : D.root ∈ trunk)
    (hTrunk : ∀ v ∈ trunk, v ∉ D.heldRegion base.used.toFinset R.starts → v ∈ base.used)
    (hParent : ∀ v ∈ target, D.parent v ∈ target)
    (hBound : ∀ v, D.layer hg v ≤ levels+1)
    (hSize : (target \ base.used.toFinset).card ≤ batches*M)
    (hUse : ∀ v ∈ base.used, v ∈ target) (hAmbient : target ⊆ ambient)
    (hc : 0 < c) (hAB : 0 ≤ A*B) (hMoves : B ≠ -A)
    (hOld : base.Balanced 0) (H : ℤ) (hH : 0 ≤ H)
    (hB : ∀ a ∈ base.rows.map Prod.snd, |a| ≤ H) :
    ∃ P : PartialRows D.parent D.root, RowPhase base P ambient target saved boundary (c^(levels+1))
      (layerHeight ambient.card K M A B c H (levels+1)) := by
  have hSub : D.ordinaryRemaining target base.used.toFinset R.starts ⊆ target \ base.used.toFinset :=
    fun _ hv => Finset.mem_sdiff.mpr ⟨(D.mem_ordinaryRemaining.mp hv).1,(D.mem_ordinaryRemaining.mp hv).2.1⟩
  obtain ⟨X⟩ := D.exposed_packing target base.used.toFinset R.starts trunk hg
    (fun v hv hn => List.mem_toFinset.mpr (hTrunk v hv hn)) (fun v hv => Or.inl (hParent v hv)) hBound
    ((Finset.card_le_card hSub).trans hSize)
  apply R.fields.finish X L hUse hAmbient hc hAB hMoves hOld H hH hB saved boundary R.targetSaved _ _ R.left
  · intro v hv hn
    by_cases h : v ∈ base.used
    · exact Or.inl h
    by_cases hh : v ∈ D.heldRegion base.used.toFinset R.starts
    · exact Or.inr (Or.inr (((R.held v).mp hh).resolve_left hn))
    · exact Or.inr (Or.inl (D.mem_ordinaryRemaining.mpr ⟨hv,by simpa using h,hh⟩))
  · intro v hv
    have hh := (R.held v).mpr (.inl hv)
    exact ⟨fun h => D.held_avoids_fixed hh (List.mem_toFinset.mpr h),
      fun h => (D.mem_ordinaryRemaining.mp h).2.2 hh,fun i => Finset.disjoint_left.mp (R.away i) hv⟩

end HeldAllocation
end HarmoniousTrees.Compact
