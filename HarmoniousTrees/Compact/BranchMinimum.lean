module

public import HarmoniousTrees.Compact.BranchFields
public import HarmoniousTrees.Compact.PacketMinimum

@[expose] public section

/-! Install the postponed packet after the matched leaf pairs, without
touching any further hub leaves. -/

namespace HarmoniousTrees.Compact.FreePacket

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V}
  {base : PartialRows parent root} (F : FreePacket base)

theorem taken_in_held [Fintype V] {D : ParentDepth V} {P : PartialRows D.parent D.root}
    (G : FreePacket P) (hSpare : G.spare ∉ P.used) :
    G.taken ⊆ D.heldSet P.used.toFinset (G.rows.map Prod.fst).toFinset := by
  have hSeed (v) (hv : v ∈ G.rows.map Prod.fst) :
      v ∈ D.heldRegion P.used.toFinset (G.rows.map Prod.fst).toFinset :=
    D.held_not_fixed_start (List.mem_toFinset.mpr hv) (fun he => G.fresh _ hv (List.mem_toFinset.mp he))
  intro v hv
  rw [ParentDepth.mem_heldSet]
  rcases (G.taken_iff v).mp hv with rfl|hv
  · have hNe : G.spare ≠ D.root := fun he => hSpare (he.symm ▸ P.root_used)
    exact D.parent_held_of_not_fixed (fun h => hSpare (List.mem_toFinset.mp h))
      (Nat.pos_of_ne_zero (fun he => hNe (D.eq_root _ he)))
      (G.spare_parent.symm ▸ hSeed G.head (List.mem_map_of_mem G.head_row))
  · exact hSeed v hv

theorem finish_packet (P : PartialRows parent root) (hKeep : RoundPiece.Keeps base P)
    (ambient target saved : Finset V) (hUse : ∀ v ∈ P.used, v ∈ ambient)
    (hCovers : ∀ v ∈ target, v ∉ saved → v ∈ P.used)
    (hAway : ∀ v ∈ saved, v ∉ P.used) (hSaved : saved ⊆ ambient)
    (hTemp : P.temporary = ∅) (hP : P.Balanced 0)
    (hF : F.temporary = ∅) (hTaken : F.taken ⊆ saved)
    (hOffsets : ∀ a ∈ F.rows.map Prod.snd, a ∈ base.rows.map Prod.snd)
    (H : ℤ) (hH : 0 ≤ H) (hB : ∀ a ∈ P.rows.map Prod.snd, |a| ≤ H) :
    ∃ Q : PartialRows parent root,
      RoundPiece.Keeps P Q ∧ Q.temporary = ∅ ∧ Q.Balanced (-(H+H+1)) ∧
      (∀ x ∈ Q.rows.map Prod.snd, -(H+H+1) ≤ x ∧ x ≤ H+2*H+1) ∧
      (∀ v ∈ Q.used, v ∈ ambient) ∧ (target \ Q.used.toFinset) ⊆ saved := by
  let G := F.rebase P hKeep (fun v hv =>
    hAway _ (hTaken ((F.taken_iff v).mpr (.inr hv))))
  have hSpare : G.spare ∉ P.used := hAway _ (hTaken (Finset.mem_insert_self _ _))
  obtain ⟨Q,hR,hT,hBal,hKeys,hRange⟩ := G.exists_packet_missing_minimum hH hH hB
    (fun a ha => hB _ (hKeep.value_subset _ (hOffsets a ha))) hSpare hP
  have hk := (RoundPiece.Keeps.refl P).extend Q
  refine ⟨Q.apply,hk,?_,hBal,hRange,?_,?_⟩
  · change (P.temporary \ Q.restore) ∪ Q.newTemporary = _
    rw [hR,hT,show G.temporary = ∅ from hF,hTemp]
    simp
  · intro v hv
    rw [Q.used_append,hKeys,List.mem_append,List.mem_append,List.mem_singleton] at hv
    exact hv.elim (hUse v) (fun h => hSaved (hTaken ((F.taken_iff v).mpr h.symm)))
  · intro v hv
    obtain ⟨ht,hn⟩ := Finset.mem_sdiff.mp hv
    by_contra h
    exact hn (List.mem_toFinset.mpr (hk _ (hCovers v ht h)).1)

end HarmoniousTrees.Compact.FreePacket
