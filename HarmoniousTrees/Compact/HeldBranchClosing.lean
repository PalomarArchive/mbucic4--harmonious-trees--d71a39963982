module

public import HarmoniousTrees.Compact.ScaledPacket
public import HarmoniousTrees.Compact.HeldFree
public import HarmoniousTrees.Compact.ReusableClosing

@[expose] public section

/-! A reserved packet and its unlabelled descendants yield one closing
assignment at every scale, with a uniform bound in terms of the hull. -/

namespace HarmoniousTrees.Compact

open TwoRootedChains

variable {V : Type*} [Fintype V] [DecidableEq V] {parent : V → V} {root : V}

noncomputable def ParentDepth.heldSet (D : ParentDepth V) (fixed starts : Finset V) : Finset V := by
  classical
  exact Finset.univ.filter (· ∈ D.heldRegion fixed starts)

@[simp] theorem ParentDepth.mem_heldSet {D : ParentDepth V} {fixed starts : Finset V} {v : V} :
    v ∈ D.heldSet fixed starts ↔ v ∈ D.heldRegion fixed starts := by
  classical
  simp [heldSet]

namespace FreePacket

variable {base : PartialRows parent root} (F : FreePacket base)
  {T : SimpleGraph V} (O : RootedOrientation T root) (depth : ParentDepth V)

theorem held_closing (hParent : depth.parent = parent) (hRoot : depth.root = root)
    (hActual : ∀ v : {v : V // v ≠ root}, parent v.val = O.parent v)
    (hTemp : F.temporary = ∅) (hFresh : F.spare ∉ base.used)
    (hOffsets : ∀ a ∈ F.rows.map Prod.snd, a ∈ base.rows.map Prod.snd)
    (K : ℕ) (hK : (depth.heldSet base.used.toFinset (F.rows.map Prod.fst).toFinset).card ≤ K) :
    ReusableClosing base (depth.heldSet base.used.toFinset (F.rows.map Prod.fst).toFinset) ∅ (K+2^K) := by
  intro c hc H hH hB
  obtain ⟨P,hN,hR,hSeeds,hSize,hKeys⟩ :=
    (F.scale c hc).prepare_held_branch_data O depth hParent hRoot hActual hTemp
      (by rw [PartialRows.scaleRows_used]; exact hFresh)
  have he : P.keys = depth.heldSet base.used.toFinset (F.rows.map Prod.fst).toFinset := by
    ext v
    rw [hKeys,ParentDepth.mem_heldSet,PartialRows.scaleRows_used,scale_keys]
  have hSeed (r : RawRow) (hr : r ∈ P.group.seeds) :
      rowBound 1 ((1:ℤ)*H) r ∧ c ∣ r.offset := by
    rw [hSeeds] at hr
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr
    have hA := hB a (F.scale_in_rows c hc hOffsets ha)
    rw [scale_offsets] at ha
    obtain ⟨o,ho,rfl⟩ := List.mem_map.mp ha
    exact ⟨⟨Nat.zero_le _,le_rfl,by simpa using hA⟩,dvd_mul_right _ _⟩
  refine ⟨P,he,hR,?_⟩
  simpa only [Nat.mul_one] using P.small_of_seeds K 1 le_rfl c H hH
    (by rw [hSize,hN,he]; exact hK) (fun r hr => (hSeed r hr).1)
    (by simp [hN]) (fun r hr => (hSeed r hr).2)

end FreePacket
end HarmoniousTrees.Compact
