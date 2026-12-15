module

public import HarmoniousTrees.Compact.FreePacket
public import HarmoniousTrees.Compact.RowScaling

@[expose] public section

/-! Scale a packet together with the initial rows. Its vertices and the
permutation certifying the preliminary colour balance are unchanged. -/

namespace HarmoniousTrees.Compact.FreePacket

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V}
  {base : PartialRows parent root} (F : FreePacket base)

def scale (c : ℤ) (hc : c ≠ 0) : FreePacket (base.scaleRows c hc) where
  rows := F.rows.map (fun p => (p.1,c*p.2))
  head := F.head
  spare := F.spare
  temporary := F.temporary
  head_row := List.mem_map.mpr ⟨(F.head,0),F.head_row,by simp⟩
  spare_parent := F.spare_parent
  spare_unused := by simpa only [List.map_map,Function.comp_def] using F.spare_unused
  keys_nodup := by simpa only [List.map_map,Function.comp_def] using F.keys_nodup
  offsets_nodup := by
    rw [List.map_map]
    change (F.rows.map ((c*·) ∘ Prod.snd)).Nodup
    rw [← List.map_map]
    exact F.offsets_nodup.map (fun _ _ h => mul_left_cancel₀ hc h)
  fresh := by simpa only [List.map_map,Function.comp_def,PartialRows.scaleRows_used] using F.fresh
  temporary_member := by simpa only [List.map_map,Function.comp_def] using F.temporary_member
  parent_ready := by simpa only [List.map_map,Function.comp_def,PartialRows.scaleRows_used] using F.parent_ready
  neutral := by
    have h := F.neutral.map (c*·)
    rw [List.map_map,List.map_map] at h
    rw [List.map_map,List.map_map]
    refine List.Perm.trans (List.Perm.of_eq ?_) h
    apply List.map_congr_left
    rintro ⟨v,o⟩ hv
    by_cases hT : v ∈ F.temporary
    · simp [hT]
    · have hp := F.parent_ready v (List.mem_map.mpr ⟨(v,o),hv,rfl⟩) hT
      simp [hT,base.scaleRows_value hc hp,mul_add]

@[simp] theorem scale_keys (c : ℤ) (hc : c ≠ 0) :
    (F.scale c hc).rows.map Prod.fst = F.rows.map Prod.fst := by
  simp [scale,List.map_map,Function.comp_def]

@[simp] theorem scale_offsets (c : ℤ) (hc : c ≠ 0) :
    (F.scale c hc).rows.map Prod.snd = (F.rows.map Prod.snd).map (c*·) := by
  simp [scale,List.map_map,Function.comp_def]

theorem scale_in_rows (c : ℤ) (hc : c ≠ 0) (h : ∀ a ∈ F.rows.map Prod.snd, a ∈ base.rows.map Prod.snd)
    {a : ℤ} (ha : a ∈ (F.scale c hc).rows.map Prod.snd) :
    a ∈ (base.scaleRows c hc).rows.map Prod.snd := by
  rw [scale_offsets] at ha
  rw [PartialRows.scaleRows_values]
  obtain ⟨o,ho,rfl⟩ := List.mem_map.mp ha
  exact List.mem_map_of_mem (h o ho)

end HarmoniousTrees.Compact.FreePacket
