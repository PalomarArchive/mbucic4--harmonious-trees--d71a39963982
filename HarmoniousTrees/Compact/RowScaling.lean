module

public import HarmoniousTrees.Compact.PartialRows

@[expose] public section

/-! Clear a common denominator once per ordinary layer without changing
the assigned vertices or the colour balance. -/

namespace HarmoniousTrees.Compact.PartialRows

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V}

def scaleRows (P : PartialRows parent root) (c : ℤ) (hc : c ≠ 0) :
    PartialRows parent root where
  rows := P.rows.map (fun r => (r.1,c*r.2))
  temporary := P.temporary
  keys_nodup := by simpa only [List.map_map,Function.comp_def] using P.keys_nodup
  values_nodup := by
    rw [List.map_map]
    change (P.rows.map ((c*·) ∘ Prod.snd)).Nodup
    rw [← List.map_map]
    exact P.values_nodup.map (fun _ _ h => mul_left_cancel₀ hc h)
  root_row := List.mem_map.mpr ⟨(root,0),P.root_row,by simp⟩
  temporary_used := by
    intro v hv
    simpa only [List.map_map,Function.comp_def] using P.temporary_used v hv
  parent_used := by
    intro v hv hn ht
    simpa only [List.map_map,Function.comp_def] using P.parent_used v
      (by simpa only [List.map_map,Function.comp_def] using hv) hn ht

@[simp] theorem scaleRows_used (P : PartialRows parent root) {c : ℤ} (hc : c ≠ 0) :
    (P.scaleRows c hc).used = P.used := by simp [used,scaleRows,List.map_map,Function.comp_def]

@[simp] theorem scaleRows_values (P : PartialRows parent root) {c : ℤ} (hc : c ≠ 0) :
    (P.scaleRows c hc).rows.map Prod.snd = (P.rows.map Prod.snd).map (c*·) := by
  simp [scaleRows,List.map_map,Function.comp_def]

theorem scaleRows_value (P : PartialRows parent root) {c : ℤ} (hc : c ≠ 0) {v : V}
    (hv : v ∈ P.used) : (P.scaleRows c hc).value v = c*P.value v := by
  obtain ⟨⟨u,a⟩,hu,he⟩ := List.mem_map.mp hv
  change u = v at he
  subst u
  have hh : (v,c*a) ∈ (P.scaleRows c hc).rows := List.mem_map.mpr ⟨(v,a),hu,rfl⟩
  rw [value,rowLabel_of_mem (P.scaleRows c hc).keys_nodup hh,value,rowLabel_of_mem P.keys_nodup hu]

theorem scaleRows_colour (P : PartialRows parent root) {c : ℤ} (hc : c ≠ 0) {v : V}
    (hv : v ∈ P.children) : (P.scaleRows c hc).colour v = c*P.colour v := by
  obtain ⟨hUse,hNe⟩ := List.mem_filter.mp hv
  by_cases h : v ∈ P.temporary
  · rw [colour,colour,ite_eq_left (show v ∈ (P.scaleRows c hc).temporary from h),
      ite_eq_left h,P.scaleRows_value hc hUse]
  · have hParent := P.parent_used v hUse (of_decide_eq_true hNe) h
    rw [colour,colour,ite_eq_right (show v ∉ (P.scaleRows c hc).temporary from h),
      ite_eq_right h,P.scaleRows_value hc hUse,P.scaleRows_value hc hParent,mul_add]

theorem scaleRows_balanced (P : PartialRows parent root) {c : ℤ} (hc : c ≠ 0)
    {missing : ℤ} (h : P.Balanced missing) : (P.scaleRows c hc).Balanced (c*missing) := by
  have hChild : (P.scaleRows c hc).children = P.children := by simp [children]
  have hCol : (P.scaleRows c hc).colours = P.colours.map (c*·) := by
    rw [colours,hChild,colours,List.map_map]
    exact List.map_congr_left (fun _ hv => P.scaleRows_colour hc hv)
  have hh := h.map (c*·)
  change (c*missing :: (P.scaleRows c hc).colours).Perm ((P.scaleRows c hc).rows.map Prod.snd)
  rw [hCol,P.scaleRows_values hc]
  exact hh

end HarmoniousTrees.Compact.PartialRows
