module

public import HarmoniousTrees.Compact.PartialRows
public import HarmoniousTrees.RankedLabelling

@[expose] public section

/-! Convert the fixed ranked labelling into a temporary row table and a
protected set of colours to be repaired. -/

namespace HarmoniousTrees.Compact

open RankedAffine

variable {V : Type*} [DecidableEq V] {T : SimpleGraph V} [Fintype T.edgeSet]
  {root : V} {child : T.edgeSet → V} {prescribed used : Finset V} {forbidden : Finset ℤ}

noncomputable def fixedRows (R : RankedPartial root child prescribed used forbidden)
    (hRoot : root ∈ used) (parent : V → V) : PartialRows parent root := by
  classical
  let rows := used.toList.map (fun v => (v,R.label v))
  have hKey : rows.map Prod.fst = used.toList := by simp [rows,List.map_map,Function.comp_def]
  have hVal : rows.map Prod.snd = used.toList.map R.label := by
    simp [rows,List.map_map,Function.comp_def]
  have hInj : Set.InjOn R.label (used : Set V) := by
    intro a ha b hb he
    exact Sum.inl.inj (R.distinct (mem_key_left.mpr ha) (mem_key_left.mpr hb) he)
  have hNo : (rows.map Prod.snd).Nodup := by
    rw [hVal]
    exact List.Nodup.map_on (fun a ha b hb he => hInj (Finset.mem_toList.mp ha)
      (Finset.mem_toList.mp hb) he) used.nodup_toList
  exact PartialRows.start parent root rows (hKey.symm ▸ used.nodup_toList) hNo
    (List.mem_map.mpr ⟨root,Finset.mem_toList.mpr hRoot,by simp [R.zero]⟩)

theorem fixedRows_used (R : RankedPartial root child prescribed used forbidden)
    (hRoot : root ∈ used) (parent : V → V) (v : V) :
    v ∈ (fixedRows R hRoot parent).used ↔ v ∈ used := by
  classical
  simp [fixedRows,PartialRows.start,PartialRows.used,List.map_map,Function.comp_def]

theorem fixedRows_value (R : RankedPartial root child prescribed used forbidden)
    (hRoot : root ∈ used) (parent : V → V) {v : V} (hv : v ∈ used) :
    (fixedRows R hRoot parent).value v = R.label v := by
  apply rowLabel_of_mem (fixedRows R hRoot parent).keys_nodup
  exact List.mem_map.mpr ⟨v,Finset.mem_toList.mpr hv,rfl⟩

theorem fixedRows_balanced (R : RankedPartial root child prescribed used forbidden)
    (hRoot : root ∈ used) (parent : V → V) :
    (fixedRows R hRoot parent).Balanced 0 := by
  unfold fixedRows
  exact PartialRows.start_balanced _ _ _ _ _ _

noncomputable def fixedRequestColours (R : RankedPartial root child prescribed used forbidden) : Finset ℤ :=
  (rankedEdges T root used).image (fun e => edgeSum R.label e.val)

theorem fixed_request_not_label (R : RankedPartial root child prescribed used forbidden)
    {e : T.edgeSet} (he : e ∈ rankedEdges T root used) {v : V} (hv : v ∈ used) :
    edgeSum R.label e.val ≠ R.label v := by
  intro h
  have eq := R.distinct (mem_key_right.mpr he) (mem_key_left.mpr hv) h
  cases eq

theorem fixed_request_colour_injective (R : RankedPartial root child prescribed used forbidden) :
    Set.InjOn (fun e : T.edgeSet => edgeSum R.label e.val) (rankedEdges T root used : Set T.edgeSet) := by
  intro e he f hf h
  exact Sum.inr.inj (R.distinct (mem_key_right.mpr he) (mem_key_right.mpr hf) h)

theorem fixed_parent_edge_mem (O : RootedOrientation T root)
    (v : {v : V // v ≠ root}) (hv : v.val ∈ used) (hp : O.parent v ∈ used)
    (hn : O.parent v ≠ root) : O.edgeFromChild v ∈ rankedEdges T root used := by
  let e := O.edgeFromChild v
  have he : s(e.val.out.1,e.val.out.2) = s(v.val,O.parent v) := pair_eq_out e
  apply mem_rankedEdges.mpr
  rcases (Sym2.mk_eq_mk_iff (p := (e.val.out.1,e.val.out.2)) (q := (v.val,O.parent v))).mp he
    with h | h
  · have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    rw [h₁,h₂]
    exact ⟨hv,hp,v.property,hn⟩
  · have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    rw [h₁,h₂]
    exact ⟨hp,hv,hn,v.property⟩

end HarmoniousTrees.Compact
