module

public import HarmoniousTrees.Compact.PreparedClosing
public import HarmoniousTrees.Compact.FreeForest

@[expose] public section

/-! Prepare a real or simulated branch and its bounded forest as a
closing place. -/

namespace HarmoniousTrees.Compact.FreePacket

open RootedChains TwoRootedChains

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V}
  {base : PartialRows parent root} (F : FreePacket base)
  {T : SimpleGraph V} {O : RootedOrientation T root}
  {order : List {v : V // v ≠ root}}

def prepareClosing
    (schedule : O.BoundaryOrderedForest (F.rows.map Prod.fst) order) (hOrder : order ≠ [])
    (hActual : ∀ v : {v : V // v ≠ root}, parent v.val = O.parent v)
    (hTemp : F.temporary = ∅) (hDistinct : (order.map Subtype.val).Nodup)
    (hDisjoint : (order.map Subtype.val).Disjoint (F.rows.map Prod.fst)) :
    PreparedClosing base where
  group := F.closingGroup schedule hOrder
  negative := []
  negative_nodup := List.nodup_nil
  keys := (F.rows.map Prod.fst ++ order.map Subtype.val).toFinset
  restore := ∅
  install := by
    intro w x K reserved P hKeep hBase hKeyFresh hRes hValN hValFresh
    let R := F.rebase P hKeep (fun v hv => hKeyFresh v (List.mem_toFinset.mpr
      (List.mem_append_left _ hv)))
    let g := F.closingGroup schedule hOrder
    have hLabels : (R.translated x).map Prod.snd ++ g.chainLabels.map (evalRaw w x) =
        preparedValues g [] w x := by
      simp only [preparedValues,ClosingGroup.rows,List.map_append,List.map_nil,List.append_nil]
      congr 1
      change (R.translated x).map Prod.snd = F.seedRows.map (evalRaw w x)
      simp only [seedRows,translated_labels,List.map_map,Function.comp_def]
      apply List.map_congr_left
      intro a _
      simp [evalRaw]
    have hFullN : ((R.translated x).map Prod.snd ++ g.chainLabels.map (evalRaw w x)).Nodup := by
      rw [hLabels]
      exact hValN
    have hFresh (a : ℤ)
        (ha : a ∈ (R.translated x).map Prod.snd ++ g.chainLabels.map (evalRaw w x)) :
        a ∉ P.rows.map Prod.snd := hValFresh a (hLabels ▸ ha)
    obtain ⟨Q,hQKey,hQVal,hQRes,hQTemp,hQTransfer⟩ := R.install_closing_group hActual
      schedule hOrder w x (fun a ha => hFresh a (List.mem_append_left _ ha)) hDistinct
      (fun v hv => ⟨hKeyFresh v (List.mem_toFinset.mpr (List.mem_append_right _ hv)),
        fun h => hDisjoint hv h⟩) (List.nodup_append.mp hFullN).2.1
      (fun a ha => ⟨hFresh a (List.mem_append_right _ ha),fun hm =>
        (List.nodup_append.mp hFullN).2.2 _ hm _ ha rfl⟩)
    refine ⟨Q,congrArg List.toFinset hQKey,hQRes,hQTemp.trans hTemp,hQTransfer,?_⟩
    intro a ha
    exact Or.inl ((hQVal.trans hLabels) ▸ ha)

end HarmoniousTrees.Compact.FreePacket
