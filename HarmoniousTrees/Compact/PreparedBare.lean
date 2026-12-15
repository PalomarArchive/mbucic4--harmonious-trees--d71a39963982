module

public import HarmoniousTrees.Compact.PreparedClosing
public import HarmoniousTrees.Compact.BareForest

@[expose] public section

/-! Prepare a bare interval for placement by a closing round. -/

namespace HarmoniousTrees.Compact.PartialRows

open TwoRootedChains

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V}

theorem bare_prepared_values (w x : ℤ) :
    preparedValues bareClosingGroup [] w x = [x,w] := by
  simp [preparedValues,bareClosingGroup,ClosingGroup.rows,ClosingGroup.chainLabels,
    RootedChains.labels,rawStart,bareSeed,evalRaw,RootedChains.start]

def prepareBareClosing (base : PartialRows parent root)
    {p q head spare : V} (left right : List V)
    (hKeys : ([head,spare] ++ left ++ right).Nodup)
    (hLeftLen : left.length = 10) (hRightLen : right.length = 10)
    (hp : p ∈ base.used) (hq : q ∈ base.used)
    (hp₀ : base.value p ≠ 0) (hq₀ : base.value q ≠ 0)
    (hEdge : parent spare = head)
    (hLeft : (p :: left ++ [head]).IsChain (fun a b => parent b = a))
    (hRight : (spare :: right ++ [q]).IsChain (fun a b => parent b = a)) :
    PreparedClosing base where
  group := bareClosingGroup
  negative := []
  negative_nodup := List.nodup_nil
  keys := ([head,spare] ++ left ++ right).toFinset
  restore := {q}
  install := by
    intro w x K reserved old hKeep hBase hKeyFresh hRes hValN hValFresh
    have hTemp : q ∈ old.temporary := hRes (Finset.mem_singleton_self _)
    have hPX := hKeep p hp
    have hQX := hKeep q hq
    have hhValN : ([x,w] : List ℤ).Nodup := bare_prepared_values _ _ ▸ hValN
    have hNe : x ≠ w := by simpa using hhValN
    have hX : x ∉ old.rows.map Prod.snd := hValFresh x
      ((bare_prepared_values w x).symm ▸ List.mem_cons_self)
    have hW : w ∉ old.rows.map Prod.snd := hValFresh w
      ((bare_prepared_values w x).symm ▸ List.mem_cons_of_mem _ List.mem_cons_self)
    obtain ⟨Q,hQKeys,hQRes,hQTemp,hQT,hQB⟩ := old.install_bare_closing_group left right hKeys
      hLeftLen hRightLen (fun v hv => hKeyFresh v (List.mem_toFinset.mpr hv))
      hPX.1 hTemp (hPX.2.symm ▸ hp₀) (hQX.2.symm ▸ hq₀) hEdge hLeft hRight w x
      hNe hW hX reserved
    refine ⟨Q,congrArg List.toFinset hQKeys,hQRes,hQTemp,hQT,?_⟩
    intro a ha
    rw [bare_prepared_values]
    rcases hQB a ha with rfl|rfl|⟨hFresh,hBound⟩
    · exact Or.inl List.mem_cons_self
    · exact Or.inl (List.mem_cons_of_mem _ List.mem_cons_self)
    · exact Or.inr ⟨hFresh,hBound.trans (by
        rw [hPX.2,hQX.2]
        have hPBound := hBase _ (base.value_mem_rows hp)
        have hQBound := hBase _ (base.value_mem_rows hq)
        unfold auxiliaryClosingBound
        linarith)⟩

end HarmoniousTrees.Compact.PartialRows
