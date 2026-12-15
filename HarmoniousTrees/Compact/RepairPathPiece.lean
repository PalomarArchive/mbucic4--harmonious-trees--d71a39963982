module

public import HarmoniousTrees.Compact.RepairBridges
public import HarmoniousTrees.Compact.RoundPieces

@[expose] public section

/-! Treat the two bridges around a repaired middle edge as one neutral
piece of the protected repair. -/

namespace HarmoniousTrees.Compact.RoundPiece

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V}

def repairBridges (left right : List V) (head lower : V) : RoundPiece V :=
  ⟨(left ++ right).toFinset,{head,lower},∅,[],[]⟩

theorem repairBridges_installable (base : PartialRows parent root)
    {upper lower head child : V} (left right : List V)
    (hKeys : (left ++ right).Nodup) (hLeftLen : left.length = 10) (hRightLen : right.length = 10)
    (hUpper : upper ∈ base.used) (hLower : lower ∈ base.used)
    (hHead : head ∈ base.used) (hChild : child ∈ base.used) (hNe : lower ≠ head)
    (hU₀ : base.value upper ≠ 0) (hL₀ : base.value lower ≠ 0)
    (hH₀ : base.value head ≠ 0) (hC₀ : base.value child ≠ 0)
    (hLeft : (upper :: left ++ [head]).IsChain (fun a b => parent b = a))
    (hRight : (child :: right ++ [lower]).IsChain (fun a b => parent b = a))
    (ambient : Finset V) (reserve : Finset ℤ) (C : ℤ)
    (hC : 5*((20*(20+ambient.card+reserve.card)+1 : ℕ):ℤ) +
      6*(|base.value upper|+|base.value lower|+|base.value head|+|base.value child|) ≤ C) :
    (repairBridges left right head lower).Installable base ambient reserve (fun a => |a| ≤ C) := by
  intro P hKeep hAmbient hReady
  have hU := hKeep _ hUpper
  have hL := hKeep _ hLower
  have hH := hKeep _ hHead
  have hC' := hKeep _ hChild
  have hLo : lower ∈ P.temporary := hReady.2.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hHd : head ∈ P.temporary := hReady.2.1 (Finset.mem_insert_self _ _)
  obtain ⟨Q,hQKey,hQR,hQT,hTransfer,hBound⟩ := P.restore_repair_bridges left right hKeys
    (fun v hv => hReady.1 v (List.mem_toFinset.mpr hv)) hLeftLen hRightLen hU.1 hLo hHd hC'.1 hNe
    (hU.2.symm ▸ hU₀) (hL.2.symm ▸ hL₀) (hH.2.symm ▸ hH₀) (hC'.2.symm ▸ hC₀) hLeft hRight reserve
  have hCard : (P.rows.map Prod.snd).toFinset.card ≤ ambient.card := by
    have h : (P.rows.map Prod.fst).toFinset ⊆ ambient := fun _ h => hAmbient _ (List.mem_toFinset.mp h)
    rw [List.toFinset_card_of_nodup P.values_nodup,List.length_map]
    simpa only [List.toFinset_card_of_nodup P.keys_nodup,List.length_map] using Finset.card_le_card h
  refine ⟨Q,⟨congrArg List.toFinset hQKey,hQR,hQT,hTransfer,fun a ha => Or.inr (hBound a ha).1,?_⟩⟩
  intro a ha
  have h := (hBound a ha).2
  rw [hU.2,hL.2,hH.2,hC'.2] at h
  refine h.trans (le_trans ?_ hC)
  apply add_le_add _ le_rfl
  apply mul_le_mul_of_nonneg_left _ (by decide)
  exact_mod_cast (show 20*(20+(P.rows.map Prod.snd).toFinset.card+reserve.card)+1 ≤
      20*(20+ambient.card+reserve.card)+1 by omega)

end HarmoniousTrees.Compact.RoundPiece
