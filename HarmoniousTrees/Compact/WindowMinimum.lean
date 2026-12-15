module

public import HarmoniousTrees.Compact.SavedPath
public import HarmoniousTrees.Compact.WindowReady

@[expose] public section

/-! Reserve one complete interval for the minimum. Only its interior
is filled here. Its remaining off-path descendants are left for the
final bounded forest. -/

namespace HarmoniousTrees.Compact

def pathMinimumCost (D E : ℕ) := 3*(10*(20*(22+D)+1)+7*E+1)

private theorem cost_bounds (h n M E : ℕ) (hh : 0 < h) (hn : n ≤ M*h) :
    let r := 10*((20*(22+n)+1:ℕ):ℤ)+6*((E:ℤ)*h)+(E:ℤ)*h+1
    0 ≤ r ∧ 3*r ≤ ((pathMinimumCost M E:ℕ):ℤ)*h := by
  intro r
  have hh' : 1 ≤ (h:ℤ) := by omega
  have hCount' : (n:ℤ) ≤ (M:ℤ)*h := by exact_mod_cast hn
  constructor
  · unfold r
    positivity
  · unfold r pathMinimumCost
    push_cast
    linarith only [hCount',hh']

namespace WindowReady

variable {V J : Type*} [DecidableEq V] [Fintype V] {D : ParentDepth V}
  {P : PartialRows D.parent D.root} {target trunk : Finset V} {K : ℕ}
  (W : WindowReady J D P target trunk 1 K)

set_option maxHeartbeats 800000 in
theorem finish_path (Q : PartialRows D.parent D.root) (hKeep : RoundPiece.Keeps P Q)
    (ambient off : Finset V) (hUse : ∀ v ∈ Q.used, v ∈ ambient)
    (hCover : ∀ v ∈ off, v ∉ W.saved → v ∈ Q.used)
    (hAway : ∀ v ∈ W.saved, v ∉ Q.used) (hSaved : W.saved ⊆ ambient)
    (hTemp : Q.temporary = W.boundary) (hB : Q.Balanced 0)
    (h M E : ℕ) (hh : 0 < h) (hM : ambient.card ≤ M*h)
    (hE : ∀ a ∈ Q.rows.map Prod.snd, |a| ≤ (E:ℤ)*h) :
    ∃ R : PartialRows D.parent D.root, ∃ lo hi : ℤ, RoundPiece.Keeps Q R ∧ R.temporary = ∅ ∧
      R.Balanced lo ∧ (∀ x ∈ R.rows.map Prod.snd, lo ≤ x ∧ x ≤ hi) ∧
      -((pathMinimumCost M E : ℕ):ℤ)*h ≤ lo ∧ hi ≤ ((pathMinimumCost M E:ℕ):ℤ)*h ∧
      R.used.toFinset.card ≤ M*h ∧ (off \ R.used.toFinset).card ≤ K := by
  obtain ⟨p,hK,hRest,hIn,hUp,hLow,hPos,hPos'⟩ := W.last rfl
  obtain ⟨hu,huv⟩ := hKeep _ hUp
  obtain ⟨hl,hlv⟩ := hKeep _ hLow
  obtain ⟨R,lo,hT,hBal,hKept,_,_,hUsed,he,hRange⟩ := Q.exists_saved_path_data
    (p.middleVertices 1) (p.middleVertices 13) p.bareInternal_nodup
    (by simp [PathPlace.middleVertices]) (by simp [PathPlace.middleVertices])
    (fun v hv => hAway v (hIn (List.mem_toFinset.mpr hv))) hu (hTemp.trans hRest)
    (huv.symm ▸ hPos.ne') (hlv.symm ▸ hPos'.ne') p.bare_middle_edge p.bare_first_gap
    p.bare_second_gap hE hB
  let r := Q.savedRadius ((E:ℤ)*h)
  have hCount : (Q.rows.map Prod.snd).toFinset.card ≤ M*h := by
    have hs : Q.used.toFinset ⊆ ambient := fun _ hv => hUse _ (List.mem_toFinset.mp hv)
    have ha := (Finset.card_le_card hs).trans hM
    rw [List.toFinset_card_of_nodup Q.values_nodup,List.length_map]
    rwa [PartialRows.used,List.toFinset_card_of_nodup Q.keys_nodup,List.length_map] at ha
  have hc : 0 ≤ r ∧ 3*r ≤ ((pathMinimumCost M E:ℕ):ℤ)*h := cost_bounds h _ M E hh hCount
  obtain ⟨hPosR,hCost⟩ := hc
  refine ⟨R,lo,3*r,hKept,hT,hBal,hRange,?_,hCost,?_,?_⟩
  · change lo = -(2*r) at he
    linarith only [hPosR,he,hCost]
  · apply le_trans _ hM
    apply Finset.card_le_card
    intro v hv
    rw [List.mem_toFinset,hUsed,List.mem_append] at hv
    exact hv.elim (hUse _) (fun hv => hSaved (hIn (List.mem_toFinset.mpr hv)))
  · apply le_trans _ hK
    apply Finset.card_le_card
    intro v hv
    obtain ⟨hOff,hN⟩ := Finset.mem_sdiff.mp hv
    by_contra h
    exact hN (List.mem_toFinset.mpr (hKept v (hCover v hOff h)).1)

end WindowReady
end HarmoniousTrees.Compact
