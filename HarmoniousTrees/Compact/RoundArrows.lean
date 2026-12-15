module

public import HarmoniousTrees.Compact.RoundPieces
public import HarmoniousTrees.Compact.GraphClosingRound
public import HarmoniousTrees.Compact.ArrowPatch

@[expose] public section

/-! A prescribed arrow chain on exposed graph vertices is a closing
round piece. -/

namespace HarmoniousTrees.Compact.RoundPiece

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V}

def fromArrows (keys : List V) (arrows : List (ℤ × ℤ)) (input output : List ℤ) :
    RoundPiece V :=
  ⟨keys.toFinset,∅,(arrows.map Prod.fst).toFinset,input,output⟩

theorem fromArrows_installable (base : PartialRows parent root)
    (keys : List V) (arrows : List (ℤ × ℤ)) (input output : List ℤ)
    (hKeys : keys.Nodup) (hParent : ∀ v ∈ keys, parent v ∈ base.used)
    (hShift : (keys.map (base.value ∘ parent)).Perm (arrows.map (fun e => e.2-e.1)))
    (hRows : (arrows.map Prod.fst).Nodup)
    (hTransfer : (input ++ arrows.map Prod.snd).Perm (arrows.map Prod.fst ++ output))
    (ambient : Finset V) (reserved : Finset ℤ) (accept : ℤ → Prop)
    (hAccept : ∀ a ∈ arrows.map Prod.fst, accept a) :
    (fromArrows keys arrows input output).Installable base ambient reserved accept := by
  intro P hKeep _ hReady
  have hKept : keys.map (P.value ∘ parent) = keys.map (base.value ∘ parent) := by
    apply List.map_congr_left
    intro v hv
    exact (hKeep _ (hParent v hv)).2
  obtain ⟨Q,hKey,hVal,hRes,hTemp,hCols⟩ := P.exists_arrow_patch keys hKeys
    (fun v hv => hReady.1 v (List.mem_toFinset.mpr hv))
    (fun v hv => (hKeep _ (hParent v hv)).1) arrows (hKept.symm ▸ hShift)
    hRows (fun y hy => hReady.2.2 y (List.mem_toFinset.mpr hy))
  refine ⟨Q,⟨?_,hRes,hTemp,Q.arrow_transfer arrows hRes hVal hCols hTransfer,?_,?_⟩⟩
  · ext v
    simpa only [fromArrows,List.mem_toFinset] using hKey.mem_iff (a := v)
  · intro y hy
    exact Or.inl (List.mem_toFinset.mpr (hVal ▸ hy))
  · exact fun y hy => hAccept y (hVal ▸ hy)

end HarmoniousTrees.Compact.RoundPiece
