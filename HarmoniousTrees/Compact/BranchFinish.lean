module

public import HarmoniousTrees.Compact.BranchFields
public import HarmoniousTrees.Compact.PlaceSchedule

@[expose] public section

/-! Pack complete triples of the unused branches, leaving aside the
optional last place, and execute the ordinary layers over the tree. -/

namespace HarmoniousTrees.Compact

variable {V W J : Type*} [Fintype V] [DecidableEq V] [DecidableEq W]
  {T : SimpleGraph V} {D : ParentDepth V}

theorem ReservedPlaces.pick_remaining [Fintype J] {sites : Finset W} {r saved : ℕ}
    (A : ReservedPlaces sites r saved) (h : Fintype.card J ≤ A.remaining.card) :
    ∃ pick : J ↪ sites, ∀ j, pick j ∉ Set.range A.repairs ∧ pick j ∉ Set.range A.last := by
  obtain ⟨e⟩ : Nonempty (J ↪ A.remaining) :=
    Function.Embedding.nonempty_of_card_le (by simpa using h)
  have hIn (j) := (A.remaining_spec _).mp (e j).property
  choose hSites hFree using hIn
  let pick : J ↪ sites := ⟨fun j => ⟨(e j).val,hSites j⟩,fun i j he =>
    e.injective (Subtype.ext (congrArg (fun v : sites => v.val) he))⟩
  exact ⟨pick,hFree⟩

namespace RetainedBranch

set_option maxHeartbeats 850000 in
theorem finish_layers (O : RootedOrientation T D.root)
    (hParent : ∀ v : {v : V // v ≠ D.root}, D.parent v.val = O.parent v)
    (P : PartialRows D.parent D.root) (hTmp : P.temporary = ∅)
    (target seeds : Finset V)
    {sites : Finset W} {r saved : ℕ} (A : ReservedPlaces sites r saved)
    (branch : sites → RetainedBranch D) (K : ℕ)
    (hPair : Pairwise (fun i j => Disjoint (branch i).hull (branch j).hull))
    (hHull : ∀ i, (branch i).hull.card ≤ K ∧ (branch i).hull ⊆ target)
    (hSaved : D.heldSet P.used.toFinset seeds ⊆ target)
    (hDis : ∀ i, i ∉ Set.range A.last → Disjoint (D.heldSet P.used.toFinset seeds) (branch i).hull)
    (hReady : ∀ i, i ∉ Set.range A.repairs → ∃ F : FreePacket P, F.temporary = ∅ ∧ F.spare ∉ P.used ∧
      F.taken ⊆ (branch i).hull ∧ ∀ a ∈ F.rows.map Prod.snd, a ∈ P.rows.map Prod.snd)
    {levels batches M : ℕ} (hCount : (levels+1)*batches*3 ≤ A.remaining.card)
    {a b c : ℤ} {ambient : Finset V}
    (L : TripleSupplies (Fin (levels+1) × Fin batches) P target ambient (K+2^K) a b c)
    (trunk : Finset V) (hg : D.root ∈ trunk)
    (hTrunk : ∀ v ∈ trunk, v ∈ P.used) (hPar : ∀ v ∈ target, D.parent v ∈ target)
    (hBound : ∀ v, D.layer hg v ≤ levels+1)
    (hSize : (target \ P.used.toFinset).card ≤ batches*M)
    (hUse : ∀ v ∈ P.used, v ∈ target) (hAmbient : target ⊆ ambient)
    (hc : 0 < c) (hab : 0 ≤ a*b) (hMoves : b ≠ -a)
    (hOld : P.Balanced 0) (H : ℤ) (hH : 0 ≤ H)
    (hB : ∀ x ∈ P.rows.map Prod.snd, |x| ≤ H) :
    ∃ R : PartialRows D.parent D.root,
      RowPhase P R ambient target (D.heldSet P.used.toFinset seeds) ∅ (c^(levels+1))
        (layerHeight ambient.card (K+2^K) M a b c H (levels+1)) := by
  let J := Fin (levels+1) × Fin batches
  have hh : Fintype.card (J × Fin 3) ≤ A.remaining.card := by simpa [J] using hCount
  obtain ⟨pick,hPick⟩ := A.pick_remaining hh
  obtain ⟨R⟩ := allocation O hParent P hTmp target seeds (fun j => branch (pick j)) K
    (fun {_ _} h => hPair (pick.injective.ne h)) (fun i => (hHull _).1)
    (fun i => (hHull _).2) hSaved (fun i => hDis _ (hPick i).2) (fun i => hReady _ (hPick i).1)
  exact R.finish L trunk hg (fun v hv _ => hTrunk v hv) hPar hBound hSize hUse hAmbient
    hc hab hMoves hOld H hH hB

end RetainedBranch
end HarmoniousTrees.Compact
