module

public import HarmoniousTrees.Compact.DenseBatchStep
public import HarmoniousTrees.Compact.DenseLeafRepairBatch

@[expose] public section

/-! Complete a leaf-model batch using its good matching rows and individual repairs. -/

open Finset
open scoped Classical

namespace HarmoniousTrees.CompactDense

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {n s K : ℕ} [NeZero n]

theorem match_and_repair_dense_leaf_batch (T : SimpleGraph V) [DecidableRel T.Adj] (S R : Finset V)
    (hAway : Disjoint R S) (hIndependent : ∀ v ∈ R, ∀ w ∈ R, ¬T.Adj v w)
    (hEarlier : ∀ v ∈ R, (S ∩ T.neighborFinset v).card ≤ 2)
    (f : V → ZMod n) (hPart : DensePartial T S f) (batch : Fin s ↪ V) (hBatch : ∀ i, batch i ∈ R)
    (parent : Fin s → S) (hParent : ∀ i, T.Adj (batch i) (parent i).val)
    (hOnly : ∀ i w, w ∈ S → T.Adj (batch i) w → w=(parent i).val)
    (labels colours : Finset (ZMod n)) (P : Finset (Fin s × ZMod n))
    (hMatch : PairMatching (fun i => f (parent i)) labels colours P)
    (draw : ZMod n → Fin 3) (hLabels : ∀ x ∈ labels, draw x ≠ 2) (hColours : ∀ x ∈ colours, draw x ≠ 2)
    {p : ℝ} (hDraw : HeldLeafSuccess (K := K) p draw) (hK : 0 < K)
    (B : ℕ) (hRoom : ((B*(3+K)+2*(1+K) : ℕ) : ℝ) ≤ (n : ℝ)*p^4/2) (c : ZMod n) :
    let gap := R.card-P.card+(S.image f ∩ labels).card+(denseUsedColours T S f ∩ colours).card
    (denseHeldBan T S f draw c).card+3*gap ≤ B →
    ∃ (g : V → ZMod n) (selected : Finset V), selected ⊆ R ∧ DensePartial T (R ∪ S) g ∧
      (∀ w ∈ S, g w=f w) ∧ (∀ w ∈ selected, g w ∈ labels) ∧
      (∀ w ∈ R \ selected, draw (g w)=2) ∧
      (∀ y ∈ denseUsedColours T (R ∪ S) g, draw y ≠ 2 → y ∈ denseUsedColours T S f ∪ colours) ∧
      R.card ≤ selected.card+gap ∧ (denseHeldBan T (R ∪ S) g draw c).card ≤ (denseHeldBan T S f draw c).card+3*gap := by
  intro gap hBudget
  have hNew (i : Fin s) : batch i ∉ S := fun h => disjoint_left.mp hAway (hBatch i) h
  have hOnly' (i : Fin s) (w : V) (hw : w ∈ (S : Set V) ∪ Set.range batch) (h : T.Adj (batch i) w) :
      w=(parent i).val := by
    rcases hw with hw | ⟨j,rfl⟩
    · exact hOnly i w hw h
    · exact (hIndependent (batch i) (hBatch i) (batch j) (hBatch j) h).elim
  obtain ⟨g,hG,hExt,hGood,hMatched,hOldColors,hSize⟩ := extend_dense_partial_batch T S f hPart batch parent
    hNew hParent hOnly' labels colours P hMatch
  let good := cleanDenseMatching (fun i => f (parent i)) P (S.image f) (denseUsedColours T S f)
  let selected := (univ : Finset good).image (fun q => batch q.val.1)
  let newS := S ∪ selected
  let remaining := R \ selected
  have hSelected : selected ⊆ R := by
    intro w hw
    obtain ⟨q,_,rfl⟩ := mem_image.mp hw
    exact hBatch q.val.1
  have hRemaining : remaining.card ≤ gap := by
    change P.card ≤ selected.card+(S.image f ∩ labels).card+(denseUsedColours T S f ∩ colours).card at hSize
    rw [card_sdiff_of_subset hSelected]
    dsimp only [gap]
    omega
  have hBan : denseHeldBan T newS g draw c ⊆ denseHeldBan T S f draw c := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact mem_insert_self _ _
    · obtain ⟨hx,hDraw'⟩ := mem_filter.mp hx
      apply mem_insert_of_mem ∘ mem_filter.mpr
      refine ⟨?_,hDraw'⟩
      rcases mem_union.mp hx with hx | hx
      · obtain ⟨w,hw,rfl⟩ := mem_image.mp hx
        rcases mem_union.mp hw with hw | hw
        · rw [hExt w hw]
          exact mem_union_left _ (mem_image_of_mem _ hw)
        · exact (hLabels _ (hMatched w hw) hDraw').elim
      · rcases mem_union.mp (hOldColors hx) with hx | hx
        · exact mem_union_right _ hx
        · exact (hColours _ hx hDraw').elim
  have hNo : Disjoint remaining newS := by
    apply disjoint_left.mpr
    intro w hw h
    obtain ⟨hR,hNot⟩ := mem_sdiff.mp hw
    exact (mem_union.mp h).elim (fun h => disjoint_left.mp hAway hR h) hNot
  have hNeighbors (w : V) (hw : w ∈ remaining) : newS ∩ T.neighborFinset w=S ∩ T.neighborFinset w := by
    ext v
    simp only [newS,mem_union,mem_inter]
    refine ⟨fun ⟨hu,hv⟩ => ⟨hu.resolve_right (fun hs => ?_),hv⟩,fun h => ⟨Or.inl h.1,h.2⟩⟩
    exact hIndependent w (mem_sdiff.mp hw).1 v (hSelected hs) ((T.mem_neighborFinset _ _).mp hv)
  obtain ⟨full,hFull,hKeep,hFinRepair,hPres,hFinalCount⟩ := repair_dense_leaf_independent T draw hDraw hK B hRoom
    remaining newS hNo (fun v hv w hw => hIndependent v (mem_sdiff.mp hv).1 w (mem_sdiff.mp hw).1)
    (fun v hv => by rw [hNeighbors v hv]; exact hEarlier v (mem_sdiff.mp hv).1) g hG c
    ((add_le_add (card_le_card hBan) (Nat.mul_le_mul_left 3 hRemaining)).trans hBudget)
  have hSet : remaining ∪ newS=R ∪ S := by
    ext w
    simp only [remaining,newS,mem_union,mem_sdiff]
    have h (hw : w ∈ selected) := hSelected hw
    tauto
  rw [hSet] at hFull hPres hFinalCount
  refine ⟨full,selected,hSelected,hFull,fun w hw => (hKeep w (mem_union_left _ hw)).trans (hExt w hw),
    ?_,hFinRepair,fun y hy hn => hOldColors (hPres y hy hn),?_,?_⟩
  · intro w hw
    rw [hKeep w (mem_union_right _ hw)]
    exact hMatched w hw
  · have hCover := card_sdiff_add_card_eq_card hSelected
    change remaining.card+selected.card=R.card at hCover
    omega
  · exact hFinalCount.trans (add_le_add (card_le_card hBan) (Nat.mul_le_mul_left 3 hRemaining))

end

end HarmoniousTrees.CompactDense
