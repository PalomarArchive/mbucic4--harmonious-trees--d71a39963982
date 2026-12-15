module

public import HarmoniousTrees.Compact.DenseLaneFill

@[expose] public section

/-! Execute one batch, using its matching first and the individual repair catalogue for the leftover vertices. -/

open Finset
open scoped BigOperators Classical ZMod

namespace HarmoniousTrees.CompactDense

open PathDraw

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]
  {S R A : Finset V} {n : ℕ} [NeZero n] {c : Bool} {f : V → ZMod n}
  {p : ℝ} {d : ZMod n → PathCoin} {X C : Finset (ZMod n)} {q loss : ℕ}

namespace PathBatch

variable (B : PathBatch T S R A c n)

set_option maxRecDepth 3200 in
set_option maxHeartbeats 1000000 in
theorem run (hn : 6 < n) (hd : repairs p d) (hF : DensePartial T S f)
    (H : DenseLeafStage T S R X C q)
    (hSep : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → Disjoint (laneLabels c x) (laneLabels c y))
    (hRow : Disjoint (laneSupport c X) (Y d)) (hCol : Disjoint C (colours d))
    (hLoss : q + (S.image f ∩ laneSupport c X).card + (denseUsedColours T S f ∩ C).card ≤ loss)
    (hRoom : ((6*(expense d T S f + 6*loss) : ℕ):ℝ) ≤ (n:ℝ)*pathMenuProbability p/2) :
    ∃ g, DensePartial T A g ∧ (∀ w ∈ S, g w=f w) ∧
      B.aligned R g ∧ (∀ v ∈ R, g v ∈ X ∪ Y d) ∧
      A.image g ⊆ S.image f ∪ laneSupport c X ∪ Y d ∧
      denseUsedColours T A g ⊆ denseUsedColours T S f ∪ C ∪ colours d ∧
      expense d T A g ≤ expense d T S f + 6*loss := by
  obtain ⟨D,val,hSub,P,hX,hC,hGap⟩ := H.lane_plan hF hSep
  obtain ⟨g,hG,hOld,hAl,hAt,hU,hW⟩ := B.planned hF hSub val P D (Subset.refl _)
  have hRows : (B.filled D).image g ⊆ S.image f ∪ laneSupport c X := by
    refine hU.trans (union_subset_union (Subset.refl _) ?_)
    intro z hz
    obtain ⟨v,hv,hz⟩ := mem_biUnion.mp hz
    exact mem_biUnion.mpr ⟨_,hX v hv,hz⟩
  have hCols : denseUsedColours T (B.filled D) g ⊆ denseUsedColours T S f ∪ C := by
    refine hW.trans (union_subset_union (Subset.refl _) ?_)
    intro z hz
    obtain ⟨v,hv,hz⟩ := mem_biUnion.mp hz
    exact hC v hv hz
  have hCost := expense_mono hRows hCols hRow hCol
  have hFee : expense d T (B.filled D) g + 6*(R \ D).card ≤ expense d T S f + 6*loss := by
    rw [card_sdiff_of_subset hSub]
    omega
  obtain ⟨u,hPart,hKeep,hAl',hGood,hRows',hCols',hCost'⟩ :=
    B.repair_many hn hd H.earlier hSub hG hAl (X := X) (fun v hv => by rw [hAt v hv]; exact hX v hv)
      (R \ D) sdiff_subset sdiff_disjoint
      ((Nat.cast_le.mpr (Nat.mul_le_mul_left 6 hFee)).trans hRoom)
  rw [sdiff_union_of_subset hSub] at hPart hAl' hGood hRows' hCols' hCost'
  rw [B.finish] at hPart hRows' hCols' hCost'
  exact ⟨u,hPart,fun w hw => (hKeep w (B.initial_sub _ hw)).trans (hOld w hw),hAl',hGood,
    hRows'.trans (union_subset_union hRows (Subset.refl _)),
    hCols'.trans (union_subset_union hCols (Subset.refl _)),hCost'.trans hFee⟩

end PathBatch

end

end HarmoniousTrees.CompactDense
