module

public import HarmoniousTrees.Compact.DenseLaneRepair

@[expose] public section

/-! Insert all remaining groups from the reserved labels and colours. -/

open Finset
open scoped BigOperators Classical ZMod

namespace HarmoniousTrees.CompactDense

open PathDraw

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]
  {S R A J : Finset V} {n : ℕ} [NeZero n] {c : Bool} {f : V → ZMod n}
  {p : ℝ} {d : ZMod n → PathCoin} {X : Finset (ZMod n)}

namespace PathBatch

variable (B : PathBatch T S R A c n)

set_option maxRecDepth 3200 in
set_option maxHeartbeats 1100000 in
theorem repair_many (hn : 6 < n) (hd : repairs p d) (hEarly : ∀ v ∈ R, (S ∩ T.neighborFinset v).card ≤ 2)
    (hJ : J ⊆ R) (hF : DensePartial T (B.filled J) f)
    (hAl : B.aligned J f) (hGood : ∀ v ∈ J, f v ∈ X)
    (K : Finset V) (hK : K ⊆ R) (hApart : Disjoint K J)
    (hRoom : ((6*(expense d T (B.filled J) f + 6*K.card) : ℕ):ℝ) ≤ (n:ℝ)*pathMenuProbability p/2) :
    ∃ g, DensePartial T (B.filled (K ∪ J)) g ∧ (∀ w ∈ B.filled J, g w=f w) ∧
      B.aligned (K ∪ J) g ∧ (∀ v ∈ K ∪ J, g v ∈ X ∪ Y d) ∧
      (B.filled (K ∪ J)).image g ⊆ (B.filled J).image f ∪ Y d ∧
      denseUsedColours T (B.filled (K ∪ J)) g ⊆ denseUsedColours T (B.filled J) f ∪ colours d ∧
      expense d T (B.filled (K ∪ J)) g ≤ expense d T (B.filled J) f + 6*K.card := by
  induction K using Finset.induction_on with
  | empty =>
    rw [empty_union,card_empty,mul_zero,add_zero]
    exact ⟨f,hF,fun _ _ => rfl,hAl,fun v hv => mem_union_left _ (hGood _ hv),
      subset_union_left,subset_union_left,le_rfl⟩
  | @insert v K hNot ih =>
    obtain ⟨hv,hSub⟩ := insert_subset_iff.mp hK
    have hdj : Disjoint K J := hApart.mono_left (subset_insert _ _)
    have hUnion := union_subset hSub hJ
    have hn' : v ∉ K ∪ J := fun h => (mem_union.mp h).elim hNot
      (disjoint_left.mp hApart (mem_insert_self _ _))
    rw [card_insert_of_notMem hNot] at hRoom
    have hPre : ((6*(expense d T (B.filled J) f + 6*K.card) : ℕ):ℝ) ≤
        (n:ℝ)*pathMenuProbability p/2 :=
      (Nat.cast_le.mpr (by omega : 6*(expense d T (B.filled J) f + 6*K.card) ≤
        6*(expense d T (B.filled J) f + 6*(K.card+1)))).trans hRoom
    obtain ⟨g,hG,hKeep,hAl',hGood',hRows,hCols,hFee⟩ := ih hSub hdj hPre
    obtain ⟨x,hL,hC,hLD,hCD⟩ := pick_lane hn hd T S (B.filled (K ∪ J)) g c v (hEarly v hv)
      ((Nat.cast_le.mpr (Nat.mul_le_mul_left 6 hFee)).trans hPre)
    obtain ⟨u,hU,hOld,hNew,hX,hY⟩ := B.place _ hUnion v hv hn' g hG x hLD hCD
    rw [insert_union,card_insert_of_notMem hNot]
    refine ⟨u,hU,fun w hw => (hOld w (B.mono subset_union_right hw)).trans (hKeep _ hw),
      B.aligned_next hUnion hv hOld hNew hAl',?_,?_,?_,?_⟩
    · intro w hw
      rcases mem_insert.mp hw with rfl | hw
      · rw [hNew _ (B.member _ hv),B.origin _ hv,add_zero]
        exact mem_union_right _ (hL (laneLabels_mem _ _))
      rw [hOld _ (B.sub hUnion hw)]
      exact hGood' _ hw
    · exact hX.trans (union_subset hRows (hL.trans subset_union_right))
    · exact hY.trans (union_subset hCols (hC.trans subset_union_right))
    · have hFee' := Nat.add_le_add (charge (Y d) hX) (charge (colours d) hY)
      have hl := laneLabels_card hn c x
      have hc : (laneIncoming T S g v x).card ≤ 2 := card_image_le.trans (hEarly _ hv)
      unfold expense at hFee ⊢
      omega

end PathBatch

end

end HarmoniousTrees.CompactDense
