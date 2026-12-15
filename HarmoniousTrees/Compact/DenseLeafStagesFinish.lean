module

public import HarmoniousTrees.Compact.DenseLeafHeldClose
public import HarmoniousTrees.Compact.DenseStarCost

@[expose] public section

/-! From a schedule with bounded losses to the finished rainbow labelling. -/

open Finset
open scoped Classical BigOperators

namespace HarmoniousTrees.CompactDense

open DenseExact

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {n K : ℕ} [NeZero n]

theorem missedLeafMarks_stages (marks : Finset V) (S R : ℕ → Finset V)
    (draw : ZMod n → Fin 3) (f g : V → ZMod n) (labels : ℕ → Finset (ZMod n))
    (loss : ℕ → ℕ) (N : ℕ) (hS : ∀ i < N, S (i+1) = R i ∪ S i)
    (hOld : ∀ v ∈ S 0, g v=f v)
    (hTargets : ∀ i < N, ∀ v ∈ R i, v ∈ marks → ∀ x ∈ labels i, draw x=1)
    (hDone : ∀ i < N, ∃ selected ⊆ R i, (R i).card ≤ selected.card + loss i ∧
      (∀ v ∈ selected, g v ∈ labels i) ∧ (∀ v ∈ R i \ selected, draw (g v)=2)) :
    (missedLeafMarks marks g draw ∩ S N).card ≤
      (missedLeafMarks marks f draw ∩ S 0).card + ∑ i ∈ range N, loss i := by
  let M := missedLeafMarks marks g draw
  have hBase : M ∩ S 0 ⊆ missedLeafMarks marks f draw ∩ S 0 := by
    intro v hv
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hv
    obtain ⟨hm,hd⟩ := mem_filter.mp h₁
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨hm,by rwa [← hOld _ h₂]⟩,h₂⟩
  have h (k : ℕ) (hk : k ≤ N) : (M ∩ S k).card ≤ (M ∩ S 0).card + ∑ i ∈ range k, loss i := by
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨A,hA,hCount,hHit,_⟩ := hDone k hk
      have hSub : M ∩ S (k+1) ⊆ (M ∩ S k) ∪ (R k \ A) := by
        rw [hS k hk]
        intro v hv
        obtain ⟨hm,hs⟩ := mem_inter.mp hv
        rcases mem_union.mp hs with hr | hs
        · obtain ⟨hm',hd⟩ := mem_filter.mp hm
          exact mem_union_right _ (mem_sdiff.mpr ⟨hr,fun ha =>
            hd (hTargets k hk v hr hm' _ (hHit v ha))⟩)
        · exact mem_union_left _ (mem_inter.mpr ⟨hm,hs⟩)
      refine ((card_le_card hSub).trans (card_union_le _ _)).trans ?_
      rw [sum_range_succ,card_sdiff_of_subset hA]
      have := ih (by omega)
      omega
  exact (h N le_rfl).trans (Nat.add_le_add_right (card_le_card hBase) _)

set_option maxHeartbeats 750000 in
theorem rainbow_of_dense_leaf_stages (T : SimpleGraph V) [DecidableRel T.Adj] (hTree : T.IsTree)
    (hN : Fintype.card V=n) (pending : Finset V) (parent : pending → ↑(pendingᶜ : Finset V))
    (hParent : Function.Injective parent) (hLeaf : ∀ v : pending, IsLeafAt T v.val (parent v).val)
    (v : V) (leaves : Finset V) (S R : ℕ → Finset V) (N : ℕ)
    (hv : v ∉ S N) (hHeld : ∀ w ∈ leaves, IsLeafAt T w v)
    (hApart : Disjoint leaves (insert v (S N))) (hAll : leaves ∪ insert v (S N)=pendingᶜ)
    (hEarlier : (S N ∩ T.neighborFinset v).card ≤ 2)
    (hDegree : 2 ≤ T.degree v) (hDegree' : T.degree v < K+2)
    (f : V → ZMod n) (hPart : DensePartial T (S 0) f)
    (r : V) (hr : r ∈ S 0) (hRoot : f r=0)
    (hMarks : ∀ w : pending, (parent w).val ∈ S N ∧ (parent w).val ≠ r)
    {p : ℝ} (draw : ZMod n → Fin 3) (hDraw : HeldLeafSuccess (K := K) p draw)
    (B : ℕ) (hRoom : ((B*(3+K)+2*(1+K) : ℕ) : ℝ) ≤ (n : ℝ)*p^4/2)
    (b e : ℝ) (hExact : DenseExactSampleGood (leafZeroSumModel draw) b)
    (hSize : ∀ i, |((leafModel draw i).card : ℝ)-pending.card| ≤ e)
    (hSmall : 2*(B : ℝ)+e ≤ (n : ℝ)^(1-50*b))
    (labels colours : ℕ → Finset (ZMod n)) (short : ℕ → ℕ)
    (hS : ∀ i < N, S (i+1) = R i ∪ S i)
    (hStages : ∀ i < N, DenseLeafStage T (S i) (R i) (labels i) (colours i) (short i))
    (hLabels : ∀ i < N, ∀ x ∈ labels i, draw x ≠ 2)
    (hColours : ∀ i < N, ∀ x ∈ colours i, draw x ≠ 2)
    (hL : ∀ i j, i < j → j < N → Disjoint (labels i) (labels j))
    (hC : ∀ i j, i < j → j < N → Disjoint (colours i) (colours j))
    (hTargets : ∀ i < N, ∀ w ∈ R i, w ∈ denseLeafMarks pending parent → ∀ x ∈ labels i, draw x=1)
    (small : Finset V) (old : V → ZMod n) (X Z : Finset (ZMod n))
    (hStar : DenseStarFootprint T small (S 0) old f X Z)
    (hX : ∀ i < N, Disjoint X (labels i)) (hZ : ∀ i < N, Disjoint Z (colours i))
    (hBX : ∀ x ∈ X, draw x ≠ 2) (hBZ : ∀ x ∈ Z, draw x ≠ 2)
    (hBudget : (missedLeafMarks (denseLeafMarks pending parent) f draw ∩ S 0).card +
      8*small.card+5+3*(∑ i ∈ range N, short i)+2*leaves.card ≤ B) :
    ∃ label : V → ZMod n, IsRainbowBijection T label := by
  let loss := denseStageLoss T (S 0) f labels colours short
  have hSum : (∑ i ∈ range N, loss i) ≤ (∑ i ∈ range N, short i)+2*small.card :=
    hStar.loss hTree.isAcyclic labels colours short N hX hZ hL hC
  have hBan := hStar.held hTree.isAcyclic draw 0 hBX hBZ
  have hFit : (denseHeldBan T (S 0) f draw 0).card+3*(∑ i ∈ range N, loss i)+4+2*leaves.card ≤ B := by
    omega
  obtain ⟨g,hPart',hOld,hDone,hCost⟩ := execute_dense_leaf_stages T S R labels colours short
    draw hDraw (by omega) B hRoom 0 f hPart N hS hStages hLabels hColours hL hC
    (by change (denseHeldBan T (S 0) f draw 0).card+3*(∑ i ∈ range N, loss i) ≤ B; omega)
  have hMembership (k) (hk : k ≤ N) : r ∈ S k := by
    induction k with
    | zero => exact hr
    | succ k ih => rw [hS k hk]; exact mem_union_right _ (ih (by omega))
  have hRoot' := (hOld r hr).trans hRoot
  have hMark' (w : pending) : (parent w).val ∈ S N ∧ g (parent w) ≠ 0 :=
    ⟨(hMarks w).1,fun he => (hMarks w).2
      (hPart'.1 (hMarks w).1 (hMembership N le_rfl) (he.trans hRoot'.symm))⟩
  have hAllMarks : denseLeafMarks pending parent ⊆ S N := by
    intro x hx
    obtain ⟨w,_,rfl⟩ := mem_image.mp hx
    exact (hMarks w).1
  have hMiss := missedLeafMarks_stages _ S R draw f g labels loss N hS hOld hTargets hDone
  have hIncl : missedLeafMarks (denseLeafMarks pending parent) g draw ⊆ S N :=
    (filter_subset _ _).trans hAllMarks
  rw [inter_eq_left.mpr hIncl] at hMiss
  have hCost' : (denseHeldBan T (S N) g draw 0).card ≤
      (denseHeldBan T (S 0) f draw 0).card+3*(∑ i ∈ range N, loss i) := hCost
  exact finish_dense_leaf_residual T hTree hN pending parent hParent hLeaf v leaves (S N) hv hHeld hApart hAll
    hEarlier hDegree hDegree' g hPart' ⟨r,hMembership N le_rfl,hRoot'⟩ hMark' draw hDraw 0 B hRoom
    (by omega) b e hExact hSize hSmall (by omega)

end
end HarmoniousTrees.CompactDense
