module

public import HarmoniousTrees.Compact.DenseLeafMatchRepair

@[expose] public section

/-! Compose the level batches. Ordinary rows and colours spent in one batch
cannot collide with any later block, even after all individual repairs. -/

open Finset
open scoped Classical

namespace HarmoniousTrees.CompactDense

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {n K : ℕ} [NeZero n]

structure DenseLeafStage (T : SimpleGraph V) [DecidableRel T.Adj] (S R : Finset V)
    (labels colours : Finset (ZMod n)) (short : ℕ) : Prop where
  fresh : Disjoint R S
  independent : ∀ v ∈ R, ∀ w ∈ R, ¬T.Adj v w
  earlier : ∀ v ∈ R, (S ∩ T.neighborFinset v).card ≤ 2
  supply : ∀ f : V → ZMod n, DensePartial T S f →
    ∃ (s : ℕ) (batch : Fin s ↪ V) (parent : Fin s → S) (P : Finset (Fin s × ZMod n)),
      (∀ i, batch i ∈ R) ∧ (∀ i, T.Adj (batch i) (parent i).val) ∧
      (∀ i w, w ∈ S → T.Adj (batch i) w → w=(parent i).val) ∧
      PairMatching (fun i => f (parent i)) labels colours P ∧ R.card-P.card ≤ short

def denseStageLoss (T : SimpleGraph V) [DecidableRel T.Adj] (start : Finset V) (f : V → ZMod n)
    (labels colours : ℕ → Finset (ZMod n)) (short : ℕ → ℕ) (j : ℕ) : ℕ :=
  short j + (start.image f ∩ labels j).card + (denseUsedColours T start f ∩ colours j).card

set_option maxHeartbeats 850000 in
theorem execute_dense_leaf_stages (T : SimpleGraph V) [DecidableRel T.Adj]
    (S R : ℕ → Finset V) (labels colours : ℕ → Finset (ZMod n)) (short : ℕ → ℕ)
    (draw : ZMod n → Fin 3) {p : ℝ} (hDraw : HeldLeafSuccess (K := K) p draw) (hK : 0 < K)
    (B : ℕ) (hRoom : ((B*(3+K)+2*(1+K) : ℕ) : ℝ) ≤ (n : ℝ)*p^4/2) (c : ZMod n)
    (f : V → ZMod n) (hPart : DensePartial T (S 0) f) (N : ℕ)
    (hS : ∀ i < N, S (i+1) = R i ∪ S i)
    (hStages : ∀ i < N, DenseLeafStage T (S i) (R i) (labels i) (colours i) (short i))
    (hLabels : ∀ i < N, ∀ x ∈ labels i, draw x ≠ 2)
    (hColours : ∀ i < N, ∀ x ∈ colours i, draw x ≠ 2)
    (hL : ∀ i j, i < j → j < N → Disjoint (labels i) (labels j))
    (hC : ∀ i j, i < j → j < N → Disjoint (colours i) (colours j)) :
    let loss := denseStageLoss T (S 0) f labels colours short
    (denseHeldBan T (S 0) f draw c).card + 3 * (∑ j ∈ range N, loss j) ≤ B →
    ∃ g : V → ZMod n, DensePartial T (S N) g ∧ (∀ v ∈ S 0, g v = f v) ∧
      (∀ i < N, ∃ selected ⊆ R i, (R i).card ≤ selected.card + loss i ∧
        (∀ v ∈ selected, g v ∈ labels i) ∧ (∀ v ∈ R i \ selected, draw (g v)=2)) ∧
      (denseHeldBan T (S N) g draw c).card ≤ (denseHeldBan T (S 0) f draw c).card +
        3 * (∑ j ∈ range N, loss j) := by
  intro loss hBudget
  let spent (k : ℕ) := (denseHeldBan T (S 0) f draw c).card + 3 * (∑ j ∈ range k, loss j)
  have hCap (k) (hk : k ≤ N) : spent k ≤ B := by
    refine le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 3 ?_) _) hBudget
    exact sum_le_sum_of_subset_of_nonneg (range_mono hk) (fun _ _ _ => Nat.zero_le _)
  have hSub (k : ℕ) (hk : k ≤ N) : S 0 ⊆ S k ∧ ∀ i < k, R i ⊆ S k := by
    induction k with
    | zero => exact ⟨Subset.refl _,by simp⟩
    | succ k ih =>
      have h := ih (by omega)
      rw [hS k hk]
      refine ⟨h.1.trans subset_union_right,fun i hi => ?_⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with he | ht
      · subst i
        exact subset_union_left
      · exact (h.2 i ht).trans subset_union_right
  have hRun (k : ℕ) (hk : k ≤ N) :
      ∃ g : V → ZMod n, DensePartial T (S k) g ∧ (∀ v ∈ S 0, g v = f v) ∧
        (∀ i < k, ∃ selected ⊆ R i, (R i).card ≤ selected.card + loss i ∧
          (∀ v ∈ selected, g v ∈ labels i) ∧ (∀ v ∈ R i \ selected, draw (g v)=2)) ∧
        (denseHeldBan T (S k) g draw c).card ≤ spent k ∧
        ∀ i, k ≤ i → i < N →
          ((S k).image g ∩ labels i) ⊆ ((S 0).image f ∩ labels i) ∧
          (denseUsedColours T (S k) g ∩ colours i) ⊆ (denseUsedColours T (S 0) f ∩ colours i) := by
    induction k with
    | zero =>
      exact ⟨f,hPart,fun _ _ => rfl,by simp,by simp [spent],fun _ _ _ => ⟨Subset.refl _,Subset.refl _⟩⟩
    | succ k ih =>
      have hk₀ : k ≤ N := by omega
      obtain ⟨g,hG,hOld,hDone,hBan,hFuture⟩ := ih hk₀
      have hStep := hStages k hk
      obtain ⟨s,batch,parent,P,hBatch,hParent,hOnly,hMatch,hGap⟩ := hStep.supply g hG
      let gap := (R k).card-P.card+((S k).image g ∩ labels k).card+
        (denseUsedColours T (S k) g ∩ colours k).card
      have hLoss : gap ≤ loss k := Nat.add_le_add (Nat.add_le_add hGap
        (card_le_card (hFuture k le_rfl hk).1)) (card_le_card (hFuture k le_rfl hk).2)
      have hSpent : spent (k+1) = spent k + 3*loss k := by
        simp only [spent,sum_range_succ,Nat.mul_add,Nat.add_assoc]
      have hNext := Nat.add_le_add hBan (Nat.mul_le_mul_left 3 hLoss)
      rw [← hSpent] at hNext
      obtain ⟨g',A,hA,hG',hKeep,hGood,hMiss,hUsed,hCount,hBan'⟩ :=
        match_and_repair_dense_leaf_batch T (S k) (R k) hStep.fresh hStep.independent hStep.earlier g hG
          batch hBatch parent hParent hOnly (labels k) (colours k) P hMatch draw
          (hLabels k hk) (hColours k hk) hDraw hK B hRoom c (hNext.trans (hCap (k+1) hk))
      rw [hS k hk]
      refine ⟨g',hG',fun v hv => (hKeep v ((hSub k hk₀).1 hv)).trans (hOld v hv),?_,hBan'.trans hNext,?_⟩
      · intro i hi
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with he | ht
        · subst i
          exact ⟨A,hA,hCount.trans (Nat.add_le_add_left hLoss _),hGood,hMiss⟩
        obtain ⟨U,hU,hCount',hGood',hMiss'⟩ := hDone i ht
        refine ⟨U,hU,hCount',fun v hv => ?_,fun v hv => ?_⟩
        · rw [hKeep v ((hSub k hk₀).2 i ht (hU hv))]
          exact hGood' v hv
        · rw [hKeep v ((hSub k hk₀).2 i ht (mem_sdiff.mp hv).1)]
          exact hMiss' v hv
      · intro i hi hiN
        have hPrev := hFuture i (by omega) hiN
        constructor
        · intro x hx
          obtain ⟨hx,hIn⟩ := mem_inter.mp hx
          obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
          rcases mem_union.mp hv with hv | hv
          · by_cases ha : v ∈ A
            · exact (disjoint_left.mp (hL k i hi hiN) (hGood v ha) hIn).elim
            · exact (hLabels i hiN _ hIn (hMiss v (mem_sdiff.mpr ⟨hv,ha⟩))).elim
          · exact hPrev.1 (mem_inter.mpr ⟨mem_image.mpr ⟨v,hv,(hKeep v hv).symm⟩,hIn⟩)
        · intro y hy
          obtain ⟨hy,hIn⟩ := mem_inter.mp hy
          have hu := mem_union.mp (hUsed y hy (hColours i hiN y hIn))
          exact hPrev.2 (mem_inter.mpr ⟨hu.resolve_right
            (fun hc => disjoint_left.mp (hC k i hi hiN) hc hIn),hIn⟩)
  obtain ⟨g,hG,hOld,hDone,hBan,_⟩ := hRun N le_rfl
  exact ⟨g,hG,hOld,hDone,hBan⟩

end

end HarmoniousTrees.CompactDense
