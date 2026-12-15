module

public import HarmoniousTrees.Compact.DenseLaneRun
public import HarmoniousTrees.Compact.DenseStarCost

@[expose] public section

/-! Compose the path batches. Future blocks are disjoint even after expanding the earlier marked rows. -/

open Finset
open scoped BigOperators Classical ZMod

namespace HarmoniousTrees.CompactDense

open PathDraw

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]
  {S R : ℕ → Finset V} {n N : ℕ} [NeZero n] {p : ℝ} {d : ZMod n → PathCoin}
  {X C : ℕ → Finset (ZMod n)} {tag : ℕ → Bool} {short : ℕ → ℕ}

structure LaneSequence (T : SimpleGraph V) [DecidableRel T.Adj] (S R : ℕ → Finset V) (N : ℕ)
    (d : ZMod n → PathCoin) (X C : ℕ → Finset (ZMod n)) (tag : ℕ → Bool) (short : ℕ → ℕ) where
  batch : ∀ i < N, PathBatch T (S i) (R i) (S (i+1)) (tag i) n
  stage : ∀ i < N, DenseLeafStage T (S i) (R i) (X i) (C i) (short i)
  inside : ∀ i < N, ∀ x ∈ X i, ∀ y ∈ X i, x ≠ y → Disjoint (laneLabels (tag i) x) (laneLabels (tag i) y)
  rows : ∀ i < N, Disjoint (laneSupport (tag i) (X i)) (Y d)
  cols : ∀ i < N, Disjoint (C i) (colours d)
  rowSep : ∀ i j, i < j → j < N → Disjoint (laneSupport (tag i) (X i)) (laneSupport (tag j) (X j))
  colSep : ∀ i j, i < j → j < N → Disjoint (C i) (C j)

namespace LaneSequence

variable (L : LaneSequence T S R N d X C tag short)

include L in
theorem grows {i j} (h : i ≤ j) (hj : j ≤ N) : S i ⊆ S j := by
  induction j, h using Nat.le_induction with
  | base => exact Subset.refl _
  | succ j _ ih =>
    have B := L.batch j hj
    exact (ih (by omega)).trans (by rw [← B.finish]; exact B.initial_sub _)

theorem earlier {i k} (h : i < k) (hk : k ≤ N) {v} (hv : v ∈ R i) :
    v ∈ S k ∧ (L.batch i (h.trans_le hk)).group v ⊆ S k := by
  let B := L.batch i (h.trans_le hk)
  have hSub : B.group v ⊆ S k :=
    (B.part hv).trans (by rw [B.finish]; exact L.grows h hk)
  exact ⟨hSub (B.member v hv),hSub⟩

theorem keep_fresh {U W D P Q : Finset (ZMod n)} (h : W ⊆ U ∪ D ∪ P)
    (hD : Disjoint D Q) (hP : Disjoint Q P) : W ∩ Q ⊆ U ∩ Q := by
  intro z hz
  obtain ⟨hw,hq⟩ := mem_inter.mp hz
  have hh := (mem_union.mp (h hw)).resolve_right (disjoint_left.mp hP hq)
  exact mem_inter.mpr ⟨(mem_union.mp hh).resolve_right (fun h => disjoint_left.mp hD h hq),hq⟩

set_option maxHeartbeats 1250000 in
set_option maxRecDepth 3500 in
theorem run (hn : 6 < n) (hd : repairs p d) (f : V → ZMod n) (hF : DensePartial T (S 0) f) :
    let loss := denseStageLoss T (S 0) f (fun i => laneSupport (tag i) (X i)) C short
    let spent := fun k => expense d T (S 0) f + 6*(∑ i ∈ range k, loss i)
    ((6*spent N : ℕ):ℝ) ≤ (n:ℝ)*pathMenuProbability p/2 →
    ∃ g, DensePartial T (S N) g ∧ (∀ w ∈ S 0, g w=f w) ∧
      (∀ i (hi : i < N), (L.batch i hi).aligned (R i) g ∧ (∀ v ∈ R i, g v ∈ X i ∪ Y d)) ∧
      expense d T (S N) g ≤ spent N := by
  intro loss spent hCap
  let rows := fun i => laneSupport (tag i) (X i)
  have hBound (k) (hk : k ≤ N) : spent k ≤ spent N :=
    Nat.add_le_add_left (Nat.mul_le_mul_left 6 (sum_le_sum_of_subset_of_nonneg (range_mono hk)
      (fun _ _ _ => Nat.zero_le _))) _
  have hRun (k) (hk : k ≤ N) :
      ∃ g, DensePartial T (S k) g ∧ (∀ w ∈ S 0, g w=f w) ∧
        (∀ i (hi : i < k), (L.batch i (hi.trans_le hk)).aligned (R i) g ∧
          (∀ v ∈ R i, g v ∈ X i ∪ Y d)) ∧
        expense d T (S k) g ≤ spent k ∧
        ∀ i, k ≤ i → i < N →
          ((S k).image g ∩ rows i) ⊆ ((S 0).image f ∩ rows i) ∧
          (denseUsedColours T (S k) g ∩ C i) ⊆ (denseUsedColours T (S 0) f ∩ C i) := by
    induction k with
    | zero => exact ⟨f,hF,fun _ _ => rfl,by simp,by simp [spent],fun _ _ _ => ⟨Subset.refl _,Subset.refl _⟩⟩
    | succ k ih =>
      have hk' : k ≤ N := by omega
      obtain ⟨g,hG,hOld,hPrev,hFee,hFuture⟩ := ih hk'
      have hNext : expense d T (S k) g + 6*loss k ≤ spent (k+1) := by
        have he : spent (k+1) = spent k + 6*loss k := by
          simp only [spent,sum_range_succ,Nat.mul_add,Nat.add_assoc]
        rw [he]
        exact Nat.add_le_add_right hFee _
      have hLoss : short k + ((S k).image g ∩ rows k).card +
          (denseUsedColours T (S k) g ∩ C k).card ≤ loss k :=
        Nat.add_le_add (Nat.add_le_add_left (card_le_card (hFuture k le_rfl hk).1) _)
          (card_le_card (hFuture k le_rfl hk).2)
      obtain ⟨u,hU,hKeep,hAl,hGood,hRows,hCols,hCost⟩ :=
        (L.batch k hk).run hn hd hG (L.stage k hk) (L.inside k hk) (L.rows k hk) (L.cols k hk)
          hLoss ((Nat.cast_le.mpr (Nat.mul_le_mul_left 6 (hNext.trans (hBound _ hk)))).trans hCap)
      refine ⟨u,hU,fun w hw => (hKeep _ (L.grows (Nat.zero_le k) hk' hw)).trans (hOld w hw),
        ?_,hCost.trans hNext,?_⟩
      · intro i hi
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with he|ht
        · subst i
          exact ⟨hAl,hGood⟩
        constructor
        · intro v hv w hw
          obtain ⟨hv',hs⟩ := L.earlier ht hk' hv
          rw [hKeep _ (hs hw),hKeep _ hv']
          exact (hPrev i ht).1 _ hv _ hw
        · intro v hv
          rw [hKeep _ (L.earlier ht hk' hv).1]
          exact (hPrev i ht).2 _ hv
      · intro i hi hiN
        have hf := hFuture i (by omega) hiN
        exact ⟨(keep_fresh hRows (L.rowSep _ _ hi hiN) (L.rows _ hiN)).trans hf.1,
          (keep_fresh hCols (L.colSep _ _ hi hiN) (L.cols _ hiN)).trans hf.2⟩
  obtain ⟨g,hG,hKeep,hDone,hCost,_⟩ := hRun N le_rfl
  exact ⟨g,hG,hKeep,hDone,hCost⟩

end LaneSequence

end

end HarmoniousTrees.CompactDense
