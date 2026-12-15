module

public import HarmoniousTrees.Compact.DenseWideRepair
public import HarmoniousTrees.Compact.DenseLaneMatch

@[expose] public section

/-! Charge each individual repair to at most four labels and two colours in the reserved sets. -/

open Finset
open scoped BigOperators Classical ZMod

namespace HarmoniousTrees.CompactDense

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]
  {S R A : Finset V} {n : ℕ} [NeZero n] {c : Bool} {f : V → ZMod n} {p : ℝ}
  {d : ZMod n → PathCoin}

namespace PathDraw

def expense (d : ZMod n → PathCoin) (T : SimpleGraph V) [DecidableRel T.Adj]
    (S : Finset V) (f : V → ZMod n) :=
  (S.image f ∩ Y d).card + (denseUsedColours T S f ∩ colours d).card

def forbidden (d : ZMod n → PathCoin) (T : SimpleGraph V) [DecidableRel T.Adj]
    (S : Finset V) (f : V → ZMod n) :=
  (S.image f ∩ Y d) ∪ (denseUsedColours T S f ∩ colours d)

theorem forbidden_card : (forbidden d T S f).card ≤ expense d T S f := card_union_le _ _

theorem charge {A U X : Finset (ZMod n)} (W : Finset (ZMod n)) (h : A ⊆ U ∪ X) :
    (A ∩ W).card ≤ (U ∩ W).card + X.card := by
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro x hx
  obtain ⟨hx,hw⟩ := mem_inter.mp hx
  exact mem_union.mpr ((mem_union.mp (h hx)).imp (fun hu => mem_inter.mpr ⟨hu,hw⟩) id)

theorem expense_mono {g : V → ZMod n} {X Z' : Finset (ZMod n)}
    (hX : A.image g ⊆ S.image f ∪ X)
    (hC : denseUsedColours T A g ⊆ denseUsedColours T S f ∪ Z')
    (hY : Disjoint X (Y d)) (hZ : Disjoint Z' (colours d)) :
    expense d T A g ≤ expense d T S f := by
  have h {B U W Q : Finset (ZMod n)} (h : B ⊆ U ∪ Q) (hQ : Disjoint Q W) :
      (B ∩ W).card ≤ (U ∩ W).card := by
    apply card_le_card
    intro z hz
    obtain ⟨hz,hw⟩ := mem_inter.mp hz
    exact mem_inter.mpr ⟨(mem_union.mp (h hz)).resolve_right (fun h => disjoint_left.mp hQ h hw),hw⟩
  exact Nat.add_le_add (h hX hY) (h hC hZ)

set_option maxRecDepth 3000 in
set_option maxHeartbeats 900000 in
theorem pick_lane (hn : 6 < n) (hd : repairs p d) (T : SimpleGraph V) [DecidableRel T.Adj]
    (S U : Finset V) (g : V → ZMod n) (c : Bool) (v : V)
    (hEarly : (S ∩ T.neighborFinset v).card ≤ 2)
    (hRoom : ((6*expense d T U g : ℕ):ℝ) ≤ (n:ℝ)*pathMenuProbability p/2) :
    ∃ x, laneLabels c x ⊆ Y d ∧ laneIncoming T S g v x ⊆ colours d ∧
      Disjoint (laneLabels c x) (U.image g) ∧
      Disjoint (laneIncoming T S g v x) (denseUsedColours T U g) := by
  let F := forbidden d T U g
  obtain ⟨a,b,hCover⟩ := two_values_cover ((S ∩ T.neighborFinset v).image g) (card_image_le.trans hEarly)
  have hCount : ((6*F.card:ℕ):ℝ) ≤ ((6*expense d T U g:ℕ):ℝ) := by
    exact_mod_cast Nat.mul_le_mul_left 6 (forbidden_card (d := d) (T := T) (S := U) (f := g))
  obtain ⟨x,hx,ha,hb⟩ := repair hn hd a b F (hCount.trans hRoom)
  have hL : laneLabels c x ⊆ Y d \ F := by
    intro z hz
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
    exact hx t (laneSteps_sub c ht)
  have hC : laneIncoming T S g v x ⊆ colours d \ F := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    rcases hCover _ (mem_image_of_mem g hw) with he|he
    · rw [he]; exact ha
    · rw [he]; exact hb
  exact ⟨x,hL.trans sdiff_subset,hC.trans sdiff_subset,disjoint_left.mpr (fun y hy hh =>
    (mem_sdiff.mp (hL hy)).2 (mem_union_left _ (mem_inter.mpr ⟨hh,(mem_sdiff.mp (hL hy)).1⟩))),
    disjoint_left.mpr (fun z hz hh => (mem_sdiff.mp (hC hz)).2
      (mem_union_right _ (mem_inter.mpr ⟨hh,(mem_sdiff.mp (hC hz)).1⟩)))⟩

end PathDraw

end

end HarmoniousTrees.CompactDense
