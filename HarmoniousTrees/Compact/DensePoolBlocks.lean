module

public import HarmoniousTrees.Compact.DenseTrim
public import HarmoniousTrees.Compact.DenseSplitSupply

@[expose] public section

/-! Simultaneously partition the marked labels, ordinary labels and incoming colours. -/

open Finset Filter
open scoped BigOperators Classical ZMod

namespace HarmoniousTrees.CompactDense

noncomputable section

variable {n : ℕ} [NeZero n] {b : ℝ} {J : Type} [Fintype J]

structure StagePools (n : ℕ) [NeZero n] (b : ℝ) where
  marked : Finset (ZMod n)
  ordinary : Finset (ZMod n)
  incoming : Finset (ZMod n)
  separate : Disjoint marked ordinary
  markBound : FourierBound marked (2*(n : ℝ)^(1/2+b))
  ordinaryBound : FourierBound ordinary (2*(n : ℝ)^(1/2+b))
  incomingBound : FourierBound incoming (2*(n : ℝ)^(1/2+b))

namespace StagePools

variable (P : StagePools n b) (tag : J → Bool) (d : J → ℕ)

def deficit : ℕ :=
  ((∑ j, taggedDemand tag d true j) - P.marked.card) +
  ((∑ j, taggedDemand tag d false j) - P.ordinary.card) + ((∑ j, d j) - P.incoming.card)

def labels (a : Bool) := if a then P.marked else P.ordinary

structure Blocks where
  q : J → ℕ
  X : J → Finset (ZMod n)
  Y : J → Finset (ZMod n)
  le : ∀ j, q j ≤ d j
  size : ∑ j, q j ≤ n
  short : (∑ j, d j) ≤ (∑ j, q j) + P.deficit tag d
  labelSub : ∀ j, X j ⊆ P.labels (tag j)
  colourSub : ∀ j, Y j ⊆ P.incoming
  labelDisjoint : ∀ i j, i ≠ j → Disjoint (X i) (X j)
  colourDisjoint : ∀ i j, i ≠ j → Disjoint (Y i) (Y j)
  labelCard : ∀ j, (X j).card = q j
  colourCard : ∀ j, (Y j).card = q j
  labelFreq : ∀ j, FourierBound (X j) ((n : ℝ)^(1/2+100*b))
  colourFreq : ∀ j, FourierBound (Y j) ((n : ℝ)^(1/2+100*b))

set_option maxHeartbeats 650000 in
theorem blocks (h : CanPartition n b) (hJ : Fintype.card J ≤ 2*n) :
    Nonempty (P.Blocks tag d) := by
  obtain ⟨q,hq,hX,hV,hU,hTotal⟩ := trim_three_pools tag d P.marked.card P.ordinary.card P.incoming.card
  obtain ⟨X,hx,hxd⟩ := h hJ P.marked _ hX P.markBound
  obtain ⟨V,hv,hvd⟩ := h hJ P.ordinary _ hV P.ordinaryBound
  obtain ⟨U,hu,hud⟩ := h hJ P.incoming _ hU P.incomingBound
  let L (j : J) := if tag j then X j else V j
  have hs (j) : L j ⊆ P.labels (tag j) ∧ (L j).card = q j ∧
      FourierBound (L j) ((n : ℝ)^(1/2+100*b)) := by
    cases he : tag j
    · simpa only [L,labels,taggedDemand,he,Bool.false_eq_true,↓reduceIte] using hv j
    · simpa only [L,labels,taggedDemand,he,↓reduceIte] using hx j
  refine ⟨⟨q,L,U,hq,hU.trans ((card_le_univ _).trans_eq (ZMod.card n)),?_,
    fun j => (hs j).1,fun j => (hu j).1,?_,hud,fun j => (hs j).2.1,fun j => (hu j).2.1,
    fun j => (hs j).2.2,fun j => (hu j).2.2⟩⟩
  · unfold deficit
    simpa only [Nat.add_assoc] using hTotal
  · intro i j hij
    cases hi : tag i <;> cases hj : tag j <;> simp [L,hi,hj]
    · exact hvd i j hij
    · exact Disjoint.mono (hv i).1 (hx j).1 P.separate.symm
    · exact Disjoint.mono (hx i).1 (hv j).1 P.separate
    · exact hxd i j hij

end StagePools

end

end HarmoniousTrees.CompactDense
