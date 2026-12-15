module

public import HarmoniousTrees.Compact.DenseStarRealise

@[expose] public section

/-! One joint sample supplies the star placement and both remaining Fourier estimates. -/

open Finset
open scoped BigOperators Classical ZMod

namespace HarmoniousTrees.CompactDense

open DenseExact

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]
  {S stars H : Finset V} {n : ℕ} [NeZero n] {b : ℝ}

structure StarOutcome (T : SimpleGraph V) [DecidableRel T.Adj] (S stars : Finset V)
    (f : V → ZMod n) (A D : Finset (ZMod n)) (b : ℝ) where
  filled : Finset V
  label : V → ZMod n
  R : Finset (ZMod n)
  Z : Finset (ZMod n)
  sub : filled ⊆ stars
  cost : stars.card ≤ filled.card + denseSlack n b + 4*S.card
  demand : R.card ≤ stars.card + denseSlack n b
  equal : Z.card = R.card
  partialRows : DensePartial T (S ∪ filled) label
  old : ∀ v ∈ S, label v = f v
  footprint : DenseStarFootprint T S (S ∪ filled) f label R Z
  rows : Disjoint R A
  cols : Disjoint Z D
  rowBound : FourierBound (univ \ (A ∪ R)) (2*(n : ℝ)^(1/2+b))
  colBound : FourierBound (univ \ (D ∪ Z)) (2*(n : ℝ)^(1/2+b))

theorem StarField.sampled (F : StarField T S stars H)
    (hT : T.IsAcyclic) (f : V → ZMod n) (hPart : DensePartial T S f)
    (P : F.schedule f) {C : Type*} [Fintype C] [Nonempty C]
    (A D : (ZMod n → C) → Finset (ZMod n)) (draw : ZMod n → C) (coins : ZMod n → Bool)
    (hSample : StarSampleGood A D P.π univ P.blocks F.quota
      ((n:ℝ)^(1/2+b)) ((n:ℝ)^(1-100*b)) draw coins) :
    Nonempty (StarOutcome T S stars f (A draw) (D draw) b) := by
  let R := starPositions A D P.π (draw,coins)
  obtain ⟨U,g,hU,hCost,hR,hG,hOld,hFoot,_⟩ := F.realise hT f hPart P R hSample.1
  refine ⟨⟨U,g,R,R.map P.π.toEmbedding,hU,hCost,hR,card_map _,hG,hOld,hFoot,?_,?_,
    fun k hk => (hSample.2 k hk).1.le,fun k hk => (hSample.2 k hk).2.le⟩⟩
  · exact disjoint_left.mpr fun x hx => (mem_filter.mp hx).2.1.1
  · apply disjoint_left.mpr
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hz
    exact (mem_filter.mp hx).2.1.2

end

end HarmoniousTrees.CompactDense
