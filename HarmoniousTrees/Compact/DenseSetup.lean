module

public import HarmoniousTrees.Compact.DenseBounds
public import HarmoniousTrees.Compact.DenseStarOutcome
public import HarmoniousTrees.Compact.DenseStarGeometry
public import HarmoniousTrees.Compact.MissingVertex

@[expose] public section

/-! Obtain a small marked forest, room for the random star blocks, and a low-degree held vertex. -/

open Finset
open scoped BigOperators Classical ZMod

namespace HarmoniousTrees.CompactDense

open DenseExact

noncomputable section

variable {n : ℕ} [NeZero n] {a b : ℝ} {V : Type*} [Fintype V] [DecidableEq V]
  {T : SimpleGraph V} [DecidableRel T.Adj] [Fintype (skeletonVertices T)] {r : V}

namespace DenseBounds

variable (H : DenseBounds n a b)

omit [Fintype (skeletonVertices T)] in
include H in
theorem layers (hT : T.IsTree) (hN : Fintype.card V = n) (r : V) (forced : Finset V)
    (hF : forced.card ≤ heldLeafSlopeLimit n b + 2) :
    ∃ L : TreeLayers T r (denseM n b), forced ⊆ L.core ∧ L.core.card ≤ denseSlack n b := by
  obtain ⟨L,hF',hC⟩ := build_tree_layers hT r forced H.stage.positive
  have h := highDegree_bound hT (denseM n b)
  rw [hN] at hC h
  exact ⟨L,hF',hC.trans (H.core _ _ h hF)⟩

omit [Fintype (skeletonVertices T)] in
include H in
theorem active_count (hT : T.IsTree) (hN : Fintype.card V = n)
    (L : TreeLayers T r (denseM n b)) (region : Finset V) :
    ((univ : Finset (L.centres region)).card : ℝ) ≤ 4*(n:ℝ)^(1-300*b) := by
  rw [card_univ,Fintype.card_coe]
  have h := highDegree_bound hT (denseM n b)
  rw [hN] at h
  have hh : ((L.centres region).card:ℝ) ≤ ((highDegree T (denseM n b)).card:ℝ)+1 := by
    exact_mod_cast L.centres_card region
  linarith [H.count _ h,H.active]

include H in
theorem quota_space (hT : T.IsTree) (hN : Fintype.card V = n)
    (hI : (n:ℝ)^(1-a) ≤ (Fintype.card (skeletonVertices T):ℝ))
    (L : TreeLayers T r (denseM n b)) (region marks : Finset V)
    (F : StarField T (L.small region) (L.stars region marks) (L.centres region)) :
    ((∑ j, F.quota j : ℕ) : ℝ)/n + 5*((denseFinalSize n b:ℝ)/n) ≤ 1 := by
  have h := highDegree_bound hT (denseM n b)
  have hs := L.stars_room region marks
  rw [hN] at h hs
  have hs' : ((L.stars region marks).card:ℝ) + Fintype.card (skeletonVertices T) ≤
      (n:ℝ) + 2*((highDegree T (denseM n b)).card:ℝ) := by exact_mod_cast hs
  rw [F.total,← mul_div_assoc,← add_div]
  apply (div_le_iff₀ (show 0 < (n:ℝ) by exact_mod_cast NeZero.pos n)).mpr
  linarith [H.room,H.count _ h]

include H in
theorem held_vertex (hT : T.IsTree) (hN : Fintype.card V = n)
    (hI : (n:ℝ)^(1-a) ≤ (Fintype.card (skeletonVertices T):ℝ)) :
    ∃ v : skeletonVertices T, (T.induce (skeletonVertices T)).degree v ≤ 2 ∧
      T.degree v.val ≤ heldLeafSlopeLimit n b := by
  have hpos : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have hI' : 0 < Fintype.card (skeletonVertices T) := by
    exact_mod_cast (Real.rpow_pos_of_pos hpos _).trans_le hI
  obtain ⟨v,hv,h⟩ := Compact.exists_missing_colour_vertex hT hI'
  rw [hN] at h
  have h' : (T.degree v.val:ℝ) * (Fintype.card (skeletonVertices T):ℝ) ≤ 8*(n:ℝ) := by exact_mod_cast h
  refine ⟨v,hv,?_⟩
  suffices (T.degree v.val:ℝ) ≤ (heldLeafSlopeLimit n b:ℝ) by exact_mod_cast this
  refine le_trans ?_ H.hub
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hpos (1-a))
  rw [mul_assoc,← Real.rpow_add hpos,show a + (1-a) = 1 by ring,Real.rpow_one]
  exact (mul_le_mul_of_nonneg_left hI (by positivity)).trans h'

end DenseBounds

end

end HarmoniousTrees.CompactDense
