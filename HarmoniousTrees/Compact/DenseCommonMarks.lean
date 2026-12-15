module

public import HarmoniousTrees.Compact.DenseStarGeometry

@[expose] public section

/-! Common marks use the root of label zero, so their labels are also their incoming colours. -/

open Finset Filter
open scoped BigOperators Classical ZMod

namespace HarmoniousTrees.CompactDense

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]
  {r : V} {S A common : Finset V} {n : ℕ} [NeZero n]

theorem DenseStarFootprint.compose {B : Finset V} {f g h : V → ZMod n}
    {X Z Y W : Finset (ZMod n)}
    (h₁ : DenseStarFootprint T S A f g X Z) (h₂ : DenseStarFootprint T A B g h Y W) :
    DenseStarFootprint T S B f h (X ∪ Y) (Z ∪ W) := by
  constructor
  · rw [← union_assoc]
    exact h₂.labels.trans (union_subset_union h₁.labels (Subset.refl _))
  · rw [← union_assoc]
    exact h₂.colours.trans (union_subset_union h₁.colours (Subset.refl _))

set_option maxHeartbeats 600000 in
theorem StarField.realise_common (F : StarField T A common {r}) (hT : T.IsAcyclic)
    (f g : V → ZMod n) (X Z Y : Finset (ZMod n)) (hg : DensePartial T A g)
    (hOld : DenseStarFootprint T S A f g X Z)
    (hRoot : g r = 0) (hX : Disjoint Y X) (hZ : Disjoint Y Z) :
    ∃ (filled : Finset V) (h : V → ZMod n), filled ⊆ common ∧
      common.card ≤ filled.card + (common.card-Y.card) + 2*S.card ∧
      DensePartial T (A ∪ filled) h ∧ (∀ v ∈ A, h v = g v) ∧
      DenseStarFootprint T S (A ∪ filled) f h (X ∪ Y) (Z ∪ Y) ∧
      ∀ v ∈ filled, h v ∈ Y := by
  let π := Equiv.refl (ZMod n)
  let pool := Y \ blocked T S f π
  obtain ⟨B,hB,hN⟩ := exists_subset_card_eq (show min common.card pool.card ≤ pool.card from min_le_right _ _)
  have hB₀ (v) (hv : v ∈ B) : v ∈ Y ∧ v ∉ A.image g ∧ v ∉ denseUsedColours T A g := by
    obtain ⟨hy,he⟩ := mem_sdiff.mp (hB hv)
    obtain ⟨hr,hc⟩ := not_blocked he
    exact ⟨hy,fun hu => (mem_union.mp (hOld.labels hu)).elim hr (disjoint_left.mp hX hy),
      fun hu => (mem_union.mp (hOld.colours hu)).elim hc (disjoint_left.mp hZ hy)⟩
  have eq (i : ({r} : Finset V)) : i.val = r := mem_singleton.mp i.property
  have hi (i j : ({r} : Finset V)) : i = j := Subtype.ext ((eq i).trans (eq j).symm)
  have hPlan (i) : B.card ≤ F.quota i := by
    have hc : F.children i = common := by
      ext v
      exact mem_filter.trans (and_iff_left (hi (F.owner v) i))
    rw [hN,StarField.quota,hc]
    exact min_le_left _ _
  obtain ⟨W,h,hSub,hSize,hPart,hKeep,hFoot,hLab⟩ := F.assign g hg (fun _ => B) π
    (fun i j hn => (hn (hi i j)).elim) hPlan Y (by
      intro i x hx
      refine ⟨(hB₀ _ hx).1,?_⟩
      change x = x + g i.val
      rw [eq,hRoot,add_zero]) (fun _ x hx => (hB₀ x hx).2.1) (fun _ x hx => (hB₀ x hx).2.2)
  have hMap : Y.map π.toEmbedding = Y := by
    ext x
    simp [π,Finset.mem_map]
  rw [hMap] at hFoot
  refine ⟨W,h,hSub,?_,hPart,hKeep,hOld.compose hFoot,hLab⟩
  have hb := card_le_card_sdiff_add_card (s := Y) (t := blocked T S f π)
  change Y.card ≤ pool.card + _ at hb
  have hCost := blocked_card hT S f π
  simp only [sum_const,card_univ,Fintype.card_coe,card_singleton,one_smul] at hSize
  omega

end

end HarmoniousTrees.CompactDense
