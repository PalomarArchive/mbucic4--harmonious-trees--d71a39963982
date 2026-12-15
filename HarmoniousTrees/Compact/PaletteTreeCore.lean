module

public import HarmoniousTrees.Compact.MarkedPalette
public import HarmoniousTrees.Compact.PaletteOrdering

@[expose] public section

/-! Select the distinguished nonleaf and the digit groups in the actual tree core. -/

namespace HarmoniousTrees.Compact

open Finset

variable {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]

theorem exists_palette_tree_groups [Fintype (skeletonVertices T)] (hT : T.IsTree) (hn : 3 ≤ n) {w : ℝ} (hw : 1 ≤ w)
    (hSparse : ((ActiveMass.nonleaves T).card : ℝ) ≤ n / w ^ 100)
    {j D : ℕ} (hD : 0 < D) (hj : 64 * D ≤ j + 1)
    (hFlat : (n : ℝ) / w ≤ ((j + 1 : ℕ) : ℝ) * SortedQuotas.raw T j) :
    ∃ missing : skeletonVertices T,
      let U := T.induce (skeletonVertices T)
      let W := {u : skeletonVertices T // u ≠ missing}
      let core := U.induce {u : skeletonVertices T | u ≠ missing}
      U.degree missing ≤ 2 ∧ T.degree missing.val * Fintype.card (skeletonVertices T) ≤ 8 * n ∧
      ∃ (parent : W → Option W) (marked : Finset W)
        (group : (Fin D × Fin ((j + 1) / (32 * D)) × Fin 4) ↪ marked),
        (∀ u v : W, core.Adj u v → parent u = some v ∨ parent v = some u) ∧
        (∀ u v : W, parent u = some v → U.dist v.val missing < U.dist u.val missing) ∧
        (∀ v ∉ marked, (markedChildren parent marked v).card ≤ 1) ∧
        (∀ i, (core.induce (marked : Set W)).degree (group i) ≤ 8) ∧
        (∀ i k, ¬ core.Adj (group i).val (group k).val) ∧
        ∀ i, let q := leafNeighbourCount T (group i).val.val.val
          w ^ 64 ≤ (q : ℝ) ∧ (n : ℝ) / w ≤ ((j + 1 : ℕ) : ℝ) * q := by
  classical
  obtain ⟨first, hFirst⟩ := exists_first_palette_parents T hT.connected hn hw hSparse hFlat
  have hN : 0 < j + 1 := by omega
  have hCore : 0 < Fintype.card (skeletonVertices T) :=
    Fintype.card_pos_iff.mpr ⟨first ⟨0, hN⟩⟩
  obtain ⟨missing, hMissingDeg, hMissingOut⟩ := exists_missing_colour_vertex hT hCore
  refine ⟨missing, hMissingDeg, by simpa only [Fintype.card_fin] using hMissingOut, ?_⟩
  let U := T.induce (skeletonVertices T)
  let W := {u : skeletonVertices T // u ≠ missing}
  let core := U.induce {u : skeletonVertices T | u ≠ missing}
  have hU := skeleton_isTree hT missing.property
  obtain ⟨parent, hOrient, hDepth⟩ := rootedForest_parent_orientation hU missing
  let kept := (univ : Finset (Fin (j + 1))).filter (fun k => first k ≠ missing)
  let removed := (univ : Finset (Fin (j + 1))).filter (fun k => first k = missing)
  have hRemoved : removed.card ≤ 1 := card_le_one.mpr (fun i hi k hk => first.injective
    ((mem_filter.mp hi).2.trans (mem_filter.mp hk).2.symm))
  have hSplit : kept.card + removed.card = j + 1 := by
    simpa [kept, removed] using
      card_filter_add_card_filter_not (s := (univ : Finset (Fin (j + 1)))) (fun k => first k ≠ missing)
  let candidate (k : kept) : W := ⟨first k.val, (mem_filter.mp k.property).2⟩
  have hInj : Function.Injective candidate := fun _ _ he => Subtype.ext (first.injective (congrArg Subtype.val he))
  let H := (univ : Finset kept).image candidate
  have hCard : H.card = kept.card := by
    rw [show H = (univ : Finset kept).image candidate from rfl, card_image_of_injective _ hInj, card_univ,
      Fintype.card_coe]
  obtain ⟨marked, group, hH, _, hClosed, hGroup, hIndependent⟩ :=
    exists_marked_palette_groups core (hU.isAcyclic.induce _) parent H hD hj (by omega) (by omega)
  refine ⟨parent, marked, group, hOrient, hDepth, hClosed, fun i => (hGroup i).2, hIndependent, ?_⟩
  intro i
  have hm : (group i).val ∈ H := (hGroup i).1
  obtain ⟨k, _, hk⟩ := mem_image.mp hm
  have hSame : (group i).val.val = first k.val := (congrArg Subtype.val hk).symm
  simpa only [hSame] using hFirst k.val

end HarmoniousTrees.Compact
