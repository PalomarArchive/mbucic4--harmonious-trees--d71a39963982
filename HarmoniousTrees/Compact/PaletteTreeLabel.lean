module

public import HarmoniousTrees.Compact.PaletteTreeCore
public import HarmoniousTrees.Compact.PaletteCoreLabel

@[expose] public section

/-! Transfer the marked core schedule and its colour tests back to the original tree. -/

namespace HarmoniousTrees.Compact

open Finset ActiveMass

variable {n : ℕ} [NeZero n]

theorem exists_palette_tree_core_label {C : Type*} [Fintype C] (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]
    [Fintype (skeletonVertices T)]
    (hT : T.IsTree) (hn : 3 ≤ n) {w : ℝ} (hw : 1 ≤ w) (hLog : 1 ≤ Real.log w)
    (hSparse : ((nonleaves T).card : ℝ) ≤ n / w ^ 100)
    {j D : ℕ} (hD : 0 < D) (hj : 64 * D ≤ j + 1)
    (hFlat : (n : ℝ) / w ≤ ((j + 1 : ℕ) : ℝ) * SortedQuotas.raw T j)
    (hBudget : 2 * (36 * (nonleaves T).card + 1040) ≤ n)
    (step : Fin D → ZMod n) (probe : C → Finset (ZMod n)) (b : C → ℝ)
    (hFail : ∑ c, Real.exp (-b c) < 1) :
    ∃ (missing : skeletonVertices T) (group : (Fin D × Fin ((j + 1) / (32 * D)) × Fin 4) ↪ Fin n)
      (label : Fin n → ZMod n),
      let sites := (nonleaves T).erase missing.val
      RainbowOn T sites label ∧
      (T.induce (skeletonVertices T)).degree missing ≤ 2 ∧
      T.degree missing.val * (nonleaves T).card ≤ 8 * n ∧
      (∀ i, group i ∈ sites ∧ w ^ 64 ≤ (leafNeighbourCount T (group i) : ℝ) ∧
        (n : ℝ) / w ≤ ((j + 1 : ℕ) : ℝ) * leafNeighbourCount T (group i)) ∧
      (∀ j k, (label (group (j, k, 1)) - label (group (j, k, 0))) +
        (label (group (j, k, 3)) - label (group (j, k, 2))) = step j) ∧
      ∀ c, (((sites.image label ∩ probe c).card : ℝ) +
        ((batchOldColours T sites label ∩ probe c).card : ℝ)) <
          w * (18 * sites.card * (probe c).card / n) + b c * 36 / Real.log w := by
  classical
  obtain ⟨missing, hDegree, hExternal, parent, marked, group, hOrient, hDepth, hClosed, hGroupDeg, hGroupInd, hQuota⟩ :=
    exists_palette_tree_groups T hT hn hw hSparse hD hj hFlat
  let U := T.induce (skeletonVertices T)
  let W := {u : skeletonVertices T // u ≠ missing}
  let core := U.induce {u : skeletonVertices T | u ≠ missing}
  let place : W ↪ Fin n := (Function.Embedding.subtype (fun u : skeletonVertices T => u ≠ missing)).trans
    (Function.Embedding.subtype (fun v : Fin n => v ∈ skeletonVertices T))
  let sites := (nonleaves T).erase missing.val
  have hSkeleton := skeleton_eq_nonleaves T hT.connected (by omega : 2 ≤ n)
  have hSites : (univ : Finset W).map place = sites := by
    ext x
    constructor
    · intro hx
      obtain ⟨u, _, rfl⟩ := mem_map.mp hx
      have hMem : place u ∈ (nonleaves T : Set (Fin n)) :=
        Eq.mp (congrArg (fun s : Set (Fin n) => place u ∈ s) hSkeleton) u.val.property
      exact mem_erase.mpr ⟨fun he => u.property (Subtype.ext he), hMem⟩
    · intro hx
      obtain ⟨hne, hm⟩ := mem_erase.mp hx
      have hMem : x ∈ (nonleaves T : Set (Fin n)) := hm
      rw [← hSkeleton] at hMem
      let u : skeletonVertices T := ⟨x, hMem⟩
      exact mem_map.mpr ⟨⟨u, fun he => hne (congrArg Subtype.val he)⟩, mem_univ _, rfl⟩
  have hBound : 2 * (36 * (univ : Finset W).card + 1040) ≤ Fintype.card (ZMod n) := by
    rw [← card_map place, hSites, ZMod.card]
    have h : sites.card ≤ (nonleaves T).card := card_le_card (erase_subset missing.val (nonleaves T))
    exact (Nat.mul_le_mul_left 2 (Nat.add_le_add_right (Nat.mul_le_mul_left 36 h) _)).trans hBudget
  obtain ⟨lab, hRainbow, hStep, hProbe⟩ := exists_palette_digit_labelling core
    ((skeleton_isTree hT missing.property).isAcyclic.induce _) parent
    (fun x : W => U.dist x.val missing) hOrient hDepth univ marked (subset_univ _) hClosed
    group hGroupDeg hGroupInd step probe hBound (zero_lt_one.trans_le hw) hLog b hFail
  have hAdj (x y : W) : T.Adj (place x) (place y) ↔ core.Adj x y := Iff.rfl
  obtain ⟨label, hLabel, hAt⟩ := hRainbow.lift_embedding place (fun _ _ => (hAdj _ _).mp)
  let group' := group.trans ((Function.Embedding.subtype fun z : W => z ∈ marked).trans place)
  have hGroupAt (i : Fin D × Fin ((j + 1) / (32 * D)) × Fin 4) :
      label (group' i) = lab (group i).val := hAt _
  have hCard : Fintype.card (skeletonVertices T) = (nonleaves T).card := by
    rw [← Nat.card_eq_fintype_card]
    change (skeletonVertices T).ncard = _
    rw [hSkeleton, Set.ncard_coe_finset]
  have hFinal : RainbowOn T sites label := by rwa [← hSites]
  have hExt : T.degree missing.val * (nonleaves T).card ≤ 8 * n := by rwa [← hCard]
  refine ⟨missing, group', label, hFinal, hDegree, hExt, fun i => ?_,
    fun j k => ?_, fun c => ?_⟩
  · have hm : group' i ∈ sites := by
      rw [← hSites]
      exact mem_map.mpr ⟨(group i).val, mem_univ _, rfl⟩
    exact ⟨hm, hQuota i⟩
  · simp only [hGroupAt]
    exact hStep j k
  · have hImages : sites.image label = (univ : Finset W).image lab := by
      rw [← hSites, Finset.map_eq_image, image_image]
      exact image_congr (fun x _ => hAt x)
    have hColours := batchOldColours_map (univ : Finset W) place lab label hAdj hAt
    have hSiteCard : sites.card = (univ : Finset W).card := by rw [← hSites, card_map]
    change (((sites.image label ∩ probe c).card : ℝ) + ((batchOldColours T sites label ∩ probe c).card : ℝ)) < _
    rw [hImages, hSiteCard, ← hSites, hColours]
    simpa only [ZMod.card] using hProbe c

end HarmoniousTrees.Compact
