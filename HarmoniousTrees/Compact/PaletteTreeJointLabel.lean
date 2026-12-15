module

public import HarmoniousTrees.Compact.PaletteTreeCore
public import HarmoniousTrees.Compact.PaletteCoreJointLabel

@[expose] public section

/-! Transfer the marked core schedule and all incidence tests back to the original tree. -/

namespace HarmoniousTrees.Compact

open Finset ActiveMass

variable {n : ℕ} [NeZero n]

set_option maxHeartbeats 650000 in
theorem exists_palette_tree_joint_label (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]
    [Fintype (skeletonVertices T)]
    (hT : T.IsTree) (hn : 3 ≤ n) {w : ℝ} (hw : 1 ≤ w) (hLog : 1 ≤ Real.log w)
    (hSparse : ((nonleaves T).card : ℝ) ≤ n / w ^ 100)
    {j D : ℕ} (hD : 0 < D) (hj : 64 * D ≤ j + 1)
    (hFlat : (n : ℝ) / w ≤ ((j + 1 : ℕ) : ℝ) * SortedQuotas.raw T j)
    (hBudget : 2 * (36 * (nonleaves T).card + 1040) ≤ n)
    (bad : Finset (ZMod n)) (hBad : 8 * bad.card ≤ n)
    (μ : Fin D × Fin ((j + 1) / (32 * D)) × Fin 4 → ℝ) (hμ : ∀ i, 0 ≤ μ i) (hTotal : ∑ i, μ i = 1)
    (r B : ℕ) (step : Fin D → ZMod n) (slope : Fin n → ZMod n)
    {M : ℝ} (hM : 0 < M) (hUpper : ∀ i, μ i ≤ M) (hFail : D + 1 + D < n ^ 2) (hB : 1 ≤ B)
    (hSmall : paletteCoreProbeBound n (nonleaves T).card ((r + 1) ^ 2) w ≤ B) :
    ∃ (missing : skeletonVertices T) (group : (Fin D × Fin ((j + 1) / (32 * D)) × Fin 4) ↪ Fin n)
      (label : Fin n → ZMod n),
      let sites := (nonleaves T).erase missing.val
      PaletteCoreEstimates T sites label group μ r B step (slope missing.val) w M ∧
      (T.induce (skeletonVertices T)).degree missing ≤ 2 ∧
      T.degree missing.val * (nonleaves T).card ≤ 8 * n ∧
      (∀ i, group i ∈ sites ∧ w ^ 64 ≤ (leafNeighbourCount T (group i) : ℝ) ∧
        (n : ℝ) / w ≤ ((j + 1 : ℕ) : ℝ) * leafNeighbourCount T (group i)) ∧
      ∀ a k, PaletteQuartetCondition (fun s => label (group (a,k,s))) (step a) bad := by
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
  have hSmall' : paletteCoreProbeBound n (univ : Finset W).card ((r + 1) ^ 2) w ≤ B := by
    rw [← card_map place, hSites]
    have h : sites.card ≤ (nonleaves T).card := card_le_card (erase_subset missing.val (nonleaves T))
    have hw' := zero_le_one.trans hw
    apply le_trans _ hSmall
    unfold paletteCoreProbeBound
    gcongr
  obtain ⟨lab, hEst, hStep⟩ := exists_palette_core_joint_label core
    ((skeleton_isTree hT missing.property).isAcyclic.induce _) parent
    (fun x : W => U.dist x.val missing) hOrient hDepth marked hClosed
    group hGroupDeg hGroupInd hBound bad hBad μ hμ hTotal r B step (slope missing.val) (zero_lt_one.trans_le hw)
    hLog hM hUpper hFail hB hSmall'
  have hRainbow := hEst.rainbow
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
  have hImages : sites.image label = (univ : Finset W).image lab := by
    rw [← hSites, Finset.map_eq_image, image_image]
    exact image_congr (fun x _ => hAt x)
  have hColours : batchOldColours T sites label = batchOldColours core univ lab := by
    rw [← hSites]
    exact batchOldColours_map (univ : Finset W) place lab label hAdj hAt
  have hSiteCard : sites.card = (univ : Finset W).card := by rw [← hSites, card_map]
  have hShift : label ∘ group' = fun i => lab (group i).val := funext hGroupAt
  have hCore : PaletteCoreEstimates T sites label group' μ r B step (slope missing.val) w M := by
    refine ⟨hFinal, fun c => ?_, fun a x R hR => ?_, fun a x => ?_⟩
    · dsimp only
      rw [hImages, hColours, hSiteCard]
      exact hEst.occupancy c
    · rw [hShift, hColours, hSiteCard]
      rw [hImages] at hR
      exact hEst.row a x R hR
    · simp only [hGroupAt, hImages, hSiteCard]
      exact hEst.column a x
  refine ⟨missing, group', label, hCore, hDegree, hExt, fun i => ?_, fun a k => ?_⟩
  · have hm : group' i ∈ sites := by
      rw [← hSites]
      exact mem_map.mpr ⟨(group i).val, mem_univ _, rfl⟩
    exact ⟨hm, hQuota i⟩
  · simp only [hGroupAt]
    exact hStep a k

end HarmoniousTrees.Compact
