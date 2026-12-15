module

public import HarmoniousTrees.Compact.PaletteRouting
public import HarmoniousTrees.Compact.RotationLabelling
public import HarmoniousTrees.Compact.QuotaGrouping
public import HarmoniousTrees.Compact.CoreShiftBudget

@[expose] public section

/-! The finite, directly counted form of compact bounded-skeleton routing. -/

namespace HarmoniousTrees.Compact

open BoundedSkeletonResidues IntegerRayRouting

noncomputable section

private theorem paletteRows_eq_range {W : Type*} {s : ℕ} {g u v : ℝ} {weights : Fin s → ℝ}
    (P : HubPalette s g u v weights) (e : W ≃ Vertex s) :
    (P.paletteRows : Set ℤ) = Set.range (P.label ∘ e) := by
  ext t
  rw [Finset.mem_coe,P.mem_paletteRows,Set.mem_range]
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨e.symm a,by simp⟩
  · rintro ⟨a,rfl⟩
    exact ⟨e a,rfl⟩

private theorem paletteColours_eq_range {W : Type*} {s : ℕ} {g u v : ℝ} {weights : Fin s → ℝ}
    (P : HubPalette s g u v weights) (H : SimpleGraph W) (e : W ≃ Vertex s) :
    (P.paletteColours (H.map e) : Set ℤ) =
      Set.range (fun a : H.edgeSet => edgeSum (P.label ∘ e) a.val) := by
  ext t
  rw [Finset.mem_coe,P.mem_paletteColours,Set.mem_range]
  constructor
  · rintro ⟨a,b,hab,hEval⟩
    have hab' := (SimpleGraph.Iso.map e H).symm.map_adj_iff.mpr hab
    refine ⟨⟨s(e.symm a,e.symm b),hab'⟩,?_⟩
    simpa only [edgeSum_mk,Function.comp_apply,Equiv.apply_symm_apply] using hEval
  · rintro ⟨⟨a,ha⟩,hEval⟩
    revert ha hEval
    refine a.inductionOn ?_
    intro a b hab hEval
    exact ⟨e a,e b,(SimpleGraph.Iso.map e H).map_adj_iff.mpr hab,hEval⟩

def HubPalette.rayWidth {s : ℕ} {g u v : ℝ} {weights : Fin s → ℝ}
    (P : HubPalette s g u v weights) : ℤ :=
  2 * P.parameters.B + P.parameters.A * P.parameters.B + 1 + 2 * P.parameters.A

/-- If the leaf quotas dominate the fixed routing interval and the total
displacement has the required margin, the compact core routes and rotations
give a rainbow bijection on the whole tree. -/
theorem rainbow_of_compact_coded_skeleton {V : Type} [Finite V] {G : SimpleGraph V}
    {s : ℕ} {g₀ u₀ v₀ : ℝ} {weights : Fin s → ℝ} (P : HubPalette s g₀ u₀ v₀ weights)
    (hTree : G.IsTree) (g u v : skeletonVertices G) (e : skeletonVertices G ≃ Vertex s)
    (heG : e g = .hub) (heU : e u = .u) (heV : e v = .v)
    (hCountU : P.rayWidth.toNat ≤ leafNeighbourCount G u.val)
    (hCountV : P.rayWidth.toNat ≤ leafNeighbourCount G v.val)
    (hShiftLow : 2 * P.parameters.A + P.parameters.B * P.rayWidth <
      fullCoreShift G (P.label ∘ e))
    (hMargin : P.parameters.B * P.rayWidth + (P.parameters.B - 1) *
        (fullCoreShift G (P.label ∘ e) + P.parameters.B * P.rayWidth + P.parameters.B ^ 3) ≤
      P.parameters.B * (leafNeighbourCount G g.val : ℤ)) :
    ∃ label : V → ZMod (Nat.card V), IsRainbowBijection G label := by
  classical
  let : Nonempty V := ⟨g.val⟩
  let : NeZero (Nat.card V) := ⟨Nat.ne_of_gt Nat.card_pos⟩
  let core := skeletonVertices G
  let H := (G.induce core).map e
  let before := P.label ∘ e
  let A := P.parameters.A
  let B := P.parameters.B
  let lo := -2 * A
  let cap := 2 * B + A * B
  let z := P.paletteGap H
  have hA : 0 < A := P.parameters.A_pos
  have hAB : A < B := P.parameters.B_gt
  have hB : 0 < B := hA.trans hAB
  have hWidth : P.rayWidth = cap + 1 - lo := by unfold HubPalette.rayWidth; dsimp [cap,lo,A,B]; ring
  have hWidthNonneg : 0 ≤ P.rayWidth := by
    rw [hWidth]
    dsimp [cap,lo]
    nlinarith [mul_nonneg hA.le hB.le]
  have hgu : g.val ≠ u.val := by
    intro h
    have hEq := congrArg e (Subtype.ext h : g = u)
    rw [heG,heU] at hEq
    cases hEq
  have hgv : g.val ≠ v.val := by
    intro h
    have hEq := congrArg e (Subtype.ext h : g = v)
    rw [heG,heV] at hEq
    cases hEq
  have huv : u.val ≠ v.val := by
    intro h
    have hEq := congrArg e (Subtype.ext h : u = v)
    rw [heU,heV] at hEq
    cases hEq
  have hH : H.IsTree := (SimpleGraph.Iso.map e _).isTree_iff.mp (skeleton_isTree hTree g.property)
  obtain ⟨R⟩ := P.palette_routing hH
  have hX := paletteRows_eq_range P e
  have hE := paletteColours_eq_range P (G.induce core) e
  have hS : (P.paletteStarts H : Set ℤ) =
      (Set.range fun a : (G.induce core).edgeSet => edgeSum before a.val) \ Set.range before := by
    rw [HubPalette.paletteStarts, Finset.coe_sdiff,hX,hE]
  have hT : (P.paletteTargets H : Set ℤ) =
      (Set.range before \
         (Set.range fun a : (G.induce core).edgeSet => edgeSum before a.val)) \ {z} := by
    rw [HubPalette.paletteTargets,Finset.coe_erase,Finset.coe_sdiff,hX,hE]
  have hz : z ∈ Set.range before \ (Set.range fun a : (G.induce core).edgeSet => edgeSum before a.val) := by
    rw [← hX,← hE,← Finset.coe_sdiff]
    exact P.paletteGap_mem H
  have hExc : Set.range before ∪ (Set.range fun a : (G.induce core).edgeSet => edgeSum before a.val) ⊆
      P.paletteForbidden H := by
    rw [← hX,← hE,← Finset.coe_union]
    exact Set.subset_union_left
  have hU : before u = -A := by simp [before,heU,A]
  have hV : before v = B := by simp [before,heV,B]
  have hOld := P.label_injective.comp e.injective
  have hOldColours : HasDistinctEdgeSums (G.induce core) before :=
    (P.palette_distinct_colours H).comp_iso (SimpleGraph.Iso.map e (G.induce core))
  obtain ⟨chosen,hChosen,⟨answer⟩⟩ := exists_routed_labels R hA hB core u v huv before z
    hU hV hOld hOldColours hS hT hz hExc (directLeavesFinset G u.val) (directLeavesFinset G v.val)
    (fun w hw => ⟨mem_directLeavesFinset.mp hw,leaf_outside_skeleton (mem_directLeavesFinset.mp hw)⟩)
    (fun w hw => ⟨mem_directLeavesFinset.mp hw,leaf_outside_skeleton (mem_directLeavesFinset.mp hw)⟩)
    (by change (cap + 1 - lo).toNat ≤ _; rw [← hWidth,directLeavesFinset_card]; exact hCountU)
    (by change (cap + 1 - lo).toNat ≤ _; rw [← hWidth,directLeavesFinset_card]; exact hCountV)
  have hLeaves (i) : IsLeafAt G (chosen i) u.val ∨ IsLeafAt G (chosen i) v.val :=
    (hChosen i).elim (fun h => Or.inl (mem_directLeavesFinset.mp h)) (fun h => Or.inr (mem_directLeavesFinset.mp h))
  let used := core ∪ Set.range chosen
  let zeroLeaves := leafNeighbours G g.val
  have hUse : used ⊆ zeroLeavesᶜ := routed_vertices_avoid_hub_leaves hgu hgv hLeaves
  have hNotCore (i) : chosen i ∉ core := (hLeaves i).elim leaf_outside_skeleton leaf_outside_skeleton
  have hBetween (w : core) : before w ∈ Set.Icc lo cap := by
    have h := P.label_bounds (e w)
    have hh : 0 ≤ A * B := mul_nonneg hA.le hB.le
    change -A ≤ _ ∧ _ ≤ B at h
    change lo ≤ before w ∧ before w ≤ cap
    dsimp [before,lo,cap]
    omega
  have hAnswer (w : used) : answer.label w ∈ Set.Icc lo cap ∧
      answer.label w ∉ P.forbiddenBelow z := by
    refine ⟨answer.label_bounds hA hB lo cap le_rfl le_rfl hBetween w,?_⟩
    rcases w.property with hw | ⟨i,hi⟩
    · have h := answer.extends_core ⟨w.val,hw⟩
      rw [show answer.label w = before ⟨w.val,hw⟩ from h]
      intro hh
      exact (lt_irrefl _ (P.forbiddenBelow_lt_label H hh (e ⟨w.val,hw⟩)))
    · have hId : w = ⟨chosen i,Or.inr ⟨i,rfl⟩⟩ := Subtype.ext hi.symm
      rw [hId,answer.selected_rows]
      intro hb
      have hRow : (R.arrows.get i).1 ∈ R.arrows.map Prod.fst :=
        List.mem_map_of_mem (List.get_mem _ i)
      exact P.start_not_forbiddenBelow (R.forbidden_row_is_start hA hB hRow (Or.inr hb)) hb
  obtain ⟨values,hInj,hColour,hNoZ,hSet,hValues,hAgree⟩ :=
    answer.residual_input_forall hUse (fun x => x ∈ Set.Icc lo cap ∧ x ∉ P.forbiddenBelow z) hAnswer
  let pending := residualLeaves zeroLeaves used
  obtain ⟨parent,hOwner⟩ := exists_residual_leaf_parent hTree.connected g.property
    (show core ⊆ used from Set.subset_union_left) hUse
  let hub : (zeroLeavesᶜ : Set V) := ⟨g.val,hUse (Or.inl g.property)⟩
  have hHub : hub ∉ pending := fun hh => hh (Or.inl g.property)
  have hZero : values ⟨hub,hHub⟩ = 0 := by
    rw [hAgree _ g.property]
    change before g = 0
    simp [before,heG]
  let Bn := B.toNat
  have hBn : (Bn : ℤ) = B := Int.toNat_of_nonneg hB.le
  have hBnPos : 0 < Bn := by omega
  have hBeforeZero : before g = 0 := by simp [before,heG]
  have hMagnitude (c : core) : |before c| ≤ B := by
    have h := P.label_bounds (e c)
    change -A ≤ before c ∧ before c ≤ B at h
    exact abs_le.mpr ⟨by omega,h.2⟩
  obtain ⟨keys,hKeys,hCover,hError⟩ := core_shift_budget hTree.connected g chosen
    (fun i => ⟨hNotCore i, hUse (Or.inr ⟨i,rfl⟩)⟩) before hBeforeZero hB.le hMagnitude
    (values ∘ parent) (fun w => ⟨⟨(parent w).val.val,(hOwner w).1⟩,
      (hOwner w).2.1,hAgree _ (hOwner w).1⟩)
  let shifts := keys.map (values ∘ parent)
  have hShiftTypes : ∀ x ∈ shifts, x = (Bn : ℤ) ∨ (-(Bn : ℤ) < x ∧ x < 0) := by
    rintro x hx
    obtain ⟨w,-,rfl⟩ := List.mem_map.mp hx
    let c : core := ⟨(parent w).val.val,(hOwner w).1⟩
    have hValue : (values ∘ parent) w = P.label (e c) := hAgree _ (hOwner w).1
    have hNoHub : e c ≠ .hub := by
      intro hh
      have he : c = g := e.injective (hh.trans heG.symm)
      have he' : (parent w).val.val = g.val := congrArg Subtype.val he
      exact w.val.property (Eq.mp (congrArg (fun p : V => IsLeafAt G w.val.val p) he')
        (hOwner w).2.1)
    rw [hValue,hBn]
    cases he : e c with
    | hub => exact (hNoHub he).elim
    | v => exact Or.inl P.label_v
    | u =>
      rw [P.label_u]
      exact Or.inr ⟨by omega,by omega⟩
    | ordinary i =>
      rw [P.label_ordinary]
      exact Or.inr ⟨by have h := (P.ordinary_range i).1; change -A < _ at h; omega,(P.ordinary_range i).2⟩
  let qPos := shifts.count (Bn : ℤ)
  let quotas := shiftQuotas shifts
  have hPerm : (quotaShifts Bn qPos quotas).Perm shifts :=
    shiftQuotas_perm hBnPos shifts (fun x hx => (hShiftTypes x hx).imp id And.right)
  have hUsedCount : (R.arrows.length : ℤ) ≤ P.rayWidth := by
    have h := R.arrows_length_le hA hB
    change R.arrows.length ≤ (cap + 1 - lo).toNat at h
    rw [← hWidth] at h
    exact (Int.ofNat_le.mpr h).trans_eq (Int.toNat_of_nonneg hWidthNonneg)
  have hError' : |fullCoreShift G before - shifts.sum| ≤ B * P.rayWidth :=
    hError.trans (mul_le_mul_of_nonneg_left hUsedCount hB.le)
  obtain ⟨hErrLo,hErrUp⟩ := abs_le.mp hError'
  have hShiftLow' : 2*A + B*P.rayWidth < fullCoreShift G before := hShiftLow
  have hPos : 0 < (quotaShifts Bn qPos quotas).sum := by rw [hPerm.sum_eq]; linarith
  have hzTop := (P.paletteGap_bounds H).2
  change z ≤ 0 at hzTop
  have hGap : z - (quotaShifts Bn qPos quotas).sum < lo := by
    rw [hPerm.sum_eq]
    dsimp [lo]
    linarith
  have hQuotas := shiftQuotas_positive shifts
  obtain ⟨hMagQ,hLengthQ⟩ := shiftQuotas_bounds shifts hShiftTypes
  have hBbudget := quota_leftover_budget hBnPos quotas hQuotas hMagQ hLengthQ hPos
  let b := (qPos - reservedPos Bn quotas : ℤ)
  have hBbudget' : B * ((qPos - reservedPos Bn quotas : ℕ) : ℤ) ≤
      fullCoreShift G before + B * P.rayWidth + B ^ 3 := by
    rw [hBn,hPerm.sum_eq] at hBbudget
    linarith
  let : Fintype (pendingᶜ : Set (zeroLeavesᶜ : Set V)) := Fintype.ofFinite _
  let X := Finset.univ.image values
  have hLabelRange : Set.range values = (X : Set ℤ) := by ext x; simp [X]
  have hXBounds (x : ℤ) (hx : x ∈ X) : x ∈ Set.Icc lo cap := by
    obtain ⟨w,-,rfl⟩ := Finset.mem_image.mp hx
    exact (hValues w).1
  have hzMem : z ∈ X := by
    change z ∈ (X : Set ℤ)
    rw [← hLabelRange,hSet]
    exact Or.inl rfl
  have hClr : Set.range (fun a : ((G.induce zeroLeavesᶜ).induce pendingᶜ).edgeSet =>
      edgeSum values a.val) = (X.erase z : Set ℤ) := by
    ext x
    simp only [Finset.mem_coe,Finset.mem_erase]
    constructor
    · intro hx
      obtain ⟨a,rfl⟩ := hx
      exact ⟨hNoZ a,by
        rw [← Finset.mem_coe,← hLabelRange,hSet]
        exact Or.inr ⟨a,rfl⟩⟩
    · rintro ⟨hx,hxm⟩
      have hm : x ∈ Set.range values := hLabelRange.symm ▸ hxm
      exact ((hSet x).mp hm).resolve_left hx
  have hFall : ∀ j : ℕ, 0 < j → z - (j : ℤ)*(Bn : ℤ) ∉ X := by
    intro j hj hMem
    obtain ⟨w,-,hw⟩ := Finset.mem_image.mp hMem
    exact (hValues w).2 ⟨j,hj,by rwa [hBn] at hw⟩
  have hMoney : cap - lo + 1 - (X.card : ℤ) + ((Bn : ℤ) - 1) *
      ((qPos - reservedPos Bn quotas : ℕ) : ℤ) ≤ (zeroLeaves.ncard : ℤ) := by
    have hM : B * P.rayWidth + (B - 1) *
        (fullCoreShift G before + B * P.rayWidth + B ^ 3) ≤ B * (zeroLeaves.ncard : ℤ) := hMargin
    have hBudgetScaled := mul_le_mul_of_nonneg_left hBbudget' (show 0 ≤ B-1 by omega)
    have hMoney' : P.rayWidth + (B - 1) * ((qPos - reservedPos Bn quotas : ℕ) : ℤ) ≤
        (zeroLeaves.ncard : ℤ) := (mul_le_mul_iff_of_pos_left hB).mp (by nlinarith)
    rw [hBn]
    have hCards : 0 ≤ (X.card : ℤ) := by positivity
    linarith
  exact rainbow_of_quota_rotations rfl zeroLeaves hub (fun w => w.property) pending parent
    (fun w => (hOwner w).2.2) hHub values hZero hInj hColour keys hKeys hCover hzMem
    hLabelRange hClr hXBounds hBnPos quotas hQuotas hFall hPerm hGap hMoney

end

end HarmoniousTrees.Compact
