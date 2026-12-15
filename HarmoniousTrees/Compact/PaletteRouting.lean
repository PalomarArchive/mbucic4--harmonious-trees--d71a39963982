module

public import HarmoniousTrees.Compact.RayPalette
public import HarmoniousTrees.BoundedSkeletonApply

@[expose] public section

/-! The bounded core has disjoint rays with the compact palette's residues. -/

namespace HarmoniousTrees.Compact

open BoundedSkeletonResidues IntegerRayRouting

noncomputable section

namespace HubPalette

variable {s : ℕ} {g u v : ℝ} {weights : Fin s → ℝ} (P : HubPalette s g u v weights)

def paletteRows : Finset ℤ := Finset.univ.image P.label

def paletteColours (H : SimpleGraph (Vertex s)) : Finset ℤ := by
  classical
  let : Fintype H.edgeSet := H.fintypeEdgeSet
  exact Finset.univ.image (fun e : H.edgeSet => edgeSum P.label e.val)

def paletteGap (H : SimpleGraph (Vertex s)) : ℤ := by
  classical
  exact if H.Adj .hub .u then 0 else -P.parameters.A

def paletteStarts (H : SimpleGraph (Vertex s)) : Finset ℤ := P.paletteColours H \ P.paletteRows
def paletteTargets (H : SimpleGraph (Vertex s)) : Finset ℤ :=
  (P.paletteRows \ P.paletteColours H).erase (P.paletteGap H)
def paletteOccupied (H : SimpleGraph (Vertex s)) : Finset ℤ := P.paletteRows ∪ P.paletteColours H

def forbiddenBelow (z : ℤ) : Set ℤ := { x | ∃ j : ℕ, 0 < j ∧ x = z - (j : ℤ) * P.parameters.B }

def paletteForbidden (H : SimpleGraph (Vertex s)) : Set ℤ :=
  (P.paletteOccupied H : Set ℤ) ∪ P.forbiddenBelow (P.paletteGap H)

theorem mem_paletteRows {t : ℤ} : t ∈ P.paletteRows ↔ ∃ x, P.label x = t := by
  simp [paletteRows]

theorem mem_paletteColours {H : SimpleGraph (Vertex s)} {t : ℤ} :
    t ∈ P.paletteColours H ↔ ∃ a b, H.Adj a b ∧ P.label a + P.label b = t := by
  classical
  change t ∈ (Finset.univ.image (fun e : H.edgeSet => edgeSum P.label e.val)) ↔ _
  constructor
  · intro h
    obtain ⟨⟨e,he⟩,-,ht⟩ := Finset.mem_image.mp h
    revert he ht
    refine e.inductionOn ?_
    intro a b hab ht
    exact ⟨a,b,hab,ht⟩
  · rintro ⟨a,b,hab,ht⟩
    exact Finset.mem_image.mpr ⟨⟨s(a,b),hab⟩,Finset.mem_univ _,ht⟩

theorem palette_distinct_colours (H : SimpleGraph (Vertex s)) : HasDistinctEdgeSums H P.label := by
  apply (hasDistinctEdgeSums_iff _ _).mpr
  intro a b x y hab hxy h
  rcases P.pair_sums_distinct hab.ne hxy.ne h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · change a = x at h₁
    change b = y at h₂
    rw [h₁,h₂]
  · change a = y at h₁
    change b = x at h₂
    rw [h₁,h₂,Sym2.eq_swap]

theorem row_mem_paletteColours_iff (H : SimpleGraph (Vertex s)) (x : Vertex s) :
    P.label x ∈ P.paletteColours H ↔ H.Adj .hub x := by
  rw [P.mem_paletteColours]
  constructor
  · rintro ⟨a,b,hab,he⟩
    by_cases ha : a = .hub
    · subst a
      have hb : b = x := P.label_injective (by simpa using he)
      simpa [hb] using hab
    by_cases hb : b = .hub
    · subst b
      have hx : a = x := P.label_injective (by simpa using he)
      simpa [hx] using hab.symm
    exact (P.off_hub_sum_avoids_labels ha hb hab.ne x he).elim
  · intro h
    exact ⟨.hub,x,h,by simp⟩

theorem paletteGap_mem (H : SimpleGraph (Vertex s)) :
    P.paletteGap H ∈ P.paletteRows \ P.paletteColours H := by
  classical
  by_cases hAdj : H.Adj .hub .u
  · rw [paletteGap,ite_eq_left hAdj,← P.label_zero]
    exact Finset.mem_sdiff.mpr ⟨P.mem_paletteRows.mpr ⟨.hub,rfl⟩,
      fun h => ((P.row_mem_paletteColours_iff H _).mp h).ne rfl⟩
  · rw [paletteGap,ite_eq_right hAdj,← P.label_u]
    exact Finset.mem_sdiff.mpr ⟨P.mem_paletteRows.mpr ⟨.u,rfl⟩,
      fun h => hAdj ((P.row_mem_paletteColours_iff H _).mp h)⟩

theorem paletteGap_bounds (H : SimpleGraph (Vertex s)) :
    P.paletteGap H ∈ Set.Icc (-P.parameters.A) 0 := by
  classical
  have hA := P.parameters.A_pos
  unfold paletteGap
  split <;> exact ⟨by omega,by omega⟩

theorem u_not_paletteTarget (H : SimpleGraph (Vertex s)) : P.label .u ∉ P.paletteTargets H := by
  classical
  intro h
  obtain ⟨hNe,hMem⟩ := Finset.mem_erase.mp h
  by_cases hAdj : H.Adj .hub .u
  · exact (Finset.mem_sdiff.mp hMem).2 ((P.row_mem_paletteColours_iff H .u).mpr hAdj)
  · exact hNe (by simp [paletteGap,hAdj])

theorem palette_card_balance {H : SimpleGraph (Vertex s)} (hTree : H.IsTree) :
    (P.paletteStarts H).card = (P.paletteTargets H).card := by
  classical
  have hRows : P.paletteRows.card = Nat.card (Vertex s) := by
    rw [paletteRows,Finset.card_image_of_injective _ P.label_injective,
      Finset.card_univ,Nat.card_eq_fintype_card]
  have hCols : (P.paletteColours H).card = Nat.card H.edgeSet := by
    let : Fintype H.edgeSet := H.fintypeEdgeSet
    change (Finset.univ.image (fun e : H.edgeSet => edgeSum P.label e.val)).card = _
    rw [Finset.card_image_of_injective _ (fun a b h =>
      Subtype.ext (P.palette_distinct_colours H a.property b.property h)),
      Finset.card_univ,Nat.card_eq_fintype_card]
  have hTree' := hTree.ncard_edgeSet_add_one
  change Nat.card H.edgeSet + 1 = Nat.card (Vertex s) at hTree'
  have h₁ := Finset.card_sdiff_add_card_inter (P.paletteColours H) P.paletteRows
  have h₂ := Finset.card_sdiff_add_card_inter P.paletteRows (P.paletteColours H)
  rw [Finset.inter_comm] at h₁
  have hGap := Finset.card_erase_add_one (P.paletteGap_mem H)
  change (P.paletteColours H \ P.paletteRows).card =
    ((P.paletteRows \ P.paletteColours H).erase (P.paletteGap H)).card
  omega

theorem occupied_expression {H : SimpleGraph (Vertex s)} {x : ℤ} (hx : x ∈ P.paletteOccupied H) :
    ∃ e : HubExpression s, e.support.card ≤ 2 ∧
      e.eval P.parameters.A P.parameters.B P.parameters.t = x := by
  rcases Finset.mem_union.mp hx with h | h
  · obtain ⟨a,ha⟩ := P.mem_paletteRows.mp h
    exact ⟨.ofVertex a,(HubExpression.support_ofVertex_card a).trans (by decide),ha⟩
  · obtain ⟨a,b,hab,he⟩ := P.mem_paletteColours.mp h
    obtain ⟨e,hs,hv⟩ := P.pair_expression hab.ne
    refine ⟨e,?_,hv.trans he⟩
    rw [hs]
    exact Finset.card_erase_le.trans (by simp [hab.ne])

theorem start_expression {H : SimpleGraph (Vertex s)} {x : ℤ} (hx : x ∈ P.paletteStarts H) :
    ∃ e : HubExpression s, e.support.card = 2 ∧
      e.eval P.parameters.A P.parameters.B P.parameters.t = x := by
  obtain ⟨hc,hr⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨a,b,hab,he⟩ := P.mem_paletteColours.mp hc
  have ha : a ≠ .hub := by
    intro h
    subst a
    exact hr (P.mem_paletteRows.mpr ⟨b,by simpa using he⟩)
  have hb : b ≠ .hub := by
    intro h
    subst b
    exact hr (P.mem_paletteRows.mpr ⟨a,by simpa using he⟩)
  obtain ⟨e,hs,hv⟩ := P.pair_expression hab.ne
  refine ⟨e,?_,hv.trans he⟩
  rw [hs,Finset.erase_eq_of_notMem (by simp [Ne.symm ha,Ne.symm hb]),Finset.card_pair hab.ne]

theorem target_vertex {H : SimpleGraph (Vertex s)} {x : ℤ} (hx : x ∈ P.paletteTargets H) :
    ∃ a : Vertex s, a ≠ .u ∧ P.label a = x := by
  obtain ⟨a,ha⟩ := P.mem_paletteRows.mp ((Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hx)).1)
  exact ⟨a,fun h => P.u_not_paletteTarget H (by simpa [← ha,h] using hx),ha⟩

theorem occupied_bounds {H : SimpleGraph (Vertex s)} {x : ℤ} (hx : x ∈ P.paletteOccupied H) :
    x ∈ Set.Icc (-2 * P.parameters.A) (2 * P.parameters.B) := by
  have hA := P.parameters.A_pos
  have hB := hA.trans P.parameters.B_gt
  rcases Finset.mem_union.mp hx with hr | hc
  · obtain ⟨a,rfl⟩ := P.mem_paletteRows.mp hr
    obtain ⟨h₁,h₂⟩ := P.label_bounds a
    change -P.parameters.A ≤ _ at h₁
    change _ ≤ P.parameters.B at h₂
    exact ⟨by omega,by omega⟩
  · obtain ⟨a,b,ha,rfl⟩ := P.mem_paletteColours.mp hc
    obtain ⟨h₁,h₂⟩ := P.label_bounds a
    obtain ⟨h₃,h₄⟩ := P.label_bounds b
    change -P.parameters.A ≤ _ at h₁ h₃
    change _ ≤ P.parameters.B at h₂ h₄
    exact ⟨by omega,by omega⟩

theorem occupied_below_start {H : SimpleGraph (Vertex s)} {x y : ℤ}
    (hx : x ∈ P.paletteStarts H) (hy : y ∈ P.paletteOccupied H)
    (hMod : y % P.parameters.B = x % P.parameters.B) : y ≤ x := by
  obtain ⟨e,he,hEval⟩ := P.start_expression hx
  obtain ⟨f,hf,hEval'⟩ := P.occupied_expression hy
  exact hEval ▸ hEval' ▸ P.residue_B_below_pair he hf
    (show e.eval P.parameters.A P.parameters.B P.parameters.t ≡ _ [ZMOD P.parameters.B] by
      change _ % P.parameters.B = _ % P.parameters.B
      rw [hEval,hEval']
      exact hMod.symm)

theorem occupied_below_target {H : SimpleGraph (Vertex s)} {x y : ℤ}
    (hx : x ∈ P.paletteTargets H) (hy : y ∈ P.paletteOccupied H)
    (hMod : y % P.parameters.A = x % P.parameters.A) : y ≤ x := by
  obtain ⟨c,hc,hEval⟩ := P.target_vertex hx
  obtain ⟨f,hf,hEval'⟩ := P.occupied_expression hy
  exact hEval ▸ hEval' ▸ P.residue_A_below_row hc
    (show P.label c ≡ _ [ZMOD P.parameters.A] by
      change _ % P.parameters.A = _ % P.parameters.A
      rw [hEval,hEval']
      exact hMod.symm)

theorem forbiddenBelow_lt_label (H : SimpleGraph (Vertex s)) {x : ℤ}
    (hx : x ∈ P.forbiddenBelow (P.paletteGap H)) (c : Vertex s) : x < P.label c := by
  obtain ⟨j,hj,rfl⟩ := hx
  have hA := P.parameters.A_pos
  have hAB := P.parameters.B_gt
  have hB := hA.trans hAB
  have hBound := (P.label_bounds c).1
  change -P.parameters.A ≤ P.label c at hBound
  have hGap := (P.paletteGap_bounds H).2
  change P.paletteGap H ≤ 0 at hGap
  have hStep := mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ j by exact_mod_cast hj) hB.le
  rw [one_mul] at hStep
  omega

theorem start_not_forbiddenBelow {H : SimpleGraph (Vertex s)} {x : ℤ}
    (hx : x ∈ P.paletteStarts H) : x ∉ P.forbiddenBelow (P.paletteGap H) := by
  rintro ⟨j,hj,hxj⟩
  have hGap : P.paletteGap H ∈ P.paletteOccupied H :=
    Finset.mem_union_left _ (Finset.mem_sdiff.mp (P.paletteGap_mem H)).1
  have hMod : x % P.parameters.B = P.paletteGap H % P.parameters.B := by
    rw [hxj,sub_eq_add_neg,← neg_mul]
    exact Int.add_mul_emod_self_right _ _ _
  have hBelow := P.occupied_below_start hx hGap hMod.symm
  have hPos := mul_pos (show (0 : ℤ) < j by exact_mod_cast hj) (P.parameters.A_pos.trans P.parameters.B_gt)
  omega

theorem palette_routing {H : SimpleGraph (Vertex s)} (hTree : H.IsTree) :
    Nonempty (Routing P.parameters.A P.parameters.B (P.paletteStarts H) (P.paletteTargets H)
      (-2 * P.parameters.A) (2 * P.parameters.B + P.parameters.A * P.parameters.B)
      (P.paletteForbidden H)) := by
  have hA := P.parameters.A_pos
  have hAB := P.parameters.B_gt
  have hB := hA.trans hAB
  have hS {x} (hx : x ∈ P.paletteStarts H) : x ∈ P.paletteOccupied H :=
    Finset.mem_union_right _ (Finset.mem_sdiff.mp hx).1
  have hT {x} (hx : x ∈ P.paletteTargets H) : x ∈ P.paletteOccupied H :=
    Finset.mem_union_left _ (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hx)).1
  have hGap : P.paletteGap H ∈ P.paletteOccupied H :=
    Finset.mem_union_left _ (Finset.mem_sdiff.mp (P.paletteGap_mem H)).1
  have hGapNonPos := (P.paletteGap_bounds H).2
  change P.paletteGap H ≤ 0 at hGapNonPos
  apply coprime_disjoint_ray_pairing hA hB P.parameters.coprime _ _ _ (P.palette_card_balance hTree)
    (fun x hx => P.occupied_bounds (hS hx)) (fun x hx => P.occupied_bounds (hT hx))
  · intro x hx y hy hne
    apply ray_disjoint_of_mod_ne
    intro he
    exact hne (le_antisymm (P.occupied_below_start hy (hS hx) he)
      (P.occupied_below_start hx (hS hy) he.symm))
  · intro x hx y hy hne
    apply ray_disjoint_of_mod_ne
    intro he
    exact hne (le_antisymm (P.occupied_below_target hy (hT hx) he)
      (P.occupied_below_target hx (hT hy) he.symm))
  · intro x hx y hy hForbidden
    rcases hForbidden with h | h
    · exact le_antisymm (P.occupied_below_start hx h (mod_eq_of_ray hy)) (start_le_of_mem hB.le hy)
    · obtain ⟨j,hj,hyj⟩ := h
      have hMod : y % P.parameters.B = P.paletteGap H % P.parameters.B := by
        rw [hyj,sub_eq_add_neg,← neg_mul]
        exact Int.add_mul_emod_self_right _ _ _
      have hBelow := P.occupied_below_start hx hGap (hMod.symm.trans (mod_eq_of_ray hy))
      have hxy := start_le_of_mem hB.le hy
      have hPos := mul_pos (show (0 : ℤ) < j by exact_mod_cast hj) hB
      omega
  · intro x hx y hy hForbidden
    rcases hForbidden with h | h
    · exact le_antisymm (P.occupied_below_target hx h (mod_eq_of_ray hy)) (start_le_of_mem hA.le hy)
    · obtain ⟨a,-,ha⟩ := P.target_vertex hx
      obtain ⟨j,hj,hyj⟩ := h
      have hBelow := (P.label_bounds a).1
      change -P.parameters.A ≤ P.label a at hBelow
      have hxy := start_le_of_mem hA.le hy
      have hPos := mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ j by exact_mod_cast hj) hB.le
      rw [one_mul] at hPos
      omega

end HubPalette

end

end HarmoniousTrees.Compact
