module

public import HarmoniousTrees.Compact.HubPairs

@[expose] public section

/-! Residue maximality for ray endpoints in the compact hub palette. -/

namespace HarmoniousTrees.Compact

open BoundedSkeletonResidues

namespace HubExpression

theorem support_no_v {s : ℕ} (x : HubExpression s) (hx : x.positiveHub = false) :
    Vertex.v ∉ x.support := by
  unfold support
  rw [hx]
  cases x.negativeHub <;> cases h : x.ordinary with
  | none => simp [h,ordinarySupport]
  | some c => cases c <;> simp [h,ordinarySupport]

theorem support_insert_v {s : ℕ} {x y : HubExpression s}
    (hx : x.positiveHub = false) (hy : y.positiveHub = true)
    (hu : x.negativeHub = y.negativeHub) (ho : x.ordinary = y.ordinary) :
    y.support = insert Vertex.v x.support := by
  ext q
  simp only [support,hx,hy,← hu,← ho,Bool.false_eq_true,if_false,if_true,Finset.empty_union,
    Finset.mem_union,Finset.mem_singleton,Finset.mem_insert]
  tauto

end HubExpression

namespace HubPalette

variable {s : ℕ} {g u v : ℝ} {weights : Fin s → ℝ} (P : HubPalette s g u v weights)

theorem label_bounds (w : Vertex s) : P.label w ∈ Set.Icc (-P.parameters.A) P.parameters.B := by
  have hA := P.parameters.A_pos
  have hB := hA.trans P.parameters.B_gt
  cases w with
  | hub => rw [P.label_zero]; exact ⟨by omega, hB.le⟩
  | u => rw [P.label_u]; exact ⟨le_rfl,by omega⟩
  | v => rw [P.label_v]; exact ⟨by omega,le_rfl⟩
  | ordinary i =>
    rw [P.label_ordinary]
    exact ⟨(P.ordinary_range i).1.le,(P.ordinary_range i).2.le.trans hB.le⟩

theorem residue_B_below_pair {e f : HubExpression s}
    (he : e.support.card = 2) (hf : f.support.card ≤ 2)
    (h : e.eval P.parameters.A P.parameters.B P.parameters.t ≡
      f.eval P.parameters.A P.parameters.B P.parameters.t [ZMOD P.parameters.B]) :
    f.eval P.parameters.A P.parameters.B P.parameters.t ≤ e.eval P.parameters.A P.parameters.B P.parameters.t := by
  obtain ⟨hu,ho⟩ := HubExpression.mod_B_class P.parameters h
  have hB := P.parameters.A_pos.trans P.parameters.B_gt
  by_contra! hBad
  have hFlag :
      HubExpression.flag e.positiveHub * P.parameters.B <
        HubExpression.flag f.positiveHub * P.parameters.B := by
    unfold HubExpression.eval at hBad
    rw [hu,ho] at hBad
    linarith
  have hCases : e.positiveHub = false ∧ f.positiveHub = true := by
    cases hE : e.positiveHub <;> cases hF : f.positiveHub <;>
      simp [hE,hF,HubExpression.flag] at hFlag ⊢
    omega
  rw [HubExpression.support_insert_v hCases.1 hCases.2 hu ho,
    Finset.card_insert_of_notMem (HubExpression.support_no_v e hCases.1),he] at hf
  omega

theorem residue_A_below_row {c : Vertex s} (hc : c ≠ .u) {f : HubExpression s}
    (h : P.label c ≡ f.eval P.parameters.A P.parameters.B P.parameters.t [ZMOD P.parameters.A]) :
    f.eval P.parameters.A P.parameters.B P.parameters.t ≤ P.label c := by
  change (HubExpression.ofVertex c).eval P.parameters.A P.parameters.B P.parameters.t ≡ _ [ZMOD _] at h
  obtain ⟨hv,ho⟩ := HubExpression.mod_A_class P.parameters h
  have hNeg : (HubExpression.ofVertex c).negativeHub = false := by
    cases c <;> simp_all [HubExpression.ofVertex]
  unfold label HubExpression.eval
  rw [hv,ho,hNeg]
  have hA := P.parameters.A_pos
  cases h : f.negativeHub <;> simp [HubExpression.flag,h] <;> omega

end HubPalette

end HarmoniousTrees.Compact
