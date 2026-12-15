module

public import HarmoniousTrees.Compact.ProfileQuotas
public import HarmoniousTrees.Compact.OrdinaryLightProfile
public import HarmoniousTrees.Compact.PartialRows

@[expose] public section

/-! Select currently unused direct leaves for the two permitted shifts.
There is no negative pool in the two-hub case. -/

namespace HarmoniousTrees.Compact

theorem MultiHubLabels.step_distinct {k : ℕ} {lim : Fin k → ℝ} (L : MultiHubLabels lim) :
    (L.B:ℤ) ≠ -(L.A:ℤ) := by have := L.stepB_pos; omega

namespace HubProfile

variable {n : ℕ → ℕ} {G : ∀ i, SimpleGraph (Fin (n i))} (p : HubProfile n G)

theorem fresh_hub_reserves (i : ℕ) (hT : (G i).IsTree) (labels : MultiHubLabels p.limit)
    (hg : p.hubs i labels.root ∈ skeletonVertices (G i))
    (P : PartialRows (ParentDepth.ofTree hT (p.hubs i labels.root)).parent (p.hubs i labels.root))
    (hHub : ∀ j, p.hubs i j ∈ P.used ∧ P.value (p.hubs i j) = labels.label j)
    (wanted : ℕ)
    (hSupply : ∀ j, wanted + P.used.toFinset.card ≤ leafNeighbourCount (G i) (p.hubs i j)) :
    let D := ParentDepth.ofTree hT (p.hubs i labels.root)
    ∃ pos neg : Finset (Fin (n i)), pos.card = wanted ∧ neg.card ≤ wanted ∧
      ((labels.A:ℤ) = 0 ∨ wanted ≤ neg.card) ∧ Disjoint pos neg ∧
      Disjoint (pos ∪ neg) (p.offHubVertices i) ∧ (∀ v ∈ pos ∪ neg, v ∉ P.used) ∧
      (∀ v ∈ pos, D.parent v ∈ P.used ∧ P.value (D.parent v) = (labels.B:ℤ)) ∧
      (∀ v ∈ neg, D.parent v ∈ P.used ∧ P.value (D.parent v) = -(labels.A:ℤ)) := by
  classical
  intro D
  have pool (j : Fin p.count) :
      ∃ S : Finset (Fin (n i)), S.card = wanted ∧ ∀ v ∈ S, v ∉ p.offHubVertices i ∧ v ∉ P.used ∧
        D.parent v ∈ P.used ∧ P.value (D.parent v) = labels.label j := by
    let leaves := directLeavesFinset (G i) (p.hubs i j)
    have hSize : wanted + P.used.toFinset.card ≤ leaves.card := by
      simpa only [leaves,directLeavesFinset_card] using hSupply j
    have hDiff : wanted ≤ (leaves \ P.used.toFinset).card := by
      have ha := Finset.card_sdiff_add_card_inter leaves P.used.toFinset
      have hb : (leaves ∩ P.used.toFinset).card ≤ P.used.toFinset.card :=
        Finset.card_le_card Finset.inter_subset_right
      omega
    obtain ⟨S,hS,hCard⟩ := Finset.exists_subset_card_eq hDiff
    refine ⟨S,hCard,?_⟩
    intro v hv
    obtain ⟨hl,hn⟩ := Finset.mem_sdiff.mp (hS hv)
    have hp : D.parent v = p.hubs i j := parent_of_direct_leaf i hT hg hl
    rw [hp]
    exact ⟨fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hl⟩),
      fun h => hn (List.mem_toFinset.mpr h),hHub j⟩
  obtain ⟨pos,hPos,hp⟩ := pool labels.positive
  have hn : ∃ neg : Finset (Fin (n i)), neg.card ≤ wanted ∧ ((labels.A:ℤ) = 0 ∨ wanted ≤ neg.card) ∧
      ∀ v ∈ neg, v ∉ p.offHubVertices i ∧ v ∉ P.used ∧ D.parent v ∈ P.used ∧
        P.value (D.parent v) = -(labels.A:ℤ) := by
    rcases labels.negativeStep with ⟨_,hA,_⟩|⟨u,_,_,_,he⟩
    · exact ⟨∅,by simp,Or.inl (by simp [hA]),by simp⟩
    · obtain ⟨neg,hNeg,hn⟩ := pool u
      rw [he] at hn
      exact ⟨neg,hNeg.le,Or.inr hNeg.ge,hn⟩
  obtain ⟨neg,hNeg,hA,hn⟩ := hn
  rw [labels.positiveShift] at hp
  refine ⟨pos,neg,hPos,hNeg,hA,?_,?_,?_,fun v hv => (hp v hv).2.2,fun v hv => (hn v hv).2.2⟩
  · exact Finset.disjoint_left.mpr (fun v hv hu => labels.step_distinct
      ((hp v hv).2.2.2.symm.trans (hn v hu).2.2.2))
  · exact Finset.disjoint_left.mpr (fun v hv =>
      (Finset.mem_union.mp hv).elim (fun h => (hp v h).1) (fun h => (hn v h).1))
  · exact fun v hv => (Finset.mem_union.mp hv).elim (fun h => (hp v h).2.1) (fun h => (hn v h).2.1)

end HubProfile
end HarmoniousTrees.Compact
