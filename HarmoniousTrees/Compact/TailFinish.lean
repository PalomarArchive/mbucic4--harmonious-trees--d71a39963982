module

public import HarmoniousTrees.Compact.TailBounds
public import HarmoniousTrees.Compact.TailOrder
public import HarmoniousTrees.Compact.HubLeafReserves
public import HarmoniousTrees.Compact.OrdinaryTableFinish

@[expose] public section

/-! Complete a bounded saved forest after making zero a colour. The
quota constant covers all old rows and all final interval leaves. -/

namespace HarmoniousTrees.Compact.HubProfile

variable {n : ℕ → ℕ} {G : ∀ i, SimpleGraph (Fin (n i))} (p : HubProfile n G)

theorem offHub_parent (i : ℕ) (hT : (G i).IsTree) {g : Fin (n i)} (hg : g ∈ skeletonVertices (G i))
    (v : Fin (n i)) : (ParentDepth.ofTree hT g).parent v ∈ p.offHubVertices i := by
  apply p.core_subset_offHub
  by_cases h : v ∈ p.coreVertices i
  · exact (p.core_mem_iff i _).mpr (ParentDepth.ofTree_skeleton_closed hT hg _ ((p.core_mem_iff i _).mp h))
  · exact (p.parent_leaf i hT hg h).2

set_option maxHeartbeats 900000 in
theorem finish_saved_forest (labels : MultiHubLabels p.limit) (N C D : ℕ) :
    ∃ F K : ℕ, ∀ (i : ℕ) (hT : (G i).IsTree),
      p.hubs i labels.root ∈ skeletonVertices (G i) →
      (∀ a, K*(p.offHubVertices i).card ≤ leafNeighbourCount (G i) (p.hubs i a)) →
      ∀ (P : PartialRows (ParentDepth.ofTree hT (p.hubs i labels.root)).parent (p.hubs i labels.root))
        (least upper : ℤ), P.temporary = ∅ → P.Balanced least →
        (∀ a, p.hubs i a ∈ P.used ∧ P.value (p.hubs i a) = labels.label a) →
        (∀ x ∈ P.rows.map Prod.snd, least ≤ x ∧ x ≤ upper) →
        -((C:ℤ)*(p.offHubVertices i).card) ≤ least → upper ≤ (C:ℤ)*(p.offHubVertices i).card →
        P.used.toFinset.card ≤ D*(p.offHubVertices i).card →
        (p.offHubVertices i \ P.used.toFinset).card ≤ N →
        Nonempty (p.OrdinaryIntegerTable i hT labels F K) := by
  classical
  have hab : 0 ≤ (labels.A:ℤ)*labels.B := by positivity
  obtain ⟨E,hE⟩ := PartialRows.saved_tail_linear _ hab N C
  refine ⟨2*E,D+2*E,?_⟩
  intro i hT hg hSupply P least upper hTemp hB hHub hBounds hLo hHi hSize hRest
  let h := (p.offHubVertices i).card
  have hh : 0 < h := Finset.card_pos.mpr ⟨_,p.core_subset_offHub i ((p.core_mem_iff _ _).mpr hg)⟩
  have hQuota (a) : E*h + P.used.toFinset.card ≤ leafNeighbourCount (G i) (p.hubs i a) := by
    apply le_trans _ (hSupply a)
    rw [Nat.add_mul,Nat.mul_assoc]
    change P.used.toFinset.card ≤ D*h at hSize
    change E*h + P.used.toFinset.card ≤ D*h+2*(E*h)
    omega
  obtain ⟨pos,neg,hp,hn,hNeg,hDis,hOut,hFresh,hP,hN⟩ :=
    p.fresh_hub_reserves i hT labels hg P hHub (E*h) hQuota
  let T := ParentDepth.ofTree hT (p.hubs i labels.root)
  obtain ⟨order,hOrder,hMem,hParents,hLen⟩ := T.final_order (p.offHubVertices i) P
    (fun v _ _ => p.offHub_parent i hT hg v)
  have hCap : 0 ≤ (C:ℤ)*h := by positivity
  obtain ⟨hPosQ,hCapQ⟩ := hE h order.length ((C:ℤ)*h) hh (hLen.le.trans hRest) hCap le_rfl
  have hRange : least ≤ upper := by
    have hx := hBounds _ (P.value_mem_rows P.root_used)
    exact hx.1.trans hx.2
  obtain ⟨R,z,hBal,hActual,hKeep,hDone,hUsed,hVals,hMin⟩ := PartialRows.exists_saved_tail P order
    hOrder (fun v hv => ((hMem v).mp hv).2) hParents pos neg hDis (by
      intro v hv
      have h := Finset.disjoint_left.mp hOut.symm ((hMem v).mp hv).1
      exact ⟨fun e => h (Finset.mem_union_left _ e),fun e => h (Finset.mem_union_right _ e)⟩)
    (fun v hv => ⟨hFresh v hv,(Finset.mem_union.mp hv).elim (fun a => (hP v a).1) (fun a => (hN v a).1)⟩)
    hab labels.step_distinct labels.interval (fun v hv => (hP v hv).2) (fun v hv => (hN v hv).2)
    hCap hLo hHi hRange hB hBounds (hPosQ.trans hp.ge) (hNeg.imp id (hPosQ.trans ·))
  refine ⟨⟨R,z,(E:ℤ)*h,hActual.trans hTemp,hBal,?_,?_,?_,?_,?_⟩⟩
  · intro v hv
    by_cases h : v ∈ P.used
    · exact (hKeep v h).1
    · exact hDone v ((hMem v).mpr ⟨hv,h⟩)
  · intro a
    exact (hKeep _ (hHub a).1).2.trans (hHub a).2
  · exact fun x hx => ⟨(hVals x hx).1,(hVals x hx).2.trans hCapQ⟩
  · change (E:ℤ)*h-z ≤ ((2*E*h:ℕ):ℤ)
    push_cast
    linarith
  · intro a
    have hSub : directLeavesFinset (G i) (p.hubs i a) ∩ R.used.toFinset ⊆
        P.used.toFinset ∪ (pos ∪ neg) := by
      intro v hv
      obtain ⟨hl,hu⟩ := Finset.mem_inter.mp hv
      rcases hUsed _ (List.mem_toFinset.mp hu) with hu|hu|hu
      · exact Finset.mem_union_left _ (List.mem_toFinset.mpr hu)
      · exact ((Finset.mem_sdiff.mp ((hMem v).mp hu).1).2 (Finset.mem_biUnion.mpr
          ⟨a,Finset.mem_univ _,hl⟩)).elim
      · exact Finset.mem_union_right _ hu
    apply (Finset.card_le_card hSub).trans
    rw [Nat.add_mul,Nat.mul_assoc]
    apply (Finset.card_union_le _ _).trans
    exact Nat.add_le_add hSize ((Finset.card_union_le _ _).trans
      (show pos.card+neg.card ≤ 2*(E*h) by omega))

end HarmoniousTrees.Compact.HubProfile
