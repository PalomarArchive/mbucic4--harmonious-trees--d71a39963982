module

public import HarmoniousTrees.Compact.OrdinaryDomain
public import HarmoniousTrees.Compact.OrdinaryPairFinish
public import HarmoniousTrees.Compact.TripleFinish

@[expose] public section

/-! Restore the paired heavy leaves after all ordinary layers. The scale
of each old shift is read from the row table, including in the one-hub case. -/

namespace HarmoniousTrees.Compact.HubProfile.InitialOrdinaryTable

private theorem pair_length (l : List ℤ) :
    (l.map (fun a => [a,-a])).flatten.length = 2*l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons,List.flatten_cons,List.length_append,ih,List.length_cons]
    simp [Nat.mul_add,Nat.add_comm]

private theorem pair_scale (l : List ℤ) (s : ℤ) :
    (l.map (fun a => [a,-a])).flatten.map (s*·) =
      ((l.map (s*·)).map (fun a => [a,-a])).flatten := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons,List.flatten_cons,List.map_append,ih,List.map_nil,mul_neg]

variable {n : ℕ → ℕ} {G : ∀ i, SimpleGraph (Fin (n i))} {p : HubProfile n G}
  {i L : ℕ} {hT : (G i).IsTree} {j : Fin p.count} {fixed : Finset (Fin (n i))}
  {shift : Fin p.count → ℤ} {C E : ℤ}
  (tab : p.InitialOrdinaryTable i L hT j fixed shift C E)

theorem matched_length : 2*tab.pairShifts.length = tab.matched.length := by
  have h := congrArg List.length tab.pairValues
  rw [List.length_map,pair_length] at h
  exact h.symm

theorem matched_offHub {v} (hv : v ∈ tab.matched) : v ∈ p.offHubVertices i := by
  obtain ⟨u,hu,hl⟩ := (tab.pairInventory v).mp (List.mem_append_right _ hv)
  exact p.heavy_leaf_offHub i L hu hl

theorem matched_card : tab.matched.length ≤ (p.offHubVertices i).card := by
  have h : tab.matched.toFinset ⊆ p.offHubVertices i :=
    fun _ hv => tab.matched_offHub (List.mem_toFinset.mp hv)
  simpa only [List.toFinset_card_of_nodup (List.nodup_append.mp tab.pairKeys).2.1] using Finset.card_le_card h

set_option maxHeartbeats 900000 in
theorem restore_pairs (hg : p.hubs i j ∈ skeletonVertices (G i)) (hHeavy : p.heavy i L ⊆ fixed)
    (P Q : PartialRows (ParentDepth.ofTree hT (p.hubs i j)).parent (p.hubs i j))
    (hKeep : RoundPiece.Keeps tab.rows P)
    (ambient saved boundary : Finset (Fin (n i))) (s H : ℤ) (hs : 0 < s) (hH : 0 ≤ H) (hE : 0 ≤ E)
    (hPhase : RowPhase P Q ambient tab.active saved boundary s H)
    (hAway : ∀ v ∈ tab.matched, v ∉ ambient)
    (hSaved : saved ⊆ tab.active) :
    ∃ R : PartialRows (ParentDepth.ofTree hT (p.hubs i j)).parent (p.hubs i j),
      RoundPiece.Keeps Q R ∧ RowPhase tab.rows R (ambient ∪ p.offHubVertices i) (p.offHubVertices i)
        saved boundary s (H+((2*(ambient.card+(p.offHubVertices i).card) : ℕ):ℤ)+s*E) := by
  let D := ParentDepth.ofTree hT (p.hubs i j)
  have hPar (v) (hv : v ∈ tab.matched) : D.parent v ∈ tab.rows.used := by
    obtain ⟨u,hu,hl⟩ := (tab.pairInventory _).mp (List.mem_append_right _ hv)
    have he : D.parent v = u := parent_of_direct_leaf i hT hg (mem_directLeavesFinset.mpr hl)
    rw [he]
    exact (tab.use _).mpr (.inl (hHeavy hu))
  have hUsed (v) (hv : v ∈ tab.rows.used) : v ∈ Q.used ∧ Q.value v = s*tab.rows.value v := by
    obtain ⟨hu,he⟩ := hKeep _ hv
    exact ⟨(hPhase.kept _ hu).1,by rw [(hPhase.kept _ hu).2,he]⟩
  have hMap : tab.matched.map (Q.value ∘ D.parent) =
      ((tab.pairShifts.map (s*·)).map (fun a => [a,-a])).flatten := by
    rw [← pair_scale,← tab.pairValues,List.map_map]
    exact List.map_congr_left (fun v hv => (hUsed _ (hPar v hv)).2)
  have hCard : (Q.rows.map Prod.snd).toFinset.card ≤ ambient.card := by
    have h : (Q.rows.map Prod.fst).toFinset ⊆ ambient :=
      fun v hv => hPhase.domain v (List.mem_toFinset.mp hv)
    rw [List.toFinset_card_of_nodup Q.values_nodup,List.length_map]
    simpa only [List.toFinset_card_of_nodup Q.keys_nodup,List.length_map] using Finset.card_le_card h
  let slots := 2*(ambient.card+(p.offHubVertices i).card)
  have hRoom : 2*((Q.rows.map Prod.snd).toFinset.card+2*(tab.pairShifts.map (s*·)).length) < slots+1 := by
    rw [List.length_map,tab.matched_length]
    have := tab.matched_card
    dsimp [slots]
    omega
  obtain ⟨R,hKeys,hR,hN,hTransfer,hBound⟩ := Q.install_saved_pairs tab.matched
    (List.nodup_append.mp tab.pairKeys).2.1 (fun v hv hu => hAway _ hv (hPhase.domain v hu))
    (fun v hv => (hUsed _ (hPar v hv)).1) (tab.pairShifts.map (s*·)) 0 (s*E) slots (by
      intro a ha
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
      exact ⟨mul_pos hs (tab.pairMagnitude b hb).1,
        mul_le_mul_of_nonneg_left (tab.pairMagnitude b hb).2 hs.le⟩)
    (List.Perm.of_eq hMap) hRoom
  have hNew (v) : v ∈ R.apply.used ↔ v ∈ Q.used ∨ v ∈ tab.matched := by
    rw [R.used_append,List.mem_append,hKeys.mem_iff]
  have hk := (RoundPiece.Keeps.refl Q).extend R
  refine ⟨R.apply,hk,⟨?_,?_,?_,?_,?_,hTransfer.balance hPhase.balanced (by rfl),?_⟩⟩
  · intro v hv
    obtain ⟨hu,he⟩ := hUsed v hv
    exact ⟨(hk v hu).1,(hk v hu).2.trans he⟩
  · intro v hv
    exact Finset.mem_union.mpr (((hNew v).mp hv).imp (hPhase.domain v) tab.matched_offHub)
  · intro v hv hn
    apply (hNew v).mpr
    by_cases h : v ∈ tab.matched
    · exact .inr h
    · exact .inl (hPhase.covers v (Finset.mem_sdiff.mpr ⟨hv,by simpa using h⟩) hn)
  · intro v hv hu
    exact ((hNew v).mp hu).elim (hPhase.untouched v hv)
      (fun h => (Finset.mem_sdiff.mp (hSaved hv)).2 (List.mem_toFinset.mpr h))
  · change (Q.temporary \ R.restore) ∪ R.newTemporary = _
    simp [hR,hN,hPhase.temporary]
  · intro a ha
    change |a| ≤ H+(slots:ℤ)+s*E
    rw [R.values_append,List.mem_append] at ha
    rcases ha with ha|ha
    · have := hPhase.bound a ha
      have : 0 ≤ s*E := mul_nonneg hs.le hE
      omega
    · obtain ⟨h₁,h₂⟩ := hBound a ha
      rw [abs_of_nonneg h₁]
      omega

end HarmoniousTrees.Compact.HubProfile.InitialOrdinaryTable
