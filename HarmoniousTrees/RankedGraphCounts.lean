module

public import HarmoniousTrees.RankedGraphSchedule
public import HarmoniousTrees.RankedForestOrder

@[expose] public section

/-! Bound the old and new edge costs in a ranked forest labelling. -/

namespace HarmoniousTrees.RankedAffine

variable {V W : Type*} [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} [Fintype G.edgeSet]

theorem card_rankedEdges_le (hG : G.IsAcyclic) (g : V) (used : Finset V) :
    (rankedEdges G g used).card ≤ used.card := by
  classical
  by_cases hUsed : used.Nonempty
  · let vertices : Set V := used
    let _ : Nonempty vertices := ⟨⟨hUsed.choose, hUsed.choose_spec⟩⟩
    let asEdge (e : rankedEdges G g used) : (G.induce vertices).edgeSet :=
      let ends := mem_rankedEdges.mp e.property
      ⟨s((⟨e.val.val.out.1, ends.1⟩ : vertices), (⟨e.val.val.out.2, ends.2.1⟩ : vertices)),
        show s(e.val.val.out.1, e.val.val.out.2) ∈ G.edgeSet by rw [pair_eq_out]; exact e.val.property⟩
    have hInj : Function.Injective asEdge := by
      intro e f he
      apply Subtype.ext
      apply Subtype.ext
      have hm := congrArg (fun z : (G.induce vertices).edgeSet => z.val.map Subtype.val) he
      simpa only [asEdge, Sym2.map_mk, pair_eq_out] using hm
    have hBound := Nat.card_le_card_of_injective asEdge hInj
    have hForest := (hG.induce vertices).ncard_edgeSet_add_one_le_card
    change Nat.card (G.induce vertices).edgeSet + 1 ≤ Nat.card vertices at hForest
    have hSites : Nat.card vertices = used.card := Set.ncard_coe_finset used
    have hEdges : Nat.card (rankedEdges G g used) = (rankedEdges G g used).card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    omega
  · have he : used = ∅ := Finset.not_nonempty_iff_eq_empty.mp hUsed
    have hEmpty : rankedEdges G g used = ∅ := by
      ext e
      simp [he]
    simp [hEmpty]

theorem stageVertices_card_le (prescribed : Finset V) (group : ℕ → Finset V) {k : ℕ}
    (hGroup : ∀ j < k, (group j).card ≤ 2) :
    ∀ j ≤ k, (stageVertices prescribed group j).card ≤ prescribed.card + 2 * j := by
  intro j
  induction j with
  | zero => simp [stageVertices]
  | succ j ih =>
    intro hj
    have hCard := Finset.card_union_le (stageVertices prescribed group j) (group j)
    have hPrev := ih (by omega : j ≤ k)
    have hNew := hGroup j (by omega : j < k)
    change (stageVertices prescribed group (j + 1)).card ≤ _ at hCard
    omega

open RankedForest in
/-- Every newly visible edge either joins the group to a prescribed vertex
or is counted in the backward degree of the current group. -/
theorem card_new_rankedEdges_le (g : V) (old new prescribed : Finset V) (group : V → W)
    (eligible : Finset W) (w : W) (hPres : prescribed ⊆ old) (hDisj : Disjoint old new)
    (hFresh : ∀ v ∈ new, group v = w)
    (hLoc : ∀ v ∈ old ∪ new, v ∉ prescribed → group v ∈ eligible)
    (hDegree : RankedOrder.degree (leftGroup (G := G) group) (rightGroup (G := G) group) eligible w ≤ 8) :
    (rankedEdges G g (old ∪ new) \ rankedEdges G g old).card ≤ 8 + new.card * prescribed.card := by
  classical
  let delta := rankedEdges G g (old ∪ new) \ rankedEdges G g old
  let l (e : G.edgeSet) := e.val.out.1
  let r (e : G.edgeSet) := e.val.out.2
  let atPrescribed (e : G.edgeSet) := l e ∈ prescribed ∨ r e ∈ prescribed
  let toPrescribed := delta.filter atPrescribed
  let toFree := delta.filter (fun e => ¬atPrescribed e)
  have hNew (e : G.edgeSet) (he : e ∈ delta) : l e ∈ new ∨ r e ∈ new := by
    obtain ⟨h₁, h₂⟩ := Finset.mem_sdiff.mp he
    obtain ⟨hl, hr, hlg, hrg⟩ := mem_rankedEdges.mp h₁
    by_contra! h
    exact h₂ (mem_rankedEdges.mpr
      ⟨(Finset.mem_union.mp hl).resolve_right h.1, (Finset.mem_union.mp hr).resolve_right h.2, hlg, hrg⟩)
  let endpoints (e : G.edgeSet) : V × V :=
    if l e ∈ prescribed then (r e, l e) else (l e, r e)
  have hPresBound : toPrescribed.card ≤ new.card * prescribed.card := by
    rw [← Finset.card_product]
    apply Finset.card_le_card_of_injOn endpoints
    · intro e he
      obtain ⟨heDelta, hePres⟩ := Finset.mem_filter.mp he
      by_cases hl : l e ∈ prescribed
      · have hn : r e ∈ new := (hNew e heDelta).resolve_left
          (fun h => Finset.disjoint_left.mp hDisj (hPres hl) h)
        exact Finset.mem_product.mpr (by simpa only [endpoints, ite_eq_left hl] using ⟨hn, hl⟩)
      · have hr := hePres.resolve_left hl
        have hn : l e ∈ new := (hNew e heDelta).resolve_right
          (fun h => Finset.disjoint_left.mp hDisj (hPres hr) h)
        exact Finset.mem_product.mpr (by simpa only [endpoints, ite_eq_right hl] using ⟨hn, hr⟩)
    · intro e he f hf heq
      have hp (u : G.edgeSet) : s((endpoints u).1, (endpoints u).2) = u.val := by
        by_cases hu : l u ∈ prescribed
        · simpa only [endpoints, ite_eq_left hu] using Sym2.eq_swap.trans (pair_eq_out u)
        · simpa only [endpoints, ite_eq_right hu] using pair_eq_out u
      exact Subtype.ext ((hp e).symm.trans (heq ▸ hp f))
  have hFreeBound : toFree.card ≤ 8 := by
    apply LE.le.trans _ hDegree
    unfold RankedOrder.degree
    apply Finset.card_le_card
    intro e he
    obtain ⟨heDelta, hNoPres⟩ := Finset.mem_filter.mp he
    obtain ⟨hl, hr, _, _⟩ := mem_rankedEdges.mp (Finset.mem_sdiff.mp heDelta).1
    have hL : leftGroup group e ∈ eligible := hLoc _ hl (fun h => hNoPres (Or.inl h))
    have hR : rightGroup group e ∈ eligible := hLoc _ hr (fun h => hNoPres (Or.inr h))
    have hAt : leftGroup group e = w ∨ rightGroup group e = w :=
      (hNew e heDelta).imp (hFresh _) (hFresh _)
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL, hR⟩, hAt⟩
  have he : toPrescribed.card + toFree.card = delta.card :=
    Finset.card_filter_add_card_filter_not atPrescribed
  change delta.card ≤ _
  omega

end HarmoniousTrees.RankedAffine
