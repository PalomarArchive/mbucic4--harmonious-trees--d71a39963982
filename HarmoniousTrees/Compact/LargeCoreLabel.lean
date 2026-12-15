module

public import HarmoniousTrees.RankedGraphStep

@[expose] public section

/-! Insert the positive vertex labelled `Q` into a core whose existing
labels are small relative to it. -/

namespace HarmoniousTrees.Compact

open RankedAffine

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet]

/-- The new row has value `Q` and the new colours are `Q` plus distinct
nonzero neighbour labels. They stay disjoint from every previous row or
colour. Edges at zero require no separate colour. -/
theorem insert_large_core_label {g q : V} {child : G.edgeSet → V} {used prescribed : Finset V}
    (current : RankedPartial g child prescribed used ∅) (hg : g ∈ used) (hQ : q ∉ used)
    (Q : ℤ) (hPositive : 0 < Q)
    (hSmall : ∀ v ∈ used, |10 * current.label v| ≤ Q)
    (hChild : ∀ e, child e ∈ e.val) :
    ∃ next : RankedPartial g child prescribed (insert q used) ∅,
      next.label q = Q ∧ ∀ v ∈ used, next.label v = current.label v := by
  classical
  let after := insert q used
  let value := Function.update current.label q Q
  let oldEdges := rankedEdges G g used
  let edges := rankedEdges G g after
  let oldKeys := keys used oldEdges
  let allKeys := keys after edges
  have hKeep (v : V) (hv : v ∈ used) : value v = current.label v :=
    Function.update_of_ne (fun he : v = q => hQ (he ▸ hv)) _ _
  have hLarge : value q = Q := Function.update_self ..
  have hAbsBounds (v : V) (hv : v ∈ used) : -Q ≤ 10 * current.label v ∧ 10 * current.label v ≤ Q :=
    abs_le.mp (hSmall v hv)
  have hFirst (v : V) (hv : v ∈ used) : Sum.inl v ∈ oldKeys := mem_key_left.mpr hv
  have hValueEq (e : G.edgeSet) (he : e ∈ oldEdges) : edgeSum value e.val = edgeSum current.label e.val := by
    obtain ⟨hl, hr, _, _⟩ := mem_rankedEdges.mp he
    rw [← pair_eq_out e, edgeSum_mk, edgeSum_mk, hKeep _ hl, hKeep _ hr]
  have hOldKey (k : V ⊕ G.edgeSet) (hk : k ∈ oldKeys) : keyValue value k = keyValue current.label k := by
    rcases k with v | e
    · exact hKeep _ (mem_key_left.mp hk)
    · exact hValueEq _ (mem_key_right.mp hk)
  have hOldSmall (k : V ⊕ G.edgeSet) (hk : k ∈ oldKeys) : 10 * keyValue value k ≤ 2 * Q := by
    rw [hOldKey k hk]
    rcases k with v | e
    · exact (hAbsBounds v (mem_key_left.mp hk)).2.trans (by omega)
    · have he := mem_key_right.mp hk
      obtain ⟨hl, hr, _, _⟩ := mem_rankedEdges.mp he
      have hL := (hAbsBounds _ hl).2
      have hR := (hAbsBounds _ hr).2
      change 10 * edgeSum current.label e.val ≤ 2 * Q
      rw [← pair_eq_out e, edgeSum_mk]
      omega
  have hNewEnds (e : G.edgeSet) (he : e ∈ edges) (heOld : e ∉ oldEdges) :
      ∃ v ∈ used, v ≠ g ∧ s(q, v) = e.val := by
    obtain ⟨hL, hR, hLg, hRg⟩ := mem_rankedEdges.mp he
    rcases Finset.mem_insert.mp hL with h | h
    · have hne : e.val.out.2 ≠ q := by
        intro hn
        have heq := (congrArg₂ (fun u v => s(u, v)) h.symm hn.symm).trans (pair_eq_out e)
        have hLoop : s(q, q) ∈ G.edgeSet := heq.symm ▸ e.property
        exact G.loopless.irrefl q hLoop
      have hv := (Finset.mem_insert.mp hR).resolve_left hne
      exact ⟨e.val.out.2, hv, hRg, by rw [← h, pair_eq_out]⟩
    · rcases Finset.mem_insert.mp hR with hr | hr
      · exact ⟨e.val.out.1, h, hLg, by rw [← hr, Sym2.eq_swap, pair_eq_out]⟩
      · exact (heOld (mem_rankedEdges.mpr ⟨h, hr, hLg, hRg⟩)).elim
  let arc (v : V) : Sym2 V := s(q, v)
  have hNewKey (k : V ⊕ G.edgeSet) (hk : k ∈ allKeys) (hn : k ∉ oldKeys) :
      ∃ v ∈ used, keyValue value k = Q + current.label v ∧
        (v = g ∧ k = Sum.inl q ∨ v ≠ g ∧ ∃ e : G.edgeSet, k = Sum.inr e ∧ e.val = arc v) := by
    rcases k with v | e
    · have hv : v ∈ after := mem_key_left.mp hk
      have hvOld : v ∉ used := fun h => hn (hFirst v h)
      have he := (Finset.mem_insert.mp hv).resolve_right hvOld
      subst v
      exact ⟨g, hg, by change value q = Q + current.label g; rw [hLarge, current.zero, add_zero],
        Or.inl ⟨rfl, rfl⟩⟩
    · have he := mem_key_right.mp hk
      obtain ⟨v, hv, hvg, hp⟩ := hNewEnds e he (fun h => hn (mem_key_right.mpr h))
      refine ⟨v, hv, ?_, Or.inr ⟨hvg, e, rfl, hp.symm⟩⟩
      change edgeSum value e.val = _
      rw [← hp, edgeSum_mk, hLarge, hKeep v hv]
  have hNewSmall (k : V ⊕ G.edgeSet) (hk : k ∈ allKeys) (hn : k ∉ oldKeys) : 2 * Q < 10 * keyValue value k := by
    obtain ⟨v, hv, he, _⟩ := hNewKey k hk hn
    have h := (hAbsBounds _ hv).1
    omega
  have hNewInj {k l : V ⊕ G.edgeSet} (hk : k ∈ allKeys) (hl : l ∈ allKeys)
      (hn : k ∉ oldKeys) (hm : l ∉ oldKeys) (he : keyValue value k = keyValue value l) : k = l := by
    obtain ⟨v, hv, hValueV, hK⟩ := hNewKey k hk hn
    obtain ⟨w, hw, hValueW, hL⟩ := hNewKey l hl hm
    have hEq : v = w := by
      have h : current.label v = current.label w := by omega
      exact Sum.inl.inj (current.distinct (hFirst v hv) (hFirst w hw) h)
    subst w
    rcases hK with ⟨hgV, rfl⟩ | ⟨hnV, e, rfl, hEdge⟩ <;>
      rcases hL with ⟨hgW, rfl⟩ | ⟨hnW, f, rfl, hOther⟩
    · rfl
    · exact (hnW hgV).elim
    · exact (hnV hgW).elim
    · exact congrArg Sum.inr (Subtype.ext (hEdge.trans hOther.symm))
  have hDistinct : Set.InjOn (keyValue value) (allKeys : Set (V ⊕ G.edgeSet)) := by
    intro k hk l hl he
    by_cases hkOld : k ∈ oldKeys <;> by_cases hlOld : l ∈ oldKeys
    · exact current.distinct hkOld hlOld (by simpa only [hOldKey k hkOld, hOldKey l hlOld] using he)
    · exact (not_lt_of_ge (hOldSmall k hkOld)) (he.symm ▸ hNewSmall l hl hlOld) |>.elim
    · exact (not_lt_of_ge (hOldSmall l hlOld)) (he ▸ hNewSmall k hk hkOld) |>.elim
    · exact hNewInj hk hl hkOld hlOld he
  refine ⟨⟨value, (hKeep _ hg).trans current.zero, hDistinct, by simp, ?_⟩, hLarge, hKeep⟩
  intro e he hPrescribed
  by_cases hOldEdge : e ∈ oldEdges
  · have hChildOld : child e ∈ used := by
      obtain ⟨ha, hb, _, _⟩ := mem_rankedEdges.mp hOldEdge
      have hEnd := Sym2.mem_iff.mp ((pair_eq_out e).symm ▸ hChild e)
      exact hEnd.elim (fun h => h.symm ▸ ha) (fun h => h.symm ▸ hb)
    rw [hValueEq e hOldEdge, hKeep _ hChildOld]
    exact current.edge_tests e hOldEdge hPrescribed
  · obtain ⟨v, hv, _, hp⟩ := hNewEnds e he hOldEdge
    have hEnds : child e = q ∨ child e = v := Sym2.mem_iff.mp (hp.symm ▸ hChild e)
    have hSum : edgeSum value e.val = Q + current.label v := by
      rw [← hp, edgeSum_mk, hLarge, hKeep v hv]
    have hB := (hAbsBounds v hv).1
    rw [hSum]
    rcases hEnds with h | h
    · rw [h, hLarge]
      omega
    · rw [h, hKeep v hv]
      omega

end HarmoniousTrees.Compact
