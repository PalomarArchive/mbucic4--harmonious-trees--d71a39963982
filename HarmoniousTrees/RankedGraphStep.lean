module

public import HarmoniousTrees.RankedBatch

@[expose] public section

/-! Extend a partial ranked labelling by a singleton or nonadjacent pair
in the original forest. -/

namespace HarmoniousTrees.RankedAffine

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet]

noncomputable def rankedEdges (G : SimpleGraph V) [Fintype G.edgeSet] (g : V)
    (used : Finset V) : Finset G.edgeSet := by
  classical
  exact Finset.univ.filter (fun e => e.val.out.1 ∈ used ∧ e.val.out.2 ∈ used ∧
    e.val.out.1 ≠ g ∧ e.val.out.2 ≠ g)

@[simp] theorem mem_rankedEdges {g : V} {used : Finset V} {e : G.edgeSet} :
    e ∈ rankedEdges G g used ↔ e.val.out.1 ∈ used ∧ e.val.out.2 ∈ used ∧
      e.val.out.1 ≠ g ∧ e.val.out.2 ≠ g := by
  classical
  simp [rankedEdges]

def keys (vertices : Finset V) (edges : Finset G.edgeSet) : Finset (V ⊕ G.edgeSet) :=
  vertices.disjSum edges

def keyValue (label : V → ℤ) : V ⊕ G.edgeSet → ℤ :=
  Sum.elim label (fun e => edgeSum label e.val)

structure RankedPartial (g : V) (child : G.edgeSet → V) (prescribed used : Finset V)
    (forbidden : Finset ℤ) where
  label : V → ℤ
  zero : label g = 0
  distinct : Set.InjOn (keyValue label) (keys used (rankedEdges G g used) : Set (V ⊕ G.edgeSet))
  avoids : ∀ a ∈ keys used (rankedEdges G g used),
    a ∉ keys prescribed (rankedEdges G g prescribed) → keyValue label a ∉ forbidden
  edge_tests : ∀ e ∈ rankedEdges G g used, e ∉ rankedEdges G g prescribed →
    label (child e) + edgeSum label e.val ≠ 0 ∧
      label (child e) + 2 * edgeSum label e.val ≠ 0

/-- The initial forest imposes only distinct labels and colours on the
prescribed vertices. Extra tests are checked as new edges are exposed. -/
def RankedPartial.prescribe (g : V) (child : G.edgeSet → V) (prescribed : Finset V)
    (forbidden : Finset ℤ) (label : V → ℤ) (hZero : label g = 0)
    (hDistinct : Set.InjOn (keyValue label) (keys prescribed (rankedEdges G g prescribed) : Set (V ⊕ G.edgeSet))) :
    RankedPartial g child prescribed prescribed forbidden :=
  ⟨label, hZero, hDistinct, fun _ h hn => (hn h).elim, fun _ h hn => (hn h).elim⟩

omit [DecidableEq V] [Fintype G.edgeSet] in
theorem mem_key_left {vertices : Finset V} {edges : Finset G.edgeSet} {v : V} :
    Sum.inl v ∈ keys vertices edges ↔ v ∈ vertices := by simp [keys]

omit [DecidableEq V] [Fintype G.edgeSet] in
theorem mem_key_right {vertices : Finset V} {edges : Finset G.edgeSet} {e : G.edgeSet} :
    Sum.inr e ∈ keys vertices edges ↔ e ∈ edges := by simp [keys]

omit [DecidableEq V] [Fintype G.edgeSet] in
theorem pair_eq_out (e : G.edgeSet) :
    s(e.val.out.1, e.val.out.2) = e.val := Sym2.mk_fst_out_snd_out _

/-- Add one independent group in the graph. All edges and prohibited
expressions exposed by the addition stay distinct and avoid the old values. -/
theorem RankedPartial.add_group {g : V} {child : G.edgeSet → V} {used prescribed : Finset V}
    {forbidden : Finset ℤ} (current : RankedPartial g child prescribed used forbidden)
    (hg : g ∈ used) (hChild : ∀ e, child e ∈ e.val)
    (new : Finset V) (hDisj : Disjoint used new)
    (hIndep : ∀ v ∈ new, ∀ w ∈ new, ¬G.Adj v w)
    (sign : V → ℤ) (hSign : ∀ v ∈ new, sign v = 1 ∨ sign v = -1)
    (hSignInj : Set.InjOn sign (new : Set V))
    (A : ℤ) {i N B D F : ℕ} (hi : 0 < i)
    (hN : new.card + (rankedEdges G g (used ∪ new) \ rankedEdges G g used).card ≤ N)
    (hBlocked : used.card + (rankedEdges G g used).card + forbidden.card ≤ B * i + D)
    (hF : 2 * (rankedEdges G g (used ∪ new) \ rankedEdges G g used).card ≤ F) :
    ∃ (a : ℤ) (next : RankedPartial g child prescribed (used ∪ new) forbidden),
      a ∈ Set.Icc A (A + ((N * N + N * (B + D) + F) * i : ℕ)) ∧
      (∀ v ∈ used, next.label v = current.label v) ∧ (∀ v ∈ new, next.label v = sign v * a) := by
  classical
  let oldEdges := rankedEdges G g used
  let afterEdges := rankedEdges G g (used ∪ new)
  let newEdges := afterEdges \ oldEdges
  let priorKeys := keys used oldEdges
  let addedKeys := keys new newEdges
  let blocked := priorKeys.image (keyValue current.label) ∪ forbidden
  let first (e : G.edgeSet) := e.val.out.1
  let second (e : G.edgeSet) := e.val.out.2
  let freshEnd (e : G.edgeSet) := if first e ∈ new then first e else second e
  let oldEnd (e : G.edgeSet) := if first e ∈ new then second e else first e
  have hEndpoints (e : G.edgeSet) (he : e ∈ newEdges) :
      freshEnd e ∈ new ∧ oldEnd e ∈ used ∧ oldEnd e ≠ g ∧
        s(freshEnd e, oldEnd e) = e.val := by
    obtain ⟨hAfter, hOld⟩ := Finset.mem_sdiff.mp he
    obtain ⟨h₁, h₂, hg₁, hg₂⟩ := mem_rankedEdges.mp hAfter
    change first e ∈ used ∪ new at h₁
    change second e ∈ used ∪ new at h₂
    by_cases hFirst : first e ∈ new
    · have hSecond : second e ∉ new := by
        intro h
        apply hIndep _ hFirst _ h
        change s(e.val.out.1, e.val.out.2) ∈ G.edgeSet
        rw [pair_eq_out]
        exact e.property
      have hSecond' := (Finset.mem_union.mp h₂).resolve_right hSecond
      simpa only [freshEnd, oldEnd, ite_eq_left hFirst] using ⟨hFirst, hSecond', hg₂, pair_eq_out e⟩
    · have hFirst' := (Finset.mem_union.mp h₁).resolve_right hFirst
      have hSecond : second e ∈ new := by
        refine (Finset.mem_union.mp h₂).resolve_left ?_
        intro h
        exact hOld (mem_rankedEdges.mpr ⟨hFirst', h, hg₁, hg₂⟩)
      simpa only [freshEnd, oldEnd, ite_eq_right hFirst] using
        ⟨hSecond, hFirst', hg₁, (Sym2.eq_swap : s(second e, first e) = s(first e, second e)).trans (pair_eq_out e)⟩
  have hOldInjective : Set.InjOn current.label (used : Set V) := by
    intro u hu v hv h
    exact Sum.inl.inj (current.distinct (mem_key_left.mpr hu) (mem_key_left.mpr hv) h)
  have hOldNonzero (e : G.edgeSet) (he : e ∈ newEdges) :
      current.label (oldEnd e) ≠ 0 := by
    intro hz
    exact (hEndpoints e he).2.2.1
      (hOldInjective (hEndpoints e he).2.1 hg (hz.trans current.zero.symm))
  have hEndsInj (e : G.edgeSet) (he : e ∈ newEdges) (f : G.edgeSet) (hf : f ∈ newEdges)
      (hfresh : freshEnd e = freshEnd f) (hold : current.label (oldEnd e) = current.label (oldEnd f)) :
      e = f := by
    have hOld := hOldInjective (hEndpoints e he).2.1 (hEndpoints f hf).2.1 hold
    apply Subtype.ext
    rw [← (hEndpoints e he).2.2.2, ← (hEndpoints f hf).2.2.2, hfresh, hOld]
  have hBlocked' : blocked.card ≤ B * i + D := by
    have hImg : (priorKeys.image (keyValue current.label)).card ≤ used.card + oldEdges.card := by
      simpa only [priorKeys, keys, Finset.card_disjSum] using
        (Finset.card_image_le (f := keyValue current.label) (s := priorKeys))
    exact (Finset.card_union_le _ _).trans ((Nat.add_le_add_right hImg _).trans hBlocked)
  let isFreshChild (e : G.edgeSet) := decide (child e = freshEnd e)
  obtain ⟨a, ha, hRows, hColours, hCross, hAvoidRow, hAvoidColour⟩ :=
    exists_group_magnitude A new newEdges blocked freshEnd oldEnd isFreshChild sign current.label
      (fun e he => (hEndpoints e he).1) hSign hSignInj hOldNonzero hEndsInj hi hN hBlocked' hF
  let lab (v : V) := if v ∈ new then sign v * a else current.label v
  have hKeep (v : V) (hv : v ∈ used) : lab v = current.label v :=
    ite_eq_right (fun hn => Finset.disjoint_left.mp hDisj hv hn)
  have hAdd (v : V) (hv : v ∈ new) : lab v = sign v * a := ite_eq_left hv
  have hOldColour (e : G.edgeSet) (he : e ∈ oldEdges) : edgeSum lab e.val = edgeSum current.label e.val := by
    obtain ⟨h₁, h₂, _, _⟩ := mem_rankedEdges.mp he
    rw [← pair_eq_out e, edgeSum_mk, edgeSum_mk, hKeep _ h₁, hKeep _ h₂]
  have hNewColour (e : G.edgeSet) (he : e ∈ newEdges) :
      edgeSum lab e.val = sign (freshEnd e) * a + current.label (oldEnd e) := by
    obtain ⟨hf, ho, _, heq⟩ := hEndpoints e he
    rw [← heq, edgeSum_mk, hAdd _ hf, hKeep _ ho]
  have hOldValue (k : V ⊕ G.edgeSet) (hk : k ∈ priorKeys) :
      keyValue lab k = keyValue current.label k := by
    rcases k with v | e
    · exact hKeep _ (mem_key_left.mp hk)
    · exact hOldColour _ (mem_key_right.mp hk)
  have hNewInj : Set.InjOn (keyValue lab) (addedKeys : Set (V ⊕ G.edgeSet)) := by
    rintro (v | e) hv (w | f) hw h
    · exact congrArg Sum.inl (hRows (mem_key_left.mp hv) (mem_key_left.mp hw) (by
        simpa only [keyValue, Sum.elim_inl, hAdd _ (mem_key_left.mp hv), hAdd _ (mem_key_left.mp hw)] using h))
    · exact (hCross _ (mem_key_left.mp hv) _ (mem_key_right.mp hw) (by
        simpa only [keyValue, Sum.elim_inl, Sum.elim_inr, hAdd _ (mem_key_left.mp hv),
          hNewColour _ (mem_key_right.mp hw)] using h)).elim
    · exact (hCross _ (mem_key_left.mp hw) _ (mem_key_right.mp hv) (by
        simpa only [keyValue, Sum.elim_inl, Sum.elim_inr, hAdd _ (mem_key_left.mp hw),
          hNewColour _ (mem_key_right.mp hv)] using h.symm)).elim
    · exact congrArg Sum.inr (hColours (mem_key_right.mp hv) (mem_key_right.mp hw) (by
        simpa only [keyValue, Sum.elim_inr, hNewColour _ (mem_key_right.mp hv),
          hNewColour _ (mem_key_right.mp hw)] using h))
  have hNewAvoid (k : V ⊕ G.edgeSet) (hk : k ∈ addedKeys) : keyValue lab k ∉ blocked := by
    rcases k with v | e
    · change lab v ∉ blocked
      rw [hAdd _ (mem_key_left.mp hk)]
      exact hAvoidRow _ (mem_key_left.mp hk)
    · change edgeSum lab e.val ∉ blocked
      rw [hNewColour _ (mem_key_right.mp hk)]
      exact (hAvoidColour _ (mem_key_right.mp hk)).1
  have hSplit (k : V ⊕ G.edgeSet) (hk : k ∈ keys (used ∪ new) afterEdges) :
      k ∈ priorKeys ∨ k ∈ addedKeys := by
    rcases k with v | e
    · exact (Finset.mem_union.mp (mem_key_left.mp hk)).imp mem_key_left.mpr mem_key_left.mpr
    · by_cases he : e ∈ oldEdges
      · exact Or.inl (mem_key_right.mpr he)
      · exact Or.inr (mem_key_right.mpr (Finset.mem_sdiff.mpr ⟨mem_key_right.mp hk, he⟩))
  have hPriorBlocked (k : V ⊕ G.edgeSet) (hk : k ∈ priorKeys) : keyValue lab k ∈ blocked := by
    rw [hOldValue k hk]
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_image_of_mem _ hk))
  have hChildNew (e : G.edgeSet) (he : e ∈ newEdges) : lab (child e) =
      if isFreshChild e then sign (freshEnd e) * a else current.label (oldEnd e) := by
    have hc : child e = freshEnd e ∨ child e = oldEnd e := by
      exact Sym2.mem_iff.mp ((hEndpoints e he).2.2.2.symm ▸ hChild e)
    by_cases h : child e = freshEnd e
    · rw [show isFreshChild e = true by simp [isFreshChild, h], h]
      exact hAdd _ (hEndpoints e he).1
    · rw [show isFreshChild e = false by simp [isFreshChild, h], hc.resolve_left h]
      exact hKeep _ (hEndpoints e he).2.1
  have hChildOld (e : G.edgeSet) (he : e ∈ oldEdges) : lab (child e) = current.label (child e) := by
    obtain ⟨h₁, h₂, _, _⟩ := mem_rankedEdges.mp he
    have hc : child e = first e ∨ child e = second e :=
      Sym2.mem_iff.mp ((pair_eq_out e).symm ▸ hChild e)
    exact hKeep _ (hc.elim (fun h => h.symm ▸ h₁) (fun h => h.symm ▸ h₂))
  refine ⟨a, ⟨lab, (hKeep _ hg).trans current.zero, ?_, ?_, ?_⟩, ha, hKeep, hAdd⟩
  · intro k hk l hl h
    rcases hSplit k hk with ho | hn <;> rcases hSplit l hl with ho' | hn'
    · exact current.distinct ho ho' (by simpa only [hOldValue _ ho, hOldValue _ ho'] using h)
    · exact (hNewAvoid l hn' (h ▸ hPriorBlocked k ho)).elim
    · exact (hNewAvoid k hn (h.symm ▸ hPriorBlocked l ho')).elim
    · exact hNewInj hn hn' h
  · intro k hk hp
    rcases hSplit k hk with ho | hn
    · rw [hOldValue k ho]
      exact current.avoids k ho hp
    · exact fun hf => hNewAvoid k hn (Finset.mem_union.mpr (Or.inr hf))
  · intro e he hNotPrescribed
    by_cases ho : e ∈ oldEdges
    · rw [hChildOld _ ho, hOldColour _ ho]
      exact current.edge_tests _ ho hNotPrescribed
    · have hn : e ∈ newEdges := Finset.mem_sdiff.mpr ⟨he, ho⟩
      rw [hChildNew _ hn, hNewColour _ hn]
      exact (hAvoidColour _ hn).2

end HarmoniousTrees.RankedAffine
