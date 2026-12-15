module

public import HarmoniousTrees.Compact.RankPartition
public import HarmoniousTrees.Compact.OrdinaryCore
public import HarmoniousTrees.Compact.WeightRank

@[expose] public section

/-! Rank the fixed vertices first and place the heavy opposite pairs.
Every other fixed vertex is a singleton. -/

namespace HarmoniousTrees.Compact

open RankedAffine GroupedRankPairs

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet]

private theorem cast_ranked_label {g : V} {child : G.edgeSet → V}
    {hubs used fixed : Finset V} (he : used = fixed)
    (R : RankedPartial g child hubs used ∅) :
    (he ▸ R : RankedPartial g child hubs fixed ∅).label = R.label := by
  subst fixed
  rfl

theorem exists_ordinary_fixed_labelling {g : V} {child : G.edgeSet → V}
    {hubs fixed heavy : Finset V} (hG : G.IsAcyclic) (hg : g ∈ hubs)
    (hHubs : hubs ⊆ fixed) (hHeavy : heavy ⊆ fixed)
    (hChild : ∀ e, child e ∈ e.val)
    (initial : RankedPartial g child hubs hubs ∅)
    (weight : V → ℕ) (hWeight : ∀ v, v ∉ heavy → weight v = 0) :
    let I := Fintype.card {v : V // v ∉ hubs}
    ∃ (r : {v : V // v ∉ hubs} ≃ Rank I)
      (part : CoreRankPartition G hubs ∅ (Finset.univ \ heavy) g I r)
      (R : RankedPartial g child hubs fixed ∅)
      (magnitude : part.grouped.pairs → ℤ),
      (∀ v ∈ hubs, R.label v = initial.label v) ∧
      (∀ v : {v : V // v ∉ hubs}, v.val ∈ fixed →
        R.label v.val = part.grouped.sign (r v) * magnitude (part.grouped.owner (r v))) ∧
      (∀ p : part.grouped.pairs, (∃ v : {v : V // v ∉ hubs}, v.val ∈ fixed ∧ part.grouped.owner (r v) = p) →
        1 ≤ magnitude p ∧ magnitude p ≤ (ordinaryMagnitudeBound hubs.card 0*p.val.1 : ℕ)) ∧
      (∀ v : {v : V // v ∉ hubs}, v.val ∈ fixed → (r v).val ≤ fixed.card) ∧
      (∀ v w : {v : V // v ∉ hubs}, (r v).val ≤ (r w).val → weight w.val ≤ weight v.val) := by
  classical
  intro I
  let priority (v : V) : ℕ := if v ∈ fixed then weight v+1 else 0
  obtain ⟨r,hRank⟩ := exists_nonhub_weight_rank hubs priority (I := I) rfl
  have hPrefix (v w : {v : V // v ∉ hubs}) (h : (r v).val ≤ (r w).val)
      (hw : w.val ∈ fixed) : v.val ∈ fixed := by
    have hh := hRank v w h
    by_contra hv
    simp [priority,hw,hv] at hh
  have hBound (v : {v : V // v ∉ hubs}) (hv : v.val ∈ fixed) : (r v).val ≤ fixed.card := by
    let into (i : Fin (r v).val) : fixed := by
      let j : Rank I := ⟨i.val+1,Finset.mem_Icc.mpr ⟨by omega, by
        have h := (Finset.mem_Icc.mp (r v).property).2
        have hi := i.isLt
        omega⟩⟩
      exact ⟨(r.symm j).val,hPrefix (r.symm j) v (by simp [j]) hv⟩
    have hInj : Function.Injective into := by
      intro i j he
      have hV := congrArg Subtype.val he
      have hRankEq := r.symm.injective (Subtype.ext hV)
      have hNat : i.val+1 = j.val+1 := congrArg Subtype.val hRankEq
      exact Fin.ext (Nat.succ.inj hNat)
    simpa using Fintype.card_le_of_injective into hInj
  have hAntitone (v w : {v : V // v ∉ hubs}) (h : (r v).val ≤ (r w).val) : weight w.val ≤ weight v.val := by
    by_cases hw : w.val ∈ fixed
    · have hv := hPrefix v w h hw
      simpa [priority,hv,hw] using hRank v w h
    · have hN : w.val ∉ heavy := fun hh => hw (hHeavy hh)
      simp [hWeight w.val hN]
  obtain ⟨K⟩ := exists_core_rank_partition (hubs := hubs) (providers := (∅ : Finset V))
    (forced := Finset.univ \ heavy) (q := g) hG r (by simp)
  let group := reservoirGroup K.grouped hubs r
  let active := Finset.univ.filter (fun p : K.grouped.pairs =>
    ∃ v : {v : V // v ∉ hubs}, v.val ∈ fixed ∧ K.grouped.owner (r v) = p)
  have hActive (u : {v : V // v ∉ hubs}) : K.grouped.owner (r u) ∈ active ↔ u.val ∈ fixed := by
    constructor
    · intro hu
      obtain ⟨v,hV,he⟩ := (Finset.mem_filter.mp hu).2
      by_cases hv : v.val ∈ heavy
      · have hgSrc : (r v).val ∉ K.exceptions := by
          rw [K.forcedSingles]
          have hNe : v.val ≠ g := fun h => v.property (h.symm ▸ hg)
          simp [hv,hNe]
        let p := K.grouped.owner (r v)
        have hs := (K.grouped.source p.val).mp p.property
        have hx (x : {v : V // v ∉ hubs}) (hOwner : K.grouped.owner (r x) = p) :
            ∀ t, p.val ∈ (K.grouped.classPairs t).pairs → (r x).val ∈ K.classes t := by
          intro t ht
          rcases (K.grouped.owner_eq_iff (r x) p).mp hOwner with h|h
          · exact h ▸ (K.grouped.classPairs t).first_mem p.val ht
          · have h₂ := (K.grouped.classPairs t).second_mem p.val ht
            have hn : p.val.2 ≠ I + 1 := by
              have he := (Finset.mem_Icc.mp (r x).property).2
              omega
            exact h ▸ h₂.resolve_right hn
        rcases hs with ⟨t,ht⟩|⟨hs,hTail⟩
        · have huClass := hx u he.symm t ht
          apply hHeavy
          by_contra hu
          have huEx : (r u).val ∈ K.exceptions := (K.forcedSingles u).mpr
            ⟨by simp,Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hu⟩)⟩
          exact Finset.disjoint_left.mp (K.exceptDisjoint t) huEx huClass
        · have he' := K.grouped.owner_contains (r v)
          change p.val.1 = (r v).val ∨ p.val.2 = (r v).val at he'
          have hVRank := (Finset.mem_Icc.mp (r v).property).2
          have hNe : p.val.2 ≠ (r v).val := by omega
          exact (hgSrc ((he'.resolve_right hNe).symm ▸ hs)).elim
      · have hEx : (r v).val ∈ K.exceptions := (K.forcedSingles v).mpr
          ⟨by simp,Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hv⟩)⟩
        have hOwner := (K.owner_first_eq_exception (r v) (r v) hEx).mpr rfl
        have he' := (K.owner_first_eq_exception (r u) (r v) hEx).mp
          ((congrArg (fun p : K.grouped.pairs => p.val.1) he).symm.trans hOwner)
        have hvEq := congrArg Subtype.val (r.injective he')
        exact hvEq.symm ▸ hV
    · intro hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,u,hu,rfl⟩
  let Iact := active.image (Sum.inl : K.grouped.pairs → K.grouped.pairs ⊕ hubs)
  have hUsed : vertexBatches group Iact hubs = fixed := by
    ext v
    by_cases hv : v ∈ hubs
    · simp [vertexBatches,hv,hHubs hv]
    · have hGroup : group v = Sum.inl (K.grouped.owner (r ⟨v,hv⟩)) := by
        simp [group,reservoirGroup,hv]
      have hImage : ∀ p : K.grouped.pairs, Sum.inl p ∈ Iact ↔ p ∈ active := by
        intro p
        constructor
        · intro h
          obtain ⟨q,hq,he⟩ := Finset.mem_image.mp h
          exact Sum.inl.inj he ▸ hq
        · exact Finset.mem_image_of_mem _
      simp [vertexBatches,hv,hGroup,hImage,hActive]
  obtain ⟨R,mag,hKeep,hMag,hLabels⟩ :=
    exists_ordinary_core_labels hG hg hChild initial K.grouped r r.injective K.independent active
  let old : RankedPartial g child hubs fixed ∅ := hUsed ▸ R
  have hOld : old.label = R.label := cast_ranked_label hUsed R
  refine ⟨r,K,old,mag,?_,?_,?_,hBound,hAntitone⟩
  · intro v hv
    rw [hOld]
    exact hKeep v hv
  · intro v hv
    rw [hOld,hLabels v ((hActive v).mpr hv),reservoirSign,dite_eq_right v.property]
  · intro p hp
    exact hMag p (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩)

end HarmoniousTrees.Compact
