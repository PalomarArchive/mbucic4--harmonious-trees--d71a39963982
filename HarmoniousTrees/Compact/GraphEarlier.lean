module

public import HarmoniousTrees.Compact.EarlierLayout
public import HarmoniousTrees.Compact.ReservoirSetup
public import HarmoniousTrees.Compact.CoreInventory

@[expose] public section

/-! Verify the common affine site table for the actual core, the corrected
return endpoints, and all physical auxiliary walk sites. -/

namespace HarmoniousTrees.Compact.ReservoirCoreSetup

open GroupedRankPairs RankedAffine

variable {V Batch : Type*} [Fintype V] [DecidableEq V] [DecidableEq Batch]
variable {G : SimpleGraph V} [Fintype G.edgeSet] [DecidableRel G.Adj] {g : V}
variable {O : RootedOrientation G g} {hTree : G.IsTree}
variable {hubs candidates : Finset V} {hubLabel : V → ℤ} {Q : ℤ} {I B : ℕ}
variable {rank : {v : V // v ∉ hubs} ≃ Rank I}
variable (core : ReservoirCoreSetup O hTree hubs candidates hubLabel Q I B rank)

noncomputable abbrev CoreSites (G : SimpleGraph V) [Fintype G.edgeSet] (g : V) := keys Finset.univ (rankedEdges G g Finset.univ)

noncomputable abbrev EarlierKey (exceptional doubled : Finset {v : V // v ≠ g}) (walk : List ℤ) :=
  (CoreSites G g) ⊕ ExtraSite exceptional doubled (Fin walk.length)

def restrictedProviderTags (doubled : Finset {v : V // v ≠ g}) (tag : ProviderTags V Batch) :
    ProviderTags doubled Batch where
  batch v := tag.batch v.val.val
  sign v := tag.sign v.val.val
  shifted v := tag.shifted v.val.val

noncomputable def graphEarlier (exceptional doubled : Finset {v : V // v ≠ g}) (walk : List ℤ)
    (tag : ProviderTags V Batch) : EarlierKey (G := G) exceptional doubled walk → EarlierSite Batch :=
  Sum.elim (fun k => coreEarlierSite core.providers tag core.fixed.label k.val)
    (extraEarlierForm Q (fun v : exceptional => core.fixed.label v.val.val)
      (restrictedProviderTags doubled tag) (fun v : doubled => core.fixed.label (O.parent v.val)) (fun i => walk[i.val]))

theorem graphEarlier_core_eval [Fintype Batch] (hg : g ∈ hubs)
    (exceptional doubled : Finset {v : V // v ≠ g}) (walk : List ℤ) (tag : ProviderTags V Batch)
    (digit values : Batch → ℤ) (k : CoreSites G g) :
    ((core.graphEarlier exceptional doubled walk tag (.inl k)).form digit).eval values =
      keyValue (coreLabel core.providers tag core.fixed.label digit values) k.val := by
  classical
  let used : Finset V := Finset.univ \ core.providers
  have hRoot : g ∈ used := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hp => Finset.disjoint_left.mp core.hubsDisjoint hg hp⟩
  have hIndependent (v) (hv : v ∈ core.providers) (w) (hw : w ∈ core.providers) : ¬G.Adj v w :=
    core.independent _ (Finset.mem_insert_of_mem hv) _ (Finset.mem_insert_of_mem hw)
  have hAll : used ∪ core.providers = Finset.univ := Finset.sdiff_union_of_subset (Finset.subset_univ _)
  exact coreEarlierSite_eval core.fixed hRoot Finset.sdiff_disjoint hIndependent tag digit values k.val (hAll.symm ▸ k.property)

theorem graphEarlier_valid_injective (hg : g ∈ hubs) (hQ : 0 < Q)
    (exceptional doubled : Finset {v : V // v ≠ g}) (walk : List ℤ)
    (tag : ProviderTags V Batch) (hTag : Set.InjOn tag.signature (core.providers : Set V))
    (hSign : ∀ v ∈ core.providers, tag.sign v = 1 ∨ tag.sign v = -1)
    (hException : ∀ v ∈ exceptional, v.val ∈ exceptionalParents Finset.univ core.providers O.totalParent B (I / B))
    (hDoubled : ∀ v ∈ doubled, v.val ∈ core.providers ∧ O.parent v ≠ g)
    (hWalk : walk.Nodup) (hWalkSize : ∀ x ∈ walk, x ≤ -2 * Q ∨ x = -Q) :
    Function.Injective (core.graphEarlier exceptional doubled walk tag) ∧
      ∀ k, (core.graphEarlier exceptional doubled walk tag k).valid Q := by
  classical
  let used : Finset V := Finset.univ \ core.providers
  have hUsed (v : V) (hv : v ∉ core.providers) : v ∈ used := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩
  have hOld (v : V) (hv : v ∈ used) : v ∉ core.providers := (Finset.mem_sdiff.mp hv).2
  have hRoot : g ∈ used := hUsed g (fun hp => Finset.disjoint_left.mp core.hubsDisjoint hg hp)
  have hDisj : Disjoint used core.providers := Finset.sdiff_disjoint
  have hInd (u) (hu : u ∈ core.providers) (v) (hv : v ∈ core.providers) : ¬G.Adj u v :=
    core.independent u (Finset.mem_insert_of_mem hu) v (Finset.mem_insert_of_mem hv)
  have hAll : used ∪ core.providers = Finset.univ := Finset.sdiff_union_of_subset (Finset.subset_univ _)
  have hSmall (v : V) (hv : v ∈ used) (hne : v ≠ core.high) : |10 * core.fixed.label v| ≤ Q :=
    core.fixedSmall v (hOld v hv) hne
  have hNeighbour (v) (hv : v ∈ core.providers) (w) (hw : w ∈ used) (h : G.Adj v w) : |10 * core.fixed.label w| ≤ Q := by
    apply hSmall w hw
    intro he
    exact core.independent v (Finset.mem_insert_of_mem hv) core.high (Finset.mem_insert_self _ _) (he ▸ h)
  let old (k : CoreSites G g) := coreEarlierSite core.providers tag core.fixed.label k.val
  have hk (k : CoreSites G g) : k.val ∈ keys (used ∪ core.providers) (rankedEdges G g (used ∪ core.providers)) :=
    hAll.symm ▸ k.property
  have hOldInjective : Function.Injective old := fun a b he => Subtype.ext
    (coreEarlierSite_injective core.fixed hRoot hDisj hInd tag hTag (hk a) (hk b) he)
  have hOldValid (k : CoreSites G g) : (old k).valid Q :=
    coreEarlierSite_valid core.fixed hRoot hDisj hInd tag Q hQ.le hSign hNeighbour k.val (hk k)
  have hOldConstant (k : CoreSites G g) (z : ℤ) (he : old k = .constant z) : -2 * Q ≤ 10 * z :=
    coreEarlierSite_constant_lower core.fixed hRoot hDisj hInd tag hQ core.highValue hSmall k.val (hk k) z he
  have hOldProvider (k : CoreSites G g) b s t n (he : old k = .provider b s t n) : s = 1 ∨ s = -1 :=
    coreEarlierSite_provider_unit core.fixed hRoot hDisj hInd tag hSign k.val (hk k) b s t n he
  have hLabelInj : Set.InjOn core.fixed.label (used : Set V) := fun u hu v hv h =>
    Sum.inl.inj (core.fixed.distinct (mem_key_left.mpr hu) (mem_key_left.mpr hv) h)
  have hNonzero (v : V) (hv : v ∈ used) (hne : v ≠ g) : core.fixed.label v ≠ 0 :=
    fun he => hne (hLabelInj hv hRoot (he.trans core.fixed.zero.symm))
  have hExcUsed (v : exceptional) : v.val.val ∈ used := hUsed _ (fun hp =>
    Finset.disjoint_left.mp (core.exceptional_not_marked hg) (hException _ v.property) (Finset.mem_insert_of_mem hp))
  have hExcInj : Function.Injective (fun v : exceptional => core.fixed.label v.val.val) := fun u v he =>
    Subtype.ext (Subtype.ext (hLabelInj (hExcUsed u) (hExcUsed v) he))
  have hExcSmall (v : exceptional) : |10 * core.fixed.label v.val.val| ≤ Q ∧ core.fixed.label v.val.val ≠ 0 :=
    ⟨hSmall _ (hExcUsed v) (fun h => Finset.disjoint_left.mp (core.exceptional_not_marked hg)
      (hException _ v.property) (Finset.mem_insert.mpr (Or.inl h))), hNonzero _ (hExcUsed v) v.val.property⟩
  have hDoubledTag : Function.Injective (restrictedProviderTags doubled tag).signature := fun u v he =>
    Subtype.ext (Subtype.ext (hTag (hDoubled _ u.property).1 (hDoubled _ v.property).1 he))
  have hDoubledParent (v : doubled) :
      |10 * core.fixed.label (O.parent v.val)| ≤ Q ∧ core.fixed.label (O.parent v.val) ≠ 0 := by
    have hv := hDoubled v.val v.property
    have hP : O.parent v.val ∈ used := hUsed _ (fun h => hInd _ hv.1 _ h (O.adjacent v.val))
    exact ⟨hNeighbour _ hv.1 _ hP (O.adjacent v.val), hNonzero _ hP hv.2⟩
  have hWalkInj : Function.Injective (fun i : Fin walk.length => walk[i.val]) := by
    intro i j h
    exact Fin.ext (hWalk.getElem_inj_iff.mp h)
  exact old_and_extra_forms hQ old hOldInjective hOldValid hOldConstant hOldProvider
    (fun v : exceptional => core.fixed.label v.val.val) hExcInj hExcSmall (restrictedProviderTags doubled tag)
    hDoubledTag (fun v => hSign _ (hDoubled _ v.property).1) (fun v : doubled => core.fixed.label (O.parent v.val))
    hDoubledParent (fun i : Fin walk.length => walk[i.val]) hWalkInj (fun i => hWalkSize _ (List.getElem_mem _))

theorem earlier_vertex_constant (tag : ProviderTags V Batch) {v : V} (hv : v ∉ core.providers) :
    coreEarlierSite core.providers tag core.fixed.label (G := G) (.inl v) = .constant (core.fixed.label v) := by
  simp [coreEarlierSite, hv]

theorem earlier_child_colour_constant (tag : ProviderTags V Batch) (v : {w : V // w ≠ g})
    (hv : v.val ∉ core.providers) (hp : O.parent v ∉ core.providers) :
    coreEarlierSite core.providers tag core.fixed.label (.inr (O.edgeFromChild v)) =
      .constant (core.fixed.label v.val + core.fixed.label (O.parent v)) := by
  let e := O.edgeFromChild v
  have hEndpoint (x : V) (h : x ∈ e.val) : x ∉ core.providers := by
    change x ∈ s(v.val, O.parent v) at h
    rcases Sym2.mem_iff.mp h with rfl | rfl
    · exact hv
    · exact hp
  have hLeft := hEndpoint e.val.out.1 (Sym2.out_fst_mem _)
  have hRight := hEndpoint e.val.out.2 (Sym2.out_snd_mem _)
  change coreEarlierSite core.providers tag core.fixed.label (.inr e) = _
  simp only [coreEarlierSite, ite_eq_right hLeft, ite_eq_right hRight]
  rfl

theorem earlier_exceptional_value (exceptional doubled : Finset {v : V // v ≠ g}) (walk : List ℤ)
    (tag : ProviderTags V Batch) (v : exceptional) :
    core.graphEarlier exceptional doubled walk tag (.inr (.exception v)) = .constant (core.fixed.label v.val.val - Q) := rfl

theorem earlier_doubled_value (exceptional doubled : Finset {v : V // v ≠ g}) (walk : List ℤ)
    (tag : ProviderTags V Batch) (v : doubled) (finish : Bool) :
    core.graphEarlier exceptional doubled walk tag (.inr (.provider v finish)) =
      .provider (tag.batch v.val.val) (2 * tag.sign v.val.val) (tag.shifted v.val.val)
        (if finish then core.fixed.label (O.parent v.val) else 0) := rfl

theorem unit_slope_graphEarlier_from_core (exceptional doubled : Finset {v : V // v ≠ g}) (walk : List ℤ)
    (tag : ProviderTags V Batch) (hSign : ∀ v ∈ core.providers, tag.sign v = 1 ∨ tag.sign v = -1)
    (hDoubled : ∀ v ∈ doubled, v.val ∈ core.providers) (k : EarlierKey (G := G) exceptional doubled walk)
    {b : Batch} {s : ℤ} {t : Bool} {n : ℤ}
    (h : core.graphEarlier exceptional doubled walk tag k = .provider b s t n) (hUnit : s = 1 ∨ s = -1) :
    ∃ o : CoreSites G g, k = .inl o := by
  cases k with
  | inl o => exact ⟨o, rfl⟩
  | inr k =>
    cases k with
    | exception x => cases h
    | walk x => cases h
    | provider x finish =>
      have he := (EarlierSite.provider.inj h).2.1
      have hs := hSign x.val.val (hDoubled x.val x.property)
      change 2 * tag.sign x.val.val = s at he
      omega

theorem core_earlier_child_protection (hg : g ∈ hubs) (tag : ProviderTags V Batch)
    (x : {v : V // v ≠ g}) (hX : x.val ∉ core.providers) (k : CoreSites G g)
    {b : Batch} {s : ℤ} {t : Bool} {n : ℤ}
    (h : coreEarlierSite core.providers tag core.fixed.label k.val = .provider b s t n)
    (hAvoid : ∀ v ∈ core.providers, G.Adj v x.val → tag.batch v ≠ b) : core.fixed.label x.val ≠ n := by
  classical
  let used : Finset V := Finset.univ \ core.providers
  have hRoot : g ∈ used := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hp => Finset.disjoint_left.mp core.hubsDisjoint hg hp⟩
  have hDisj : Disjoint used core.providers := Finset.sdiff_disjoint
  have hIndependent (v) (hv : v ∈ core.providers) (w) (hw : w ∈ core.providers) : ¬G.Adj v w :=
    core.independent _ (Finset.mem_insert_of_mem hv) _ (Finset.mem_insert_of_mem hw)
  have hAll : used ∪ core.providers = Finset.univ := Finset.sdiff_union_of_subset (Finset.subset_univ _)
  exact constant_child_avoids_provider_form core.fixed hRoot hDisj hIndependent tag
    (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hX⟩) x.property hAvoid k.val (hAll.symm ▸ k.property) h

theorem core_earlier_colour_protection (hg : g ∈ hubs) (tag : ProviderTags V Batch)
    (x : {v : V // v ≠ g}) (hX : x.val ∉ core.providers) (hP : O.parent x ∉ core.providers) (hAway : O.parent x ≠ g)
    (k : CoreSites G g) {b : Batch} {s : ℤ} {t : Bool} {n : ℤ}
    (h : coreEarlierSite core.providers tag core.fixed.label k.val = .provider b s t n) :
    core.fixed.label x.val + core.fixed.label (O.parent x) ≠ n := by
  classical
  let used : Finset V := Finset.univ \ core.providers
  have hRoot : g ∈ used := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hp => Finset.disjoint_left.mp core.hubsDisjoint hg hp⟩
  have hDisj : Disjoint used core.providers := Finset.sdiff_disjoint
  have hIndependent (v) (hv : v ∈ core.providers) (w) (hw : w ∈ core.providers) : ¬G.Adj v w :=
    core.independent _ (Finset.mem_insert_of_mem hv) _ (Finset.mem_insert_of_mem hw)
  have hAll : used ∪ core.providers = Finset.univ := Finset.sdiff_union_of_subset (Finset.subset_univ _)
  let e := O.edgeFromChild x
  have hOwner : ∀ v ∈ e.val, v ∈ used := by
    intro v hv
    change v ∈ s(x.val, O.parent x) at hv
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hX⟩
    · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hP⟩
  have hRank := mem_rankedEdges.mp (O.child_in_rankedEdges hAway)
  have he : e ∈ rankedEdges G g used := mem_rankedEdges.mpr
    ⟨hOwner _ (Sym2.out_fst_mem _), hOwner _ (Sym2.out_snd_mem _), hRank.2.2.1, hRank.2.2.2⟩
  exact constant_colour_avoids_provider_form core.fixed hRoot hDisj hIndependent tag e he k.val (hAll.symm ▸ k.property) h

theorem exceptional_start_avoids_neighbour {x n : ℤ} (hQ : 0 < Q)
    (hx : |10 * x| ≤ Q) (hn : |10 * n| ≤ Q) : x - Q ≠ n := by
  have hx' := abs_le.mp hx
  have hn' := abs_le.mp hn
  omega

theorem walk_endpoint_avoids_neighbour {x n : ℤ} (hQ : 0 < Q)
    (hx : x ≤ -40 * Q) (hn : |10 * n| ≤ Q) : x ≠ n := by
  have hn' := abs_le.mp hn
  omega

end HarmoniousTrees.Compact.ReservoirCoreSetup
