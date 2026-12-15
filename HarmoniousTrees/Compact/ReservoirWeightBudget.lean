module

public import HarmoniousTrees.Compact.ReservoirHubQuotas
public import HarmoniousTrees.Compact.GraphChildPacking

@[expose] public section

/-! Charge all ranked child weights to disjoint vertices off the hub-leaf
set, using the actual rooted-core orientation and leaf owners. -/

namespace HarmoniousTrees.Compact.ReservoirCoreSetup.RequestSeed

open GroupedRankPairs
open scoped BigOperators

variable {V U : Type*} [Fintype V] [DecidableEq V] [DecidableEq U] {G : SimpleGraph V} {T : SimpleGraph U} [Finite U]
variable {g : V} {hubs : Finset V} {I : ℕ} {rank : {v : V // v ∉ hubs} ≃ Rank I}

theorem core_card_le_offHub (iso : G ≃g T.induce (skeletonVertices T)) (available : V → Finset U)
    (hOutside : ∀ v w, w ∈ available v → w ∉ skeletonVertices T) :
    Fintype.card V ≤ Nat.card ((allHubLeaves available hubs)ᶜ : Set U) := by
  let off := (allHubLeaves available hubs)ᶜ
  let embedOff (v : V) : off := ⟨(iso v).val, fun h => by
    obtain ⟨p, _, hp⟩ := h
    exact hOutside p _ hp (iso v).property⟩
  have hInj : Function.Injective embedOff := fun x y he => iso.injective (Subtype.ext (congrArg (fun w : off => w.val) he))
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_injective embedOff hInj

theorem ranked_weight_sum_le_offHub (O : RootedOrientation G g) [DecidableRel G.Adj]
    (iso : G ≃g T.induce (skeletonVertices T)) (available : V → Finset U)
    (owner : U → V) (hOwner : ∀ v w, w ∈ available v → owner w = v)
    (hOutside : ∀ v w, w ∈ available v → w ∉ skeletonVertices T) :
    ∑ r ∈ Finset.Ico 1 (I + 1), rankedCoreWeights O available rank r ≤ Nat.card ((allHubLeaves available hubs)ᶜ : Set U) := by
  classical
  let off := (allHubLeaves available hubs)ᶜ
  let into : {v : V // v ≠ g} ↪ U :=
    (⟨Subtype.val, Subtype.val_injective⟩ : {v : V // v ≠ g} ↪ V).trans
      (iso.toEquiv.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩)
  let core (r : Rank I) := (children O (rank.symm r).val).map into
  let leaves (r : Rank I) := available (rank.symm r).val
  let all (r : Rank I) := core r ∪ leaves r
  have hCore (r : Rank I) {w : U} (hw : w ∈ core r) : w ∈ skeletonVertices T ∧
      ∃ v : {v : V // v ≠ g}, O.parent v = (rank.symm r).val ∧ into v = w := by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hw
    exact ⟨(iso v.val).property, v, (Finset.mem_filter.mp hv).2, rfl⟩
  have hLeaf (r : Rank I) {w : U} (hw : w ∈ leaves r) : w ∉ skeletonVertices T ∧ owner w = (rank.symm r).val :=
    ⟨hOutside _ _ hw, hOwner _ _ hw⟩
  have hAt (r : Rank I) : Disjoint (core r) (leaves r) := Finset.disjoint_left.mpr
    (fun _ h₁ h₂ => (hLeaf r h₂).1 (hCore r h₁).1)
  have hDisj : ((Finset.univ : Finset (Rank I)) : Set (Rank I)).PairwiseDisjoint all := by
    intro r _ s _ hne
    apply Finset.disjoint_left.mpr
    intro w hr hs
    have noEq (h : (rank.symm r).val = (rank.symm s).val) : False := hne (rank.symm.injective (Subtype.ext h))
    rcases Finset.mem_union.mp hr with hr | hr <;> rcases Finset.mem_union.mp hs with hs | hs
    · obtain ⟨_, v, hv, he⟩ := hCore r hr
      obtain ⟨_, u, hu, hf⟩ := hCore s hs
      have hvu := into.injective (he.trans hf.symm)
      exact noEq (hv.symm.trans (hvu.symm ▸ hu))
    · exact (hLeaf s hs).1 (hCore r hr).1
    · exact (hLeaf r hr).1 (hCore s hs).1
    · exact noEq ((hLeaf r hr).2.symm.trans (hLeaf s hs).2)
  have hOff (r : Rank I) {w : U} (hw : w ∈ all r) : w ∈ off := by
    rintro ⟨v, hv, hW⟩
    rcases Finset.mem_union.mp hw with hk | hl
    · exact hOutside v w hW (hCore r hk).1
    · exact (rank.symm r).property (((hLeaf r hl).2.symm.trans (hOwner _ _ hW)).symm ▸ hv)
  have hCard (r : Rank I) : (all r).card = rankedCoreWeights O available rank r.val := by
    have hr := r.property
    rw [rankedCoreWeights_at_rank O available rank (Finset.mem_Icc.mp hr).1]
    simp only [all, Finset.card_union_of_disjoint (hAt r), core, leaves, Finset.card_map, rankedCoreChildLists,
      dif_pos hr, CoreChildLists.weight, Finset.length_toList]
  have hSum : ∑ r : Rank I, (all r).card ≤ Nat.card off := by
    rw [← Finset.card_biUnion hDisj]
    let s := (Finset.univ : Finset (Rank I)).biUnion all
    let embedOff (w : s) : off := ⟨w.val, by obtain ⟨r, _, hr⟩ := Finset.mem_biUnion.mp w.property; exact hOff r hr⟩
    have hTo : Function.Injective embedOff := fun _ _ h => Subtype.ext (congrArg (fun w : off => w.val) h)
    have h := Nat.card_le_card_of_injective embedOff hTo
    rwa [show Nat.card s = s.card from Nat.card_eq_fintype_card.trans (Fintype.card_coe s)] at h
  have hEquiv : ∑ r : Rank I, (all r).card = ∑ r ∈ Finset.Icc 1 I, rankedCoreWeights O available rank r := by
    simp only [hCard]
    exact Finset.sum_attach (Finset.Icc 1 I) (rankedCoreWeights O available rank)
  have hInterval : (Finset.Ico 1 (I + 1) : Finset ℕ) = Finset.Icc 1 I := by
    ext r
    simp only [Finset.mem_Ico, Finset.mem_Icc]
    omega
  rwa [hEquiv, ← hInterval] at hSum

end HarmoniousTrees.Compact.ReservoirCoreSetup.RequestSeed
