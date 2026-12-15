module

public import HarmoniousTrees.LeafMatching

@[expose] public section

/-! A quota at each parent can be converted into an injective choice of
actual graph leaves, including multiple uses of the same parent. -/

namespace HarmoniousTrees.Compact

variable {V D : Type*} [Fintype D] {G : SimpleGraph V}

theorem sum_demand_fiber_card {A B Y Z : Type*} [Finite A] [Finite B] (f : A → Y) (t : B → Y) (embed : Y ↪ Z) (v : Y) :
    Nat.card {d : A ⊕ B // Sum.elim (embed ∘ f) (embed ∘ t) d = embed v} =
      Nat.card {d : A // f d = v} + Nat.card {d : B // t d = v} := by
  let into : {d : A ⊕ B // Sum.elim (embed ∘ f) (embed ∘ t) d = embed v} →
      {d : A // f d = v} ⊕ {d : B // t d = v} := by
    rintro ⟨d, hd⟩
    cases d with
    | inl a => exact .inl ⟨a, embed.injective hd⟩
    | inr b => exact .inr ⟨b, embed.injective hd⟩
  let back : {d : A // f d = v} ⊕ {d : B // t d = v} →
      {d : A ⊕ B // Sum.elim (embed ∘ f) (embed ∘ t) d = embed v} := by
    intro d
    cases d with
    | inl a => exact ⟨.inl a.val, congrArg embed a.property⟩
    | inr b => exact ⟨.inr b.val, congrArg embed b.property⟩
  let e : {d : A ⊕ B // Sum.elim (embed ∘ f) (embed ∘ t) d = embed v} ≃
      ({d : A // f d = v} ⊕ {d : B // t d = v}) :=
    { toFun := into
      invFun := back
      left_inv := by rintro ⟨d, hd⟩; cases d <;> rfl
      right_inv := by rintro (⟨d, hd⟩ | ⟨d, hd⟩) <;> rfl }
  exact (Nat.card_congr e).trans Nat.card_sum

def disjointDemandEmbedding {A B X : Type*} (first : A ↪ X) (second : B ↪ X)
    (hDisj : ∀ a b, first a ≠ second b) : A ⊕ B ↪ X where
  toFun := Sum.elim first second
  inj' := by
    rintro (a | a) (b | b) he
    · exact congrArg Sum.inl (first.injective he)
    · exact (hDisj a b he).elim
    · exact (hDisj b a he.symm).elim
    · exact congrArg Sum.inr (second.injective he)

theorem leaf_selections_disjoint {A B : Type*} (first : A ↪ V) (second : B ↪ V) (parent : A → V) (other : B → V)
    (hFirst : ∀ a, IsLeafAt G (first a) (parent a)) (hSecond : ∀ b, IsLeafAt G (second b) (other b))
    (hSeparate : ∀ a b, parent a ≠ other b) : ∀ a b, first a ≠ second b := by
  intro a b he
  exact hSeparate a b (((hFirst a).2 _ (he.symm ▸ (hSecond b).1)).symm)

theorem choose_two_leaf_quotas (available : V → Finset V)
    (hLeaves : ∀ v w, w ∈ available v → IsLeafAt G w v)
    (q guard : V) (hDifferent : q ≠ guard) {nQ nGuard : ℕ}
    (hQ : nQ ≤ (available q).card) (hGuard : nGuard ≤ (available guard).card) :
    ∃ chosen : Fin nQ ⊕ Fin nGuard ↪ V,
      ∀ d, chosen d ∈ available (Sum.elim (fun _ => q) (fun _ => guard) d) ∧
        IsLeafAt G (chosen d) (Sum.elim (fun _ => q) (fun _ => guard) d) := by
  classical
  obtain ⟨pickQ⟩ : Nonempty (Fin nQ ↪ available q) := Function.Embedding.nonempty_of_card_le (by simpa using hQ)
  obtain ⟨pickGuard⟩ : Nonempty (Fin nGuard ↪ available guard) := Function.Embedding.nonempty_of_card_le (by simpa using hGuard)
  let qLeaves := pickQ.trans ⟨Subtype.val, Subtype.val_injective⟩
  let guardLeaves := pickGuard.trans ⟨Subtype.val, Subtype.val_injective⟩
  have hQl (i) : IsLeafAt G (qLeaves i) q := hLeaves q _ (pickQ i).property
  have hGl (i) : IsLeafAt G (guardLeaves i) guard := hLeaves guard _ (pickGuard i).property
  refine ⟨disjointDemandEmbedding qLeaves guardLeaves
    (leaf_selections_disjoint qLeaves guardLeaves (fun _ => q) (fun _ => guard) hQl hGl (fun _ _ => hDifferent)), ?_⟩
  rintro (i | i)
  · exact ⟨(pickQ i).property, hQl i⟩
  · exact ⟨(pickGuard i).property, hGl i⟩

theorem exists_demand_leaf_selection (parent : D → V) (available : V → Finset V)
    (hLeaves : ∀ v w, w ∈ available v → IsLeafAt G w v)
    (hQuota : ∀ v : V, Nat.card {d : D // parent d = v} ≤ (available v).card) :
    ∃ selected : D ↪ V, ∀ d, selected d ∈ available (parent d) ∧ IsLeafAt G (selected d) (parent d) := by
  classical
  have hEmbeds (v : V) : Nonempty ({d : D // parent d = v} ↪ available v) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [← Nat.card_eq_fintype_card, Fintype.card_coe]
    exact hQuota v
  let embed (v : V) := (hEmbeds v).some
  let select (d : D) : V := (embed (parent d) ⟨d, rfl⟩).val
  have hMem (d : D) : select d ∈ available (parent d) := (embed (parent d) ⟨d, rfl⟩).property
  have hLeaf (d : D) : IsLeafAt G (select d) (parent d) := hLeaves _ _ (hMem d)
  have hInj : Function.Injective select := by
    intro d e he
    have hParent : parent d = parent e := ((hLeaf d).2 _ (he.symm ▸ (hLeaf e).1)).symm
    let e' : {a : D // parent a = parent d} := ⟨e, hParent.symm⟩
    have hImages : (embed (parent d) ⟨d, rfl⟩).val = (embed (parent d) e').val := by
      refine he.trans ?_
      exact congrArg (fun ve : {v : V // parent e = v} => (embed ve.val ⟨e, ve.property⟩).val)
        (Subtype.ext hParent.symm : (⟨parent e, rfl⟩ : {v : V // parent e = v}) = ⟨parent d, hParent.symm⟩)
    exact congrArg Subtype.val ((embed (parent d)).injective (Subtype.ext hImages))
  exact ⟨⟨select, hInj⟩, fun d => ⟨hMem d, hLeaf d⟩⟩

theorem remaining_leaf_count [DecidableEq V] (parent : D → V) (available : V → Finset V)
    (hLeaves : ∀ v w, w ∈ available v → IsLeafAt G w v) (selected : D ↪ V)
    (hSelected : ∀ d, selected d ∈ available (parent d)) (v : V) :
    (available v \ (Finset.univ : Finset D).map selected).card =
      (available v).card - Nat.card {d : D // parent d = v} := by
  classical
  have hInter : (Finset.univ : Finset D).map selected ∩ available v =
      ((Finset.univ : Finset D).filter (fun d => parent d = v)).map selected := by
    ext w
    constructor
    · intro h
      obtain ⟨hMap, hAt⟩ := Finset.mem_inter.mp h
      obtain ⟨d, _, rfl⟩ := Finset.mem_map.mp hMap
      have hOwner := (hLeaves _ _ (hSelected d)).2 _ (hLeaves _ _ hAt).1
      exact Finset.mem_map.mpr ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hOwner.symm⟩, rfl⟩
    · intro h
      obtain ⟨d, hIn, rfl⟩ := Finset.mem_map.mp h
      have hOwner := (Finset.mem_filter.mp hIn).2
      exact Finset.mem_inter.mpr ⟨Finset.mem_map_of_mem _ (Finset.mem_univ _), hOwner ▸ hSelected d⟩
  rw [Finset.card_sdiff, hInter, Finset.card_map, Nat.card_eq_fintype_card, Fintype.card_subtype]

end HarmoniousTrees.Compact
