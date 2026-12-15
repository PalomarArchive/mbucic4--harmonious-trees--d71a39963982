module

public import HarmoniousTrees.ArrowAssignment
public import HarmoniousTrees.LeafMatching

@[expose] public section

/-! Realize a balanced plan of integer arrows by the pending leaves of a graph. -/

namespace HarmoniousTrees.Compact

variable {V : Type*} {G : SimpleGraph V}

private theorem range_indexed_arrow {T : Type*} (arrows : List (ℤ × ℤ))
    (equiv : Fin arrows.length ≃ T) (value : ℤ × ℤ → ℤ) :
    Set.range (fun t => value (arrows[(equiv.symm t).val])) = {x | x ∈ arrows.map value} := by
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    exact List.mem_map.mpr ⟨_, List.getElem_mem _, rfl⟩
  · intro hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    exact ⟨equiv ⟨i, hi⟩, by simp⟩

/-- Each new row determines a distinct leaf and each new column is its edge
sum. The old labels stay fixed and the row and colour sets are exact. -/
theorem extend_from_arrow_plan (pending : Set V) (parent : pending → (pendingᶜ : Set V))
    (hLeaf : ∀ v : pending, IsLeafAt G v.val (parent v).val)
    (old : (pendingᶜ : Set V) → ℤ) (hOldInj : Function.Injective old)
    (hOldColours : HasDistinctEdgeSums (G.induce pendingᶜ) old)
    (keys : List pending) (hKeys : keys.Nodup) (hCover : ∀ v, v ∈ keys)
    (arrows : List (ℤ × ℤ)) (hShift : (keys.map (old ∘ parent)).Perm (arrows.map (fun a => a.2 - a.1)))
    (hRows : (arrows.map Prod.fst).Nodup) (hCols : (arrows.map Prod.snd).Nodup)
    (hFresh : ∀ a ∈ arrows, a.1 ∉ Set.range old)
    (hDisjoint : ∀ a ∈ arrows, a.2 ∉ Set.range (fun e : (G.induce pendingᶜ).edgeSet => edgeSum old e.val)) :
    ∃ label : V → ℤ, Function.Injective label ∧ HasDistinctEdgeSums G label ∧
      (∀ v : (pendingᶜ : Set V), label v.val = old v) ∧
      Set.range label = Set.range old ∪ {x | x ∈ arrows.map Prod.fst} ∧
      Set.range (fun e : G.edgeSet => edgeSum label e.val) =
        Set.range (fun e : (G.induce pendingᶜ).edgeSet => edgeSum old e.val) ∪
          {x | x ∈ arrows.map Prod.snd} := by
  classical
  obtain ⟨index, hIndex⟩ := index_matching_arrows keys hKeys hCover (old ∘ parent) arrows hShift
  let arrow (v : pending) := arrows[(index.symm v).val]
  let row (v : pending) := (arrow v).1
  let col (v : pending) := (arrow v).2
  have hMember (v : pending) : arrow v ∈ arrows := List.getElem_mem _
  have hAdd (v : pending) : row v + old (parent v) = col v := by
    have h := hIndex (index.symm v)
    rw [index.apply_symm_apply] at h
    change col v - row v = old (parent v) at h
    omega
  have hInjective {value : ℤ × ℤ → ℤ} (hNo : (arrows.map value).Nodup) :
      Function.Injective (fun v : pending => value (arrow v)) := by
    intro u v he
    apply index.symm.injective
    apply Fin.ext
    apply (hNo.getElem_inj (hi := by simp) (hj := by simp)).mp
    simpa only [List.getElem_map] using he
  obtain ⟨label, hInj, hLabelColours, hOldValue, hNewValue, hColourRange⟩ :=
    extend_injective_leaf_labelling pending parent hLeaf old hOldInj hOldColours row (hInjective hRows)
      (fun v => hFresh _ (hMember v))
      (fun u v he => hInjective hCols (by simpa only [hAdd] using he))
      (fun v e he => hDisjoint _ (hMember v) ⟨e, he.symm.trans (hAdd v)⟩)
  have hNewRows : Set.range row = {x | x ∈ arrows.map Prod.fst} := range_indexed_arrow arrows index Prod.fst
  have hNewCols : Set.range col = {x | x ∈ arrows.map Prod.snd} := range_indexed_arrow arrows index Prod.snd
  refine ⟨label, hInj, hLabelColours, hOldValue, ?_, ?_⟩
  · rw [← hNewRows]
    ext x
    constructor
    · rintro ⟨v, rfl⟩
      by_cases hv : v ∈ pending
      · exact Or.inr ⟨⟨v, hv⟩, (hNewValue ⟨v, hv⟩).symm⟩
      · exact Or.inl ⟨⟨v, hv⟩, (hOldValue ⟨v, hv⟩).symm⟩
    · rintro (⟨v, rfl⟩ | ⟨v, rfl⟩)
      · exact ⟨v.val, hOldValue v⟩
      · exact ⟨v.val, hNewValue v⟩
  · rw [hColourRange, show (fun v : pending => row v + old (parent v)) = col from funext hAdd, hNewCols]

/-- A balanced arrow plan gives an integer labelling in which the only
missing edge sum is the specified least label. -/
theorem extend_from_balanced_arrow_plan (pending : Set V) (parent : pending → (pendingᶜ : Set V))
    (hLeaf : ∀ v : pending, IsLeafAt G v.val (parent v).val)
    (old : (pendingᶜ : Set V) → ℤ) (hOldInj : Function.Injective old)
    (hOldColours : HasDistinctEdgeSums (G.induce pendingᶜ) old)
    (keys : List pending) (hKeys : keys.Nodup) (hCover : ∀ v, v ∈ keys)
    (arrows : List (ℤ × ℤ)) (hShift : (keys.map (old ∘ parent)).Perm (arrows.map (fun a => a.2 - a.1)))
    (hRows : (arrows.map Prod.fst).Nodup) (hCols : (arrows.map Prod.snd).Nodup)
    (hFresh : ∀ a ∈ arrows, a.1 ∉ Set.range old)
    (hDisjoint : ∀ a ∈ arrows, a.2 ∉ Set.range (fun e : (G.induce pendingᶜ).edgeSet => edgeSum old e.val))
    (least upper : ℤ)
    (hOldBound : ∀ v, old v ∈ Set.Icc least upper)
    (hNewBound : ∀ a ∈ arrows, a.1 ∈ Set.Icc least upper)
    (hBalance : Set.range old ∪ {x | x ∈ arrows.map Prod.fst} = insert least
      (Set.range (fun e : (G.induce pendingᶜ).edgeSet => edgeSum old e.val) ∪ {x | x ∈ arrows.map Prod.snd}))
    (hMissing : least ∉ Set.range (fun e : (G.induce pendingᶜ).edgeSet => edgeSum old e.val) ∪
      {x | x ∈ arrows.map Prod.snd}) :
    ∃ label : V → ℤ, Function.Injective label ∧ HasDistinctEdgeSums G label ∧
      (∀ v : (pendingᶜ : Set V), label v.val = old v) ∧ (∀ v, label v ∈ Set.Icc least upper) ∧
      Set.range (fun e : G.edgeSet => edgeSum label e.val) = Set.range label \ {least} := by
  obtain ⟨label, hInj, hColours, hOld, hLabelRange, hColourRange⟩ :=
    extend_from_arrow_plan pending parent hLeaf old hOldInj hOldColours keys hKeys hCover arrows
      hShift hRows hCols hFresh hDisjoint
  refine ⟨label, hInj, hColours, hOld, fun v => ?_, ?_⟩
  · have hv : label v ∈ Set.range label := ⟨v, rfl⟩
    rw [hLabelRange] at hv
    rcases hv with ⟨w, hw⟩ | ha
    · exact hw ▸ hOldBound w
    · obtain ⟨a, ha, he⟩ := List.mem_map.mp ha
      exact he ▸ hNewBound a ha
  · rw [hLabelRange, hColourRange, hBalance]
    ext x
    constructor
    · intro hx
      exact ⟨Set.mem_insert_of_mem _ hx, fun he => hMissing (he ▸ hx)⟩
    · rintro ⟨h, hn⟩
      exact (Set.mem_insert_iff.mp h).resolve_left hn

end HarmoniousTrees.Compact
