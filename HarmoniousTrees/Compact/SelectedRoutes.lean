module

public import HarmoniousTrees.Compact.ArrowExtension
public import HarmoniousTrees.Compact.LeafRoutes

@[expose] public section

/-! Apply an arrow inventory to the induced subgraph consisting of the core
and the specifically selected leaves. -/

namespace HarmoniousTrees.Compact

variable {V : Type*} {G : SimpleGraph V}

theorem extend_selected_arrow_plan (core : Set V) (old : core → ℤ) (hOldInj : Function.Injective old)
    (hOldColours : HasDistinctEdgeSums (G.induce core) old) (arrows : List (ℤ × ℤ))
    (chosen : Fin arrows.length ↪ V) (parent : Fin arrows.length → core)
    (hChosen : ∀ i, chosen i ∉ core) (hLeaf : ∀ i, IsLeafAt G (chosen i) (parent i).val)
    (hShift : ∀ i, old (parent i) = arrows[i.val].2 - arrows[i.val].1)
    (hRows : (arrows.map Prod.fst).Nodup) (hCols : (arrows.map Prod.snd).Nodup)
    (hFresh : ∀ a ∈ arrows, a.1 ∉ Set.range old)
    (hDisjoint : ∀ a ∈ arrows, a.2 ∉ Set.range (fun e : (G.induce core).edgeSet => edgeSum old e.val)) :
    let used : Set V := core ∪ Set.range chosen
    ∃ label : used → ℤ, Function.Injective label ∧ HasDistinctEdgeSums (G.induce used) label ∧
      (∀ v : core, label ⟨v.val, Or.inl v.property⟩ = old v) ∧
      Set.range label = Set.range old ∪ {x | x ∈ arrows.map Prod.fst} ∧
      Set.range (fun e : (G.induce used).edgeSet => edgeSum label e.val) =
        Set.range (fun e : (G.induce core).edgeSet => edgeSum old e.val) ∪ {x | x ∈ arrows.map Prod.snd} := by
  classical
  let used : Set V := core ∪ Set.range chosen
  let pending : Set used := {v | v.val ∉ core}
  let leafOf (i : Fin arrows.length) : pending := ⟨⟨chosen i, Or.inr ⟨i, rfl⟩⟩, hChosen i⟩
  have hLeafBij : Function.Bijective leafOf := by
    constructor
    · intro i j he
      exact chosen.injective (congrArg (fun w : pending => w.val.val) he)
    · intro w
      obtain ⟨i, hi⟩ := w.val.property.resolve_left w.property
      exact ⟨i, Subtype.ext (Subtype.ext hi)⟩
  let index := Equiv.ofBijective leafOf hLeafBij
  let e : ((G.induce used).induce pendingᶜ) ≃g G.induce core := by
    refine ⟨⟨fun v => ⟨v.val.val, not_not.mp v.property⟩,
      fun w => ⟨⟨w.val, Or.inl w.property⟩, not_not.mpr w.property⟩, fun _ => rfl, fun _ => rfl⟩, ?_⟩
    intro a b
    rfl
  let owner : pending → (pendingᶜ : Set used) := fun w => e.symm (parent (index.symm w))
  let labelCore := old ∘ e
  have hOwner (w : pending) : IsLeafAt (G.induce used) w.val (owner w).val := by
    have h := hLeaf (index.symm w)
    have hByIdx : chosen (index.symm w) = w.val.val := by
      exact congrArg (fun z : pending => z.val.val) (index.apply_symm_apply w)
    constructor
    · change G.Adj w.val.val (parent (index.symm w)).val
      exact hByIdx ▸ h.1
    · intro x hx
      apply Subtype.ext
      change G.Adj w.val.val x.val at hx
      exact h.2 _ (hByIdx.symm ▸ hx)
  have hCoreInj : Function.Injective labelCore := hOldInj.comp e.injective
  have hCoreColours : HasDistinctEdgeSums ((G.induce used).induce pendingᶜ) labelCore := hOldColours.comp_iso e
  have hRowsRange : Set.range labelCore = Set.range old := by
    exact e.surjective.range_comp _
  have hColourRange : Set.range (fun a : ((G.induce used).induce pendingᶜ).edgeSet => edgeSum labelCore a.val) =
      Set.range (fun a : (G.induce core).edgeSet => edgeSum old a.val) := by
    have he (a : ((G.induce used).induce pendingᶜ).edgeSet) : edgeSum labelCore a.val = edgeSum old (e.mapEdgeSet a).val :=
      edgeSum_comp e old a.val
    rw [show (fun a : ((G.induce used).induce pendingᶜ).edgeSet => edgeSum labelCore a.val) =
      (fun a : (G.induce core).edgeSet => edgeSum old a.val) ∘ e.mapEdgeSet from funext he]
    exact e.mapEdgeSet.surjective.range_comp (fun a : (G.induce core).edgeSet => edgeSum old a.val)
  let keys := List.ofFn index
  have hKeys : keys.Nodup := List.nodup_ofFn.mpr index.injective
  have hCover (w : pending) : w ∈ keys := List.mem_ofFn.mpr ⟨index.symm w, index.apply_symm_apply w⟩
  have hInventory : (keys.map (labelCore ∘ owner)).Perm (arrows.map (fun a => a.2 - a.1)) := by
    apply List.Perm.of_eq
    rw [show keys = List.ofFn index from rfl, List.map_ofFn,
      ← List.ofFn_getElem_eq_map arrows (fun a => a.2 - a.1)]
    congr 1
    funext i
    simp only [labelCore, owner, Function.comp_apply, index.symm_apply_apply]
    rw [e.apply_symm_apply]
    exact hShift i
  obtain ⟨label, hInj, hColours, hKeep, hLabelRange, hEdgeRange⟩ :=
    extend_from_arrow_plan pending owner hOwner labelCore hCoreInj hCoreColours keys hKeys hCover
      arrows hInventory hRows hCols (fun a ha => by rw [hRowsRange]; exact hFresh a ha)
      (fun a ha => by rw [hColourRange]; exact hDisjoint a ha)
  refine ⟨label, hInj, hColours, fun v => ?_, hLabelRange.trans ?_, hEdgeRange.trans ?_⟩
  · exact hKeep (e.symm v)
  · rw [hRowsRange]
  · rw [hColourRange]

theorem complete_selected_routes (core : Set V) (old : core → ℤ) (hInj : Function.Injective old)
    (hOld : HasDistinctEdgeSums (G.induce core) old) (routes : List LeafRoute)
    (shared sources targets : List ℤ) (least upper : ℤ)
    (hRows : Set.range old = {x | x ∈ (0 :: shared ++ sources)})
    (hCols : Set.range (fun e : (G.induce core).edgeSet => edgeSum old e.val) = {x | x ∈ shared ++ targets})
    (hSources : (routes.map LeafRoute.source).Perm (least :: targets))
    (hTargets : (routes.map LeafRoute.target).Perm (0 :: sources))
    (hFootprint : (least :: 0 :: (shared ++ (sources ++ (targets ++ routes.flatMap LeafRoute.interior)))).Nodup)
    (hBounds : ∀ x ∈ least :: 0 :: (shared ++ (sources ++ (targets ++ routes.flatMap LeafRoute.interior))),
      x ∈ Set.Icc least upper)
    (chosen : Fin (routes.flatMap LeafRoute.arrows).length ↪ V)
    (parent : Fin (routes.flatMap LeafRoute.arrows).length → core)
    (hChosen : ∀ i, chosen i ∉ core) (hLeaf : ∀ i, IsLeafAt G (chosen i) (parent i).val)
    (hShift : ∀ i, old (parent i) =
      (routes.flatMap LeafRoute.arrows)[i.val].2 - (routes.flatMap LeafRoute.arrows)[i.val].1) :
    let used : Set V := core ∪ Set.range chosen
    ∃ label : used → ℤ, Function.Injective label ∧ HasDistinctEdgeSums (G.induce used) label ∧
      (∀ v : core, label ⟨v.val, Or.inl v.property⟩ = old v) ∧ (∀ v, label v ∈ Set.Icc least upper) ∧
      least ∈ Set.range label ∧
      Set.range (fun e : (G.induce used).edgeSet => edgeSum label e.val) = Set.range label \ {least} := by
  classical
  let arrows := routes.flatMap LeafRoute.arrows
  obtain ⟨hRowUsed, hColUsed, hPerm, hMissing⟩ := LeafRoute.completion_inventory routes shared sources targets least
    hSources hTargets hFootprint
  obtain ⟨_, hNewRows, hFresh⟩ := List.nodup_append.mp hRowUsed
  obtain ⟨_, hNewCols, hDisjoint⟩ := List.nodup_append.mp hColUsed
  obtain ⟨label, hLabelInj, hColours, hKeep, hLabelSet, hColourSet⟩ :=
    extend_selected_arrow_plan core old hInj hOld arrows chosen parent hChosen hLeaf hShift hNewRows hNewCols
      (fun a ha hx => by rw [hRows] at hx; exact hFresh _ hx _ (List.mem_map_of_mem ha) rfl)
      (fun a ha hx => by rw [hCols] at hx; exact hDisjoint _ hx _ (List.mem_map_of_mem ha) rfl)
  have hRange (x : ℤ) : x ∈ Set.range label ↔ x ∈ (0 :: shared ++ sources) ++ arrows.map Prod.fst := by
    rw [hLabelSet, hRows, List.mem_append]
    rfl
  refine ⟨label, hLabelInj, hColours, hKeep, fun v => hBounds _ ?_, (hRange _).mpr (hPerm.mem_iff.mpr (by simp)), ?_⟩
  · have h := (hRange (label v)).mp ⟨v, rfl⟩
    rcases List.mem_append.mp h with hOldRow | hNewRow
    · simp only [List.mem_cons, List.mem_append] at hOldRow ⊢
      tauto
    · have hProj := (LeafRoute.row_inventory routes).trans (hSources.append_right _)
      have hx := hProj.mem_iff.mp hNewRow
      simp only [List.mem_cons, List.mem_append] at hx ⊢
      tauto
  · rw [hColourSet, hCols]
    ext x
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff, hRange]
    rw [← List.mem_append]
    constructor
    · intro hx
      exact ⟨hPerm.mem_iff.mpr (List.mem_cons_of_mem _ hx), fun he => hMissing (he ▸ hx)⟩
    · rintro ⟨hx, he⟩
      exact (List.mem_cons.mp (hPerm.mem_iff.mp hx)).resolve_left he

theorem complete_selected_routes_from_shifts {Demand : Type*}
    (core : Set V) (old : core → ℤ) (hInj : Function.Injective old)
    (hOld : HasDistinctEdgeSums (G.induce core) old) (routes : List LeafRoute)
    (shared sources targets : List ℤ) (least upper : ℤ)
    (hRows : Set.range old = {x | x ∈ (0 :: shared ++ sources)})
    (hCols : Set.range (fun e : (G.induce core).edgeSet => edgeSum old e.val) = {x | x ∈ shared ++ targets})
    (hSources : (routes.map LeafRoute.source).Perm (least :: targets))
    (hTargets : (routes.map LeafRoute.target).Perm (0 :: sources))
    (hFootprint : (least :: 0 :: (shared ++ (sources ++ (targets ++ routes.flatMap LeafRoute.interior)))).Nodup)
    (hBounds : ∀ x ∈ least :: 0 :: (shared ++ (sources ++ (targets ++ routes.flatMap LeafRoute.interior))),
      x ∈ Set.Icc least upper)
    (chosen : Demand ↪ V) (parent : Demand → core)
    (hChosen : ∀ d, chosen d ∉ core) (hLeaf : ∀ d, IsLeafAt G (chosen d) (parent d).val)
    (keys : List Demand) (hKeys : keys.Nodup) (hCover : ∀ d, d ∈ keys)
    (hShift : (keys.map (old ∘ parent)).Perm
      (routes.flatMap LeafRoute.arrows |>.map (fun a => a.2 - a.1))) :
    let used : Set V := core ∪ Set.range chosen
    ∃ label : used → ℤ, Function.Injective label ∧ HasDistinctEdgeSums (G.induce used) label ∧
      (∀ v : core, label ⟨v.val, Or.inl v.property⟩ = old v) ∧ (∀ v, label v ∈ Set.Icc least upper) ∧
      least ∈ Set.range label ∧
      Set.range (fun e : (G.induce used).edgeSet => edgeSum label e.val) = Set.range label \ {least} := by
  classical
  let arrows := routes.flatMap LeafRoute.arrows
  obtain ⟨e, he⟩ := index_matching_arrows keys hKeys hCover (old ∘ parent) arrows hShift
  let placed := e.toEmbedding.trans chosen
  have hUsed : Set.range placed = Set.range chosen := e.surjective.range_comp chosen
  have hResult := complete_selected_routes core old hInj hOld routes shared sources targets least upper hRows hCols
    hSources hTargets hFootprint hBounds placed (parent ∘ e) (fun i => hChosen (e i)) (fun i => hLeaf (e i)) (fun i => (he i).symm)
  dsimp only at hResult ⊢
  rwa [hUsed] at hResult

end HarmoniousTrees.Compact
