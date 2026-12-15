module

public import HarmoniousTrees.TwoHubSelectedGraph
public import HarmoniousTrees.TwoHubSeeds

@[expose] public section

/-! Transfer the integer hub-path seeds to the actual induced graph selected
by the hub path and its optional branch. -/

namespace HarmoniousTrees.TwoShift

variable {V : Type*} {G : SimpleGraph V} {g b a t : V}

structure GraphHubSeed (G : SimpleGraph V) (g b : V) (used : Set V) (radius : ℤ) where
  first_mem : g ∈ used
  second_mem : b ∈ used
  label : used → ℤ
  label_injective : Function.Injective label
  colour_injective : HasDistinctEdgeSums (G.induce used) label
  first_zero : label ⟨g, first_mem⟩ = 0
  second_one : label ⟨b, second_mem⟩ = 1
  radius_pos : 0 < radius
  direction : ℤ → Bool
  flow : BoundedIntegerFlow radius (Set.range label)
    (Set.range (fun e : (G.induce used).edgeSet => edgeSum label e.val)) direction

private theorem exists_map_of_nodup (xs : List V) (ys : List ℤ)
    (hl : xs.length = ys.length) (hx : xs.Nodup) :
    ∃ f : V → ℤ, xs.map f = ys := by
  classical
  let f (w : V) := ys[xs.idxOf w]?.getD 0
  refine ⟨f, List.ext_getElem (by simpa) ?_⟩
  intro i hi hi'
  have hix : i < xs.length := by simpa using hi
  rw [List.getElem_map]
  change ys[xs.idxOf (xs[i]'hix)]?.getD 0 = _
  rw [hx.idxOf_getElem, List.getElem?_eq_getElem hi']
  rfl

private theorem walk_map_edgeSum (p : G.Walk g b) (label : V → ℤ) :
    p.edges.map (edgeSum label) = pathColours (p.support.map label) := by
  induction p with
  | nil => rfl
  | @cons w v _ h q ih =>
    rw [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.support_cons, List.map_cons, List.map_cons,
      edgeSum_mk, ih, ← q.cons_tail_support]
    rfl

/-- Realize a hub-path seed when the attachment vertex is given its
prescribed row and the chosen branch has the prescribed column list. -/
theorem graphSeed_of_path_and_branch {k : ℕ} {extraRows extraCols : List ℤ}
    (seed : HubPathSeed k extraRows extraCols)
    (hG : G.IsAcyclic) (p : G.Walk g b) (hp : p.IsPath) (q : G.Walk a t) (hq : q.IsPath)
    (hDisj : p.support.Disjoint q.support.tail)
    (hOrder : p.support.length = k) (hExtraLength : q.support.tail.length = extraRows.length)
    (i : ℕ) (attachLabel : ℤ)
    (hAt : p.support[i]? = some a)
    (hAttach : (0 :: seed.second :: seed.tail)[i]? = some attachLabel)
    (hCols : pathColours (attachLabel :: extraRows) = extraCols) :
    Nonempty (GraphHubSeed G g b (seedVertices p q) seed.radius) := by
  let pathRows := 0 :: seed.second :: seed.tail
  let rows := pathRows ++ extraRows
  let verts := p.support ++ q.support.tail
  have hPLen : p.support.length = pathRows.length := by
    rw [hOrder, ← seed.order_eq]
    simp [pathRows]
  have hLength : verts.length = rows.length := by
    simp [verts, rows, hPLen, hExtraLength]
  have hVNodup : verts.Nodup :=
    List.nodup_append.mpr ⟨hp.support_nodup, hq.support_nodup.tail,
      fun u hu v hv he => hDisj hu (he.symm ▸ hv)⟩
  obtain ⟨f, hf⟩ := exists_map_of_nodup verts rows hLength hVNodup
  have hSplit : p.support.map f ++ q.support.tail.map f = pathRows ++ extraRows := by
    simpa only [verts, rows, List.map_append] using hf
  have hMapP : p.support.map f = pathRows :=
    List.append_inj_left hSplit (by simpa only [List.length_map] using hPLen)
  have hMapT : q.support.tail.map f = extraRows :=
    List.append_inj_right hSplit (by simpa only [List.length_map] using hPLen)
  have hA : a ∈ p.support := List.mem_iff_getElem?.mpr ⟨i, hAt⟩
  have hFA : f a = attachLabel := by
    have h := congrArg (fun l : List ℤ => l[i]?) hMapP
    rw [List.getElem?_map, hAt] at h
    exact Option.some.inj (h.trans hAttach)
  have hMapQ : q.support.map f = attachLabel :: extraRows := by
    rw [← q.cons_tail_support, List.map_cons, hFA, hMapT]
  have hZero : f g = 0 := by
    have hHead : p.support.head? = some g := by rw [← p.cons_tail_support]; rfl
    have h := congrArg List.head? hMapP
    rw [List.head?_map, hHead] at h
    exact Option.some.inj h
  have hOne : f b = 1 := by
    have hLast : p.support.getLast? = some b := by
      rw [List.getLast?_eq_some_getLast p.support_ne_nil, p.getLast_support]
    have h := congrArg List.getLast? hMapP
    rw [List.getLast?_map, hLast] at h
    apply Option.some.inj
    exact h.trans (by simpa only [pathRows, List.getLast?_cons, Option.getD_some] using seed.endpoint)
  let val (w : seedVertices p q) := f w.val
  have hInj : Function.Injective val := by
    intro u v h
    apply Subtype.ext
    exact List.inj_on_of_nodup_map (show (verts.map f).Nodup by rw [hf]; exact seed.rows_nodup)
      u.property v.property h
  have hMapEdges :
      (p.edges ++ q.edges).map (edgeSum f) = pathColours pathRows ++ extraCols := by
    rw [List.map_append, walk_map_edgeSum p f, walk_map_edgeSum q f, hMapP, hMapQ, hCols]
  let liftEdge := (SimpleGraph.Embedding.induce (G := G) (seedVertices p q)).toHom.mapEdgeSet
  have hColour (e : (G.induce (seedVertices p q)).edgeSet) :
      edgeSum val e.val = edgeSum f (liftEdge e).val :=
    edgeSum_comp Subtype.val f e.val
  have hLift (e : (G.induce (seedVertices p q)).edgeSet) : (liftEdge e).val ∈ p.edges ++ q.edges := by
    rcases e with ⟨e, he⟩
    revert he
    refine e.inductionOn ?_
    intro u v he
    exact (seedVertices_adj_iff hG p q hA u v).mp he
  have hDistinct : HasDistinctEdgeSums (G.induce (seedVertices p q)) val := by
    intro e he f' hf' h
    have hLiftEq := List.inj_on_of_nodup_map (show ((p.edges ++ q.edges).map (edgeSum f)).Nodup by
      rw [hMapEdges]; exact seed.cols_nodup) (hLift ⟨e, he⟩) (hLift ⟨f', hf'⟩)
      ((hColour ⟨e, he⟩).symm.trans (h.trans (hColour ⟨f', hf'⟩)))
    exact Sym2.map.injective Subtype.val_injective hLiftEq
  have hRowRange : Set.range val = {x | x ∈ rows} := by
    ext z
    change (∃ w : seedVertices p q, f w.val = z) ↔ z ∈ rows
    rw [← hf, List.mem_map]
    constructor
    · rintro ⟨w, he⟩
      exact ⟨w.val, w.property, he⟩
    · rintro ⟨w, hw, he⟩
      exact ⟨⟨w, hw⟩, he⟩
  have hCover (e : Sym2 V) (he : e ∈ p.edges ++ q.edges) :
      ∃ old : (G.induce (seedVertices p q)).edgeSet, (liftEdge old).val = e := by
    revert he
    refine e.inductionOn ?_
    intro u v he
    have hEnds (w : V) (hw : w ∈ s(u, v)) : w ∈ seedVertices p q := by
      rcases List.mem_append.mp he with hp' | hq'
      · exact List.mem_append_left _ (p.mem_support_of_mem_edges hp' hw)
      · exact branch_support_subset_seedVertices p q hA (q.mem_support_of_mem_edges hq' hw)
    let u' : seedVertices p q := ⟨u, hEnds u (by simp)⟩
    let v' : seedVertices p q := ⟨v, hEnds v (by simp)⟩
    exact ⟨⟨s(u', v'), (seedVertices_adj_iff hG p q hA u' v').mpr he⟩, rfl⟩
  have hColRange :
      Set.range (fun e : (G.induce (seedVertices p q)).edgeSet => edgeSum val e.val) =
        {x | x ∈ pathColours pathRows ++ extraCols} := by
    ext z
    change (∃ e : (G.induce (seedVertices p q)).edgeSet, edgeSum val e.val = z) ↔
      z ∈ pathColours pathRows ++ extraCols
    rw [← hMapEdges, List.mem_map]
    constructor
    · rintro ⟨f', hf'⟩
      exact ⟨(liftEdge f').val, hLift f', (hColour f').symm.trans hf'⟩
    · rintro ⟨f', hf', he⟩
      obtain ⟨old, hold⟩ := hCover f' hf'
      exact ⟨old, (hColour old).trans (hold.symm ▸ he)⟩
  refine ⟨⟨hub_mem_seedVertices_left p q, hub_mem_seedVertices_right p q, val, hInj, hDistinct,
    hZero, hOne, seed.radius_pos, seed.direction, ?_⟩⟩
  rw [hRowRange, hColRange]
  exact seed.flow

end HarmoniousTrees.TwoShift
