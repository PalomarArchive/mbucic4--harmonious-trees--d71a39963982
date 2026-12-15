module

public import HarmoniousTrees.Compact.PartialRows

@[expose] public section

/-! A fully restored partial table certifies the induced graph on its
assigned vertices, with the exact omitted integer colour. -/

namespace HarmoniousTrees.Compact.PartialRows

variable {V : Type*} [DecidableEq V] [Finite V] {T : SimpleGraph V} {root : V} {parent : V → V}

def retained (P : PartialRows parent root) : Set V := {v | v ∈ P.used}

theorem to_induced_integer_labelling (hT : T.IsTree) (O : RootedOrientation T root)
    (P : PartialRows parent root) (hParent : ∀ v : {v : V // v ≠ root}, parent v.val = O.parent v)
    (hTemp : P.temporary = ∅) {missing : ℤ} (hBalanced : P.Balanced missing) :
    let label (v : P.retained) := P.value v.val
    Function.Injective label ∧ IsRootedIntegerLabelling (T.induce P.retained) ⟨root,P.root_used⟩ label ∧
      missing ∈ Set.range label ∧
      Set.range (fun e : (T.induce P.retained).edgeSet => edgeSum label e.val) =
        Set.range label \ {missing} := by
  classical
  let L (v : P.retained) := P.value v.val
  let H := T.induce P.retained
  let verts : List P.retained := P.used.attach.map (fun w => ⟨w.val,w.property⟩)
  let toVertex (v : {v : V // v ∈ P.children}) : P.retained := by
    have hv : v.val ∈ P.used.filter (fun w : V => decide (w ≠ root)) := v.property
    exact ⟨v.val,(List.mem_filter.mp hv).1⟩
  let toChild (v : {v : V // v ∈ P.children}) : {v : V // v ≠ root} := by
    have hv : v.val ∈ P.used.filter (fun w : V => decide (w ≠ root)) := v.property
    exact ⟨v.val,of_decide_eq_true (List.mem_filter.mp hv).2⟩
  let toParent (v : {v : V // v ∈ P.children}) : P.retained := by
    let child := toChild v
    have hu : child.val ∈ P.used := (toVertex v).property
    have hUse : parent child.val ∈ P.used :=
      P.parent_used _ hu child.property (by simp [hTemp])
    have hNeighbour : O.parent child ∈ P.retained := hParent child ▸ hUse
    exact ⟨O.parent child,hNeighbour⟩
  let toEdge (v : {v : V // v ∈ P.children}) : H.edgeSet :=
    ⟨s(toVertex v,toParent v),O.adjacent (toChild v)⟩
  let edges := P.children.attach.map toEdge
  have hVerts (v : P.retained) : v ∈ verts :=
    List.mem_map.mpr ⟨⟨v.val,v.property⟩,List.mem_attach _ _,Subtype.ext rfl⟩
  have hEdges (e : H.edgeSet) : e ∈ edges := by
    let embed := (SimpleGraph.Embedding.induce (G := T) P.retained).toHom.mapEdgeSet
    have go (a b : P.retained) (hab : H.Adj a b) : (⟨s(a,b),hab⟩ : H.edgeSet) ∈ edges := by
      obtain ⟨child,hEdge⟩ := (O.edgeEquiv hT).surjective (embed ⟨s(a,b),hab⟩)
      have hEq : s(child.val,O.parent child) = s(a.val,b.val) := congrArg Subtype.val hEdge
      rcases (Sym2.mk_eq_mk_iff (p := (child.val,O.parent child))
        (q := (a.val,b.val))).mp hEq with he | he
      · have hV : child.val = a.val := congrArg Prod.fst he
        have hP : O.parent child = b.val := congrArg Prod.snd he
        have hChild : child.val ∈ P.children :=
          List.mem_filter.mpr ⟨hV.symm ▸ a.property,decide_eq_true child.property⟩
        refine List.mem_map.mpr ⟨⟨child.val,hChild⟩,List.mem_attach _ _,?_⟩
        apply Subtype.ext
        change s(toVertex ⟨child.val,hChild⟩,toParent ⟨child.val,hChild⟩) = s(a,b)
        have hA : toVertex ⟨child.val,hChild⟩ = a := Subtype.ext hV
        have hB : toParent ⟨child.val,hChild⟩ = b := Subtype.ext hP
        rw [hA,hB]
      · have hV : child.val = b.val := congrArg Prod.fst he
        have hP : O.parent child = a.val := congrArg Prod.snd he
        have hChild : child.val ∈ P.children :=
          List.mem_filter.mpr ⟨hV.symm ▸ b.property,decide_eq_true child.property⟩
        refine List.mem_map.mpr ⟨⟨child.val,hChild⟩,List.mem_attach _ _,?_⟩
        apply Subtype.ext
        change s(toVertex ⟨child.val,hChild⟩,toParent ⟨child.val,hChild⟩) = s(a,b)
        have hA : toVertex ⟨child.val,hChild⟩ = b := Subtype.ext hV
        have hB : toParent ⟨child.val,hChild⟩ = a := Subtype.ext hP
        rw [hA,hB,Sym2.eq_swap]
    rcases e with ⟨e,he⟩
    revert he
    exact e.inductionOn fun a b he => go a b he
  have hLabels : verts.map L = P.rows.map Prod.snd := by
    simp only [verts,L,List.map_map,Function.comp_def]
    rw [List.attach_map_val]
    exact map_rowLabel P.keys_nodup
  have hGraphCols : edges.map (fun e => edgeSum L e.val) = P.colours := by
    rw [colours,← List.attach_map_subtype_val P.children]
    simp only [edges,List.map_map,Function.comp_def]
    apply List.map_congr_left
    intro v _
    have hv : v.val ∈ P.used.filter (fun w : V => decide (w ≠ root)) := v.property
    let w : {v : V // v ≠ root} := ⟨v.val,of_decide_eq_true (List.mem_filter.mp hv).2⟩
    change P.value v.val + P.value (O.parent w) = P.colour v.val
    rw [← hParent w]
    simp [colour,hTemp,w]
  have hPerm : (missing :: edges.map (fun e => edgeSum L e.val)).Perm (verts.map L) := by
    rwa [hLabels,hGraphCols]
  have hL : (verts.map L).Nodup := hLabels.symm ▸ P.values_nodup
  obtain ⟨hInj,hExact,hMissing,hNot⟩ := rootedInteger_of_colour_permutation
    (⟨root,P.root_used⟩ : P.retained) L P.root_value verts edges missing hVerts hEdges hL hPerm
  refine ⟨hInj,hExact,hMissing,?_⟩
  ext x
  constructor
  · rintro ⟨e,rfl⟩
    refine ⟨?_,hNot e.val e.property⟩
    obtain ⟨v,_,he⟩ := List.mem_map.mp (hPerm.mem_iff.mp
      (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨e,hEdges e,rfl⟩)))
    exact ⟨v,he⟩
  · rintro ⟨⟨v,rfl⟩,hne⟩
    have hx := hPerm.mem_iff.mpr (List.mem_map.mpr ⟨v,hVerts v,rfl⟩)
    obtain ⟨e,_,he⟩ := List.mem_map.mp ((List.mem_cons.mp hx).resolve_left hne)
    exact ⟨e,he⟩

end HarmoniousTrees.Compact.PartialRows
