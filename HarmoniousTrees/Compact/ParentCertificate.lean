module

public import HarmoniousTrees.RootedCertificates
public import HarmoniousTrees.RootedOrientation

@[expose] public section

/-! An arithmetic parent-row certificate yields the exact integer graph
labelling needed before the final hub-leaf rotations. -/

namespace HarmoniousTrees.Compact

variable {V : Type*} [Finite V] {G : SimpleGraph V} {root : V}

theorem integer_of_parent_permutation (hG : G.IsTree) (O : RootedOrientation G root)
    (label : V → ℤ) (hZero : label root = 0) (vertices : List V)
    (children : List {v : V // v ≠ root}) (missing : ℤ)
    (hCover : ∀ v, v ∈ vertices) (hChildren : ∀ v, v ∈ children)
    (hNodup : (vertices.map label).Nodup)
    (hBalance : (missing :: children.map (fun v => label v.val+label (O.parent v))).Perm
      (vertices.map label)) :
    Function.Injective label ∧ IsRootedIntegerLabelling G root label ∧
      missing ∈ Set.range label ∧
      Set.range (fun e : G.edgeSet => edgeSum label e.val) = Set.range label \ {missing} := by
  let edges := children.map O.edgeFromChild
  have hEdges (e : G.edgeSet) : e ∈ edges := by
    obtain ⟨v,hv⟩ := (O.edgeEquiv hG).surjective e
    exact List.mem_map.mpr ⟨v,hChildren v,hv⟩
  have hColours : edges.map (fun e => edgeSum label e.val) =
      children.map (fun v => label v.val+label (O.parent v)) := by
    rw [List.map_map]
    rfl
  have hPerm : (missing :: edges.map (fun e => edgeSum label e.val)).Perm
      (vertices.map label) := hColours ▸ hBalance
  obtain ⟨hInj,hLab,hMissing,hGap⟩ := rootedInteger_of_colour_permutation root label hZero
    vertices edges missing hCover hEdges hNodup hPerm
  refine ⟨hInj,hLab,hMissing,?_⟩
  ext x
  constructor
  · rintro ⟨e,rfl⟩
    refine ⟨?_,hGap e.val e.property⟩
    obtain ⟨v,_,he⟩ := List.mem_map.mp (hPerm.mem_iff.mp
      (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨e,hEdges e,rfl⟩)))
    exact ⟨v,he⟩
  · rintro ⟨⟨v,rfl⟩,hne⟩
    have hx := hPerm.mem_iff.mpr (List.mem_map.mpr ⟨v,hCover v,rfl⟩)
    have h := (List.mem_cons.mp hx).resolve_left hne
    obtain ⟨e,_,he⟩ := List.mem_map.mp h
    exact ⟨e,he⟩

end HarmoniousTrees.Compact
