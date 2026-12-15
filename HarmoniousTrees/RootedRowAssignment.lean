module

public import HarmoniousTrees.SingleBranchReduction
public import HarmoniousTrees.RootedCertificates
public import HarmoniousTrees.RootedOrientation

@[expose] public section

/-! Build an actual vertex labelling from a table of rows in a rooted construction. -/

namespace HarmoniousTrees

variable {V : Type*} {G : SimpleGraph V}

theorem lookup_row_of_mem [BEq V] [LawfulBEq V] {A : Type*} (rows : List (V × A))
    (hKeys : (rows.map Prod.fst).Nodup) {v : V} {a : A} (hRow : (v, a) ∈ rows) :
    rows.lookup v = some a := by
  induction rows with
  | nil => simp at hRow
  | cons r rs ih =>
    obtain ⟨x, b⟩ := r
    obtain ⟨hAbsent, hTail⟩ := List.nodup_cons.mp hKeys
    rcases List.mem_cons.mp hRow with h | h
    · cases h
      exact List.lookup_cons_self
    · have he : v ≠ x := by
        intro he
        subst x
        exact hAbsent (List.mem_map.mpr ⟨(v, a), h, rfl⟩)
      simp [List.lookup_cons, beq_eq_false_iff_ne.mpr he, ih hTail h]

/-- The value from the unique row for the requested vertex. -/
def rowLabel [BEq V] (rows : List (V × ℤ)) (v : V) : ℤ := (rows.lookup v).getD 0

theorem rowLabel_of_mem [BEq V] [LawfulBEq V] {rows : List (V × ℤ)}
    (hKeys : (rows.map Prod.fst).Nodup) {v : V} {a : ℤ} (hRow : (v, a) ∈ rows) :
    rowLabel rows v = a := by
  rw [rowLabel, lookup_row_of_mem rows hKeys hRow]
  rfl

theorem map_rowLabel [BEq V] [LawfulBEq V] {rows : List (V × ℤ)}
    (hKeys : (rows.map Prod.fst).Nodup) : (rows.map Prod.fst).map (rowLabel rows) = rows.map Prod.snd := by
  rw [List.map_map]
  apply List.map_congr_left
  intro r hr
  exact rowLabel_of_mem hKeys (show (r.1, r.2) ∈ rows by simpa using hr)

/-- To certify an integer labelling with a leaf root, enumerate incoming colours below its
neighbour and include the colour of the edge at the root. -/
theorem rootedInteger_of_belowLeaf_parent_certificate [Finite V] (hG : G.IsTree)
    {g p : V} (hLeaf : IsLeafAt G g p) (label : V → ℤ) (hRoot : label g = 0)
    (O : RootedOrientation (belowLeaf G g) (belowLeafRoot hLeaf))
    (vertices : List V) (hVertices : ∀ v, v ∈ vertices)
    (order : List {v : {x : V // x ≠ g} // v ≠ belowLeafRoot hLeaf})
    (hOrder : ∀ v, v ∈ order) (missing : ℤ) (hNodup : (vertices.map label).Nodup)
    (hPerm : (missing :: label p :: order.map (fun v => label v.val.val + label (O.parent v).val)).Perm
      (vertices.map label)) : IsRootedIntegerLabelling G g label := by
  let embed := (SimpleGraph.Embedding.induce (G := G) {v | v ≠ g}).toHom.mapEdgeSet
  let first : G.edgeSet := ⟨s(g, p), hLeaf.1⟩
  let edges := first :: order.map (fun v => embed (O.edgeFromChild v))
  have hEdges (e : G.edgeSet) : e ∈ edges := by
    have hGo {a c : V} (he : G.Adj a c) : (⟨s(a, c), he⟩ : G.edgeSet) ∈ edges := by
      by_cases ha : a = g
      · subst a
        obtain rfl := hLeaf.2 _ he
        exact List.mem_cons_self
      by_cases hc : c = g
      · subst c
        obtain rfl := hLeaf.2 _ he.symm
        exact List.mem_cons.mpr (Or.inl (Subtype.ext Sym2.eq_swap))
      let oldEdge : (belowLeaf G g).edgeSet := ⟨s(⟨a, ha⟩, ⟨c, hc⟩), he⟩
      obtain ⟨v, hv, _⟩ := O.edge_is_parent_edge (belowLeaf_isTree hG hLeaf) oldEdge
      exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨v, hOrder v, by rw [hv]; rfl⟩)
    rcases e with ⟨e, he⟩
    revert he
    exact e.inductionOn (fun a c he => hGo he)
  have hColours : edges.map (fun e => edgeSum label e.val) =
      label p :: order.map (fun v => label v.val.val + label (O.parent v).val) := by
    have hFirst : edgeSum label first.val = label p := by
      change label g + label p = _
      rw [hRoot, zero_add]
    simp only [edges, List.map_cons, hFirst, List.map_map]
    rfl
  exact (rootedInteger_of_colour_permutation g label hRoot vertices edges missing hVertices hEdges
    hNodup (by simpa only [hColours] using hPerm)).2.1

end HarmoniousTrees
