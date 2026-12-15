module

public import HarmoniousTrees.SingleBranchReduction
public import HarmoniousTrees.RootedCertificates
public import HarmoniousTrees.BranchShapes
public import HarmoniousTrees.BranchSchedule
public import HarmoniousTrees.ExtremeSchedule

@[expose] public section

/-!
The alternating-extreme construction on an actual rooted tree with one
nontrivial child at the vertex below the root.
-/

namespace HarmoniousTrees

open RootedOrientation ShallowBranches RootedChains

private theorem ofFn_getD_eq {A : Type*} {n : ℕ} (rows : List A) (hLength : rows.length = n)
    (fallback : A) : (List.ofFn fun i : Fin n => rows[i.val]?.getD fallback) = rows := by
  apply List.ext_getElem
  · simp [hLength]
  · intro i _ hi
    rw [List.getElem_ofFn, List.getElem?_eq_getElem hi]
    rfl

/-- Assemble the verified extreme labelling on a branch and extra children of `p`. -/
theorem rootedInteger_of_shallow_one_chart {V : Type} [Finite V] {G : SimpleGraph V}
    (hG : G.IsTree) {g p : V} (hLeaf : IsLeafAt G g p)
    (O : RootedOrientation (belowLeaf G g) (belowLeafRoot hLeaf))
    (b : O.Branch) {n : ℕ} (hn : 0 < n) (C : O.IndexedBranch b n)
    (hOutside : ∀ v : {x : V // x ≠ g}, ∀ h : v ≠ belowLeafRoot hLeaf,
      O.branchOf ⟨v, h⟩ ≠ b → O.parent ⟨v, h⟩ = belowLeafRoot hLeaf) :
    ∃ label : V → ℤ, IsRootedIntegerLabelling G g label := by
  classical
  let W := {x : V // x ≠ g}
  let pOld := belowLeafRoot hLeaf
  let OldChildren := {x : W // x ≠ pOld}
  let Other := {v : OldChildren // O.branchOf v ≠ b}
  let : Fintype Other := Fintype.ofFinite _
  let rankOther := Fintype.equivFin Other
  let m := Fintype.card Other
  let slots := relativeSlots 1 C.indices
  have hSlots : ValidSlots 1 slots := relativeSlots_valid C.indices_valid
  have hLength : slots.length = n := by simp [slots, IndexedBranch.indices]
  let run := extremeRun 0 1 [-1] slots
  let centre := run.high + 1
  let branchRows := (-1 : ℤ) :: run.rows
  let otherRows := negativeLeaves centre run.depth m
  let branchValue (i : Fin (n + 1)) := branchRows[i.val]?.getD 0
  let otherValue (i : Fin m) := otherRows[i.val]?.getD 0
  let oldLabel (v : W) : ℤ := if hpv : v ≠ pOld then
    if hb : O.branchOf ⟨v, hpv⟩ = b then branchValue (C.vertex.symm ⟨⟨v, hpv⟩, hb⟩)
    else otherValue (rankOther ⟨⟨v, hpv⟩, hb⟩)
    else centre
  let label (v : V) : ℤ := if hv : v ≠ g then oldLabel ⟨v, hv⟩ else 0
  have hRoot : label g = 0 := by simp [label]
  have hCentre : label p = centre := by
    have hp : p ≠ g := hLeaf.ne.symm
    have he : (⟨p, hp⟩ : W) = pOld := rfl
    simp [label, oldLabel, hp, he]
  let bv (i : Fin (n + 1)) : W := (C.vertex i).val.val
  let ov (i : Fin m) : W := (rankOther.symm i).val.val
  have hBranchLab (i : Fin (n + 1)) : label (bv i).val = branchValue i := by
    unfold label
    rw [dite_eq_left (bv i).property]
    change oldLabel (bv i) = _
    unfold oldLabel
    rw [dite_eq_left (C.vertex i).val.property, dite_eq_left (C.vertex i).property]
    change branchValue (C.vertex.symm (C.vertex i)) = _
    rw [Equiv.symm_apply_apply]
  have hOtherLab (i : Fin m) : label (ov i).val = otherValue i := by
    unfold label
    rw [dite_eq_left (ov i).property]
    change oldLabel (ov i) = _
    unfold oldLabel
    rw [dite_eq_left (rankOther.symm i).val.property, dite_eq_right (rankOther.symm i).property]
    change otherValue (rankOther (rankOther.symm i)) = _
    rw [Equiv.apply_symm_apply]
  let embed := (SimpleGraph.Embedding.induce (G := G) {v | v ≠ g}).toHom.mapEdgeSet
  let branchEdge (i : Fin (n + 1)) := embed (O.edgeFromChild (C.vertex i).val)
  let otherEdge (i : Fin m) := embed (O.edgeFromChild (rankOther.symm i).val)
  let firstEdge : G.edgeSet := ⟨s(g, p), hLeaf.1⟩
  let vertices := g :: p :: ((List.ofFn fun i => (bv i).val) ++ List.ofFn fun i => (ov i).val)
  let edges := firstEdge :: (List.ofFn branchEdge ++ List.ofFn otherEdge)
  have hVertices : ∀ v, v ∈ vertices := by
    intro v
    by_cases hvg : v = g
    · simp [vertices, hvg]
    by_cases hvp : (⟨v, hvg⟩ : W) = pOld
    · have h : v = p := congrArg Subtype.val hvp
      simp [vertices, h]
    let w : OldChildren := ⟨⟨v, hvg⟩, hvp⟩
    by_cases hb : O.branchOf w = b
    · obtain ⟨i, hi⟩ := C.vertex.surjective ⟨w, hb⟩
      have he : (bv i).val = v := congrArg (fun a : O.BranchVertex b => a.val.val.val) hi
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_append.mpr (Or.inl (List.mem_ofFn.mpr ⟨i, he⟩))))
    · have he : ⟨w, hb⟩ ∈ Set.range rankOther.symm := by exact ⟨rankOther ⟨w, hb⟩, by simp⟩
      obtain ⟨i, hi⟩ := he
      have hv : (ov i).val = v := congrArg (fun a : Other => a.val.val.val) hi
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_append.mpr (Or.inr (List.mem_ofFn.mpr ⟨i, hv⟩))))
  have hEdges : ∀ e : G.edgeSet, e ∈ edges := by
    intro e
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
      obtain ⟨w, hw, _⟩ := O.edge_is_parent_edge (belowLeaf_isTree hG hLeaf) oldEdge
      have hEmb : embed oldEdge = (⟨s(a, c), he⟩ : G.edgeSet) := rfl
      rw [← hEmb, ← hw]
      apply List.mem_cons_of_mem
      by_cases hb : O.branchOf w = b
      · obtain ⟨i, hi⟩ := C.vertex.surjective ⟨w, hb⟩
        exact List.mem_append.mpr (Or.inl (List.mem_ofFn.mpr ⟨i, by
          change embed (O.edgeFromChild (C.vertex i).val) = _
          rw [hi]⟩))
      · let u : Other := ⟨w, hb⟩
        exact List.mem_append.mpr (Or.inr (List.mem_ofFn.mpr ⟨rankOther u, by
          change embed (O.edgeFromChild (rankOther.symm (rankOther u)).val) = _
          rw [Equiv.symm_apply_apply]⟩))
    rcases e with ⟨e, he⟩
    revert he
    refine e.inductionOn ?_
    intro a c he
    exact hGo he
  have hBranchLength : branchRows.length = n + 1 := by simp [branchRows, run, hLength]
  have hOtherLength : otherRows.length = m := negativeLeaves_length _ _ _
  have hVertexRows : vertices.map label = 0 :: centre :: (branchRows ++ otherRows) := by
    simp only [vertices, List.map_cons, List.map_append, hRoot, hCentre]
    have hvB : (List.ofFn fun i => (bv i).val).map label = branchRows := by
      rw [List.map_ofFn]
      change (List.ofFn fun i => label (bv i).val) = _
      simp_rw [hBranchLab]
      exact ofFn_getD_eq _ hBranchLength 0
    have hvL : (List.ofFn fun i => (ov i).val).map label = otherRows := by
      rw [List.map_ofFn]
      change (List.ofFn fun i => label (ov i).val) = _
      simp_rw [hOtherLab]
      exact ofFn_getD_eq _ hOtherLength 0
    rw [hvB, hvL]
  have hFirstEdge : edgeSum label firstEdge.val = centre := by
    change label g + label p = centre
    rw [hRoot, hCentre, zero_add]
  have hBranchRootColour : edgeSum label (branchEdge 0).val = run.high := by
    have hp : O.parent (C.vertex 0).val = pOld := by rw [C.first]; exact b.property
    change label (bv 0).val + label (O.parent (C.vertex 0).val).val = _
    rw [hBranchLab, hp]
    change branchValue 0 + label p = _
    rw [hCentre]
    change (-1 : ℤ) + (run.high + 1) = run.high
    omega
  have hBranchProper (i : Fin n) : edgeSum label (branchEdge i.succ).val =
      branchValue i.succ + branchValue (C.parentIndex i) := by
    change label (bv i.succ).val + label (O.parent (C.vertex i.succ).val).val = _
    rw [← C.parentVertex i, hBranchLab, hBranchLab]
  have hBranchColours : (List.ofFn branchEdge).map (fun e => edgeSum label e.val) =
      run.high :: run.colours := by
    rw [List.map_ofFn, List.ofFn_succ]
    change edgeSum label (branchEdge 0).val :: List.ofFn (fun i : Fin n => edgeSum label (branchEdge i.succ).val) = _
    rw [hBranchRootColour]
    congr 1
    simp only [hBranchProper]
    have hCalc := extremeRun_chronological_edges 0 1 ([-1] : List Int) C.indices_valid
    change run.colours = run.rows.zipWith (· + ·) (C.indices.map fun i => branchRows[i]?.getD 0) at hCalc
    rw [hCalc]
    apply List.ext_getElem
    · simp [run, hLength, IndexedBranch.indices]
    · intro i hi _
      have hi' : i < n := by simpa using hi
      rw [← Option.some_inj, ← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem,
        List.getElem?_zipWith, List.getElem?_map]
      have hRow : i < run.rows.length := by simpa [run, hLength] using hi'
      simp [branchValue, branchRows, IndexedBranch.indices, hi', List.getElem?_eq_getElem hRow]
  have hOtherColours : (List.ofFn otherEdge).map (fun e => edgeSum label e.val) =
      negativeColours centre run.depth m := by
    rw [negative_colours_are_edge_sums, List.map_ofFn]
    have heq (i : Fin m) : edgeSum label (otherEdge i).val = otherValue i + centre := by
      change label (ov i).val + label (O.parent (rankOther.symm i).val).val = _
      rw [hOutside _ _ (rankOther.symm i).property, hOtherLab]
      exact congrArg (otherValue i + ·) hCentre
    change List.ofFn (fun i => edgeSum label (otherEdge i).val) = otherRows.map (· + centre)
    simp only [heq]
    change List.ofFn ((· + centre) ∘ otherValue) = _
    rw [← List.map_ofFn, ofFn_getD_eq _ hOtherLength 0]
  have hEdgeRows : edges.map (fun e => edgeSum label e.val) =
      centre :: run.high :: (run.colours ++ negativeColours centre run.depth m) := by
    simp only [edges, List.map_cons, hFirstEdge, List.map_append, hBranchColours, hOtherColours,
      List.cons_append]
  have hAlgo : (0 :: centre :: (branchRows ++ otherRows)).Nodup ∧
      (-(run.depth + (m : ℤ) * centre) :: centre :: run.high ::
        (run.colours ++ negativeColours centre run.depth m)).Perm (0 :: centre :: (branchRows ++ otherRows)) := by
    cases hs : slots with
    | nil => have := hLength; rw [hs] at this; simp at this; omega
    | cons s ss =>
      have ht : ValidSlots 1 (s :: ss) := hs ▸ hSlots
      simpa only [run, centre, branchRows, otherRows, hs, List.cons_append] using shallow_one_nonleaf s ss m ht
  rw [← hVertexRows, ← hEdgeRows] at hAlgo
  obtain ⟨_, hLab, _, _⟩ := rootedInteger_of_colour_permutation g label hRoot vertices edges
    (-(run.depth + (m : ℤ) * centre)) hVertices hEdges hAlgo.1 hAlgo.2
  exact ⟨label, hLab⟩

/-- The graph-level shallow case with one nontrivial branch at the first vertex. -/
theorem rootedBelowLeaf_one : RootedBelowLeafCompletion 1 := by
  classical
  intro V _ G hG g p hLeaf hCount
  let H := belowLeaf G g
  let r := belowLeafRoot hLeaf
  have hTree := belowLeaf_isTree hG hLeaf
  let O := RootedOrientation.ofTree hTree r
  obtain ⟨u, hu⟩ := Set.ncard_eq_one.mp hCount
  have hMem : u ∈ nontrivialBranchRoots H r := by rw [hu]; simp
  let u' : {v // v ≠ r} := ⟨u, (show H.Adj u r from hMem.1).ne⟩
  let b : O.Branch := ⟨u', O.parent_eq_root_of_adj u' hMem.1⟩
  let : Fintype (O.BranchVertex b) := Fintype.ofFinite _
  have hSize : 1 < Fintype.card (O.BranchVertex b) := Fintype.one_lt_card_iff_nontrivial.mpr
    (branch_nontrivial_of_nonleaf hTree O b hMem.2)
  let n := Fintype.card (O.BranchVertex b) - 1
  have hn : 0 < n := by dsimp [n]; omega
  let C := O.indexedBranch b n (by dsimp [n]; omega)
  apply rootedInteger_of_shallow_one_chart hG hLeaf O b hn C
  intro v hv hOutside
  let w : {x // x ≠ r} := ⟨v, hv⟩
  let bb := O.branchOf w
  have hbAdj : H.Adj bb.val.val r := by
    simpa [bb.property] using O.adjacent bb.val
  have hbLeaf : IsLeafAt H bb.val.val r := by
    by_contra hNot
    have hIn : bb.val.val ∈ nontrivialBranchRoots H r := ⟨hbAdj, hNot⟩
    have he : bb.val.val = u := by rw [hu] at hIn; exact hIn
    exact hOutside (Subtype.ext (Subtype.ext he))
  have hEq := O.branch_vertex_eq_of_leafRoot bb hbLeaf (⟨w, rfl⟩ : O.BranchVertex bb)
  have hw : w = bb.val := congrArg (fun v : O.BranchVertex bb => v.val) hEq
  exact (congrArg O.parent hw).trans bb.property

/-- The only unhandled rooted cores have two branches at the root or just below it. -/
theorem rootedInteger_of_two_core_cases (hCoreTwo : RootedCoreCompletion 2)
    (hBelowTwo : RootedBelowLeafCompletion 2) : RootedIntegerTheorem :=
  rootedInteger_of_single_and_two_branch_cores
    (single_branch_core_of_two_remaining_degrees rootedBelowLeaf_one hBelowTwo) hCoreTwo

end HarmoniousTrees
