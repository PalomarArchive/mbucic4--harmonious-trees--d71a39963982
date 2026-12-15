module

public import HarmoniousTrees.BranchSchedule
public import HarmoniousTrees.IntegerLeafRestore

@[expose] public section

/-!
The graph-level construction of `lem:three-branches` for the integer labelling
of a rooted tree. Chains are assembled using the actual incidence of the tree.
-/

namespace HarmoniousTrees

open RootedChains RootedOrientation

private def flattenIndexed {A : Type*} {k : ℕ} {size : Fin k → ℕ}
    (value : (Σ i, Fin (size i)) → A) : List A :=
  (List.ofFn fun i => List.ofFn fun j => value ⟨i, j⟩).flatten

private theorem mem_flattenIndexed {A : Type*} {k : ℕ} {size : Fin k → ℕ}
    {value : (Σ i, Fin (size i)) → A} {x : A} :
    x ∈ flattenIndexed value ↔ ∃ p, value p = x := by
  rw [flattenIndexed, List.mem_flatten]
  constructor
  · rintro ⟨block, hBlock, hx⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hBlock
    obtain ⟨j, hj⟩ := List.mem_ofFn.mp hx
    exact ⟨⟨i, j⟩, hj⟩
  · rintro ⟨⟨i, j⟩, rfl⟩
    exact ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, List.mem_ofFn.mpr ⟨j, rfl⟩⟩

private theorem injective_of_nodup_flattenIndexed {A : Type*} {k : ℕ} {size : Fin k → ℕ}
    {value : (Σ i, Fin (size i)) → A} (h : (flattenIndexed value).Nodup) : Function.Injective value := by
  let blocks (i : Fin k) := List.ofFn fun j => value ⟨i, j⟩
  obtain ⟨hBlock, hDisj⟩ := List.nodup_flatten.mp h
  have cross {i j : Fin k} (hij : i < j) : (blocks i).Disjoint (blocks j) := by
    have hAt := List.pairwise_iff_getElem.mp hDisj i.val j.val
      (by simp) (by simp) hij
    simpa [blocks, List.getElem_ofFn] using hAt
  rintro ⟨i, x⟩ ⟨j, y⟩ hEq
  by_cases hij : i = j
  · subst j
    have hN := hBlock (blocks i) (List.mem_ofFn.mpr ⟨i, rfl⟩)
    have hx : x.val < (blocks i).length := by simp [blocks]
    have hy : y.val < (blocks i).length := by simp [blocks]
    have hGet : (blocks i)[x.val] = (blocks i)[y.val] := by simpa [blocks, List.getElem_ofFn] using hEq
    have hxy : x = y := Fin.ext (hN.getElem_inj_iff.mp hGet)
    subst y
    rfl
  · have hx : value ⟨i, x⟩ ∈ blocks i := List.mem_ofFn.mpr ⟨x, rfl⟩
    have hy : value ⟨j, y⟩ ∈ blocks j := List.mem_ofFn.mpr ⟨y, rfl⟩
    rcases lt_or_gt_of_ne hij with hLt | hGt
    · exact (List.disjoint_left.mp (cross hLt) hx (hEq.symm ▸ hy)).elim
    · exact (List.disjoint_left.mp (cross hGt) hy (hEq ▸ hx)).elim

/-- A rooted tree with at least three indexed nontrivial branches has injective labels. -/
theorem rootedInteger_of_indexed_many_branches {V : Type} [Finite V] {G : SimpleGraph V}
    (hG : G.IsTree) {g : V} (O : RootedOrientation G g) {k : ℕ} (hk : 3 ≤ k + 1)
    (branch : Fin (k + 1) ≃ O.Branch) (n : Fin (k + 1) → ℕ) (hn : ∀ i, 0 < n i)
    (C : ∀ i, O.IndexedBranch (branch i) (n i)) :
    ∃ label : V → ℤ, Function.Injective label ∧ IsRootedIntegerLabelling G g label ∧
      ∀ e ∈ G.edgeSet, edgeSum label e ≠ 0 := by
  classical
  let first (i : Fin (k + 1)) := (C i).shifts.headD RootedChains.root
  let rest (i : Fin (k + 1)) := (C i).shifts.tail
  have hShifts (i) : first i :: rest i = (C i).shifts := by
    have hne : (C i).shifts ≠ [] := by
      intro he
      have hLen := (C i).shifts_length
      rw [he] at hLen
      exact (Nat.ne_of_gt (hn i)) hLen.symm
    cases hs : (C i).shifts with
    | nil => exact (hne hs).elim
    | cons x xs => simp [first, rest, hs]
  have hEarlier (i) : EarlierParents [RootedChains.root] start (first i :: rest i) := by
    rw [hShifts]
    exact (C i).shifts_earlier
  obtain ⟨lab, hAdd, hRows, hNonzero, hPerm⟩ := many_rooted_branches hk first rest hEarlier
  let position := (Σ i : Fin (k + 1), Fin (n i + 1))
  let vertex : position ≃ {v : V // v ≠ g} :=
    (Equiv.sigmaCongr branch (fun i => (C i).vertex)).trans (Equiv.sigmaFiberEquiv O.branchOf)
  let value (p : position) := lab p.1 ((C p.1).coeffAt p.2)
  let label (v : V) : ℤ := if hv : v ≠ g then value (vertex.symm ⟨v, hv⟩) else 0
  have hLabelRoot : label g = 0 := by simp [label]
  have hLabel (p : position) : label (vertex p).val = value p := by
    unfold label
    rw [dite_eq_left (vertex p).property]
    change value (vertex.symm (vertex p)) = _
    rw [Equiv.symm_apply_apply]
  have hRowBlocks (i : Fin (k + 1)) :
      List.ofFn (fun j => value ⟨i, j⟩) =
        (RootedChains.root :: labels plus start (first i :: rest i)).map (lab i) := by
    rw [hShifts]
    change List.ofFn (lab i ∘ (C i).coeffAt) = (C i).coefficientRows.map (lab i)
    rw [← List.map_ofFn, (C i).coefficients_in_order]
  have hRowsEq : flattenIndexed value =
      (List.ofFn fun i => (RootedChains.root :: labels plus start (first i :: rest i)).map (lab i)).flatten :=
    congrArg List.flatten (congrArg List.ofFn (funext hRowBlocks))
  have hValueInj := injective_of_nodup_flattenIndexed (hRowsEq ▸ hRows)
  have hValueNZ (p : position) : value p ≠ 0 :=
    hNonzero _ (hRowsEq ▸ mem_flattenIndexed.mpr ⟨p, rfl⟩)
  have hLabelNZ (v : {v : V // v ≠ g}) : label v.val ≠ 0 := by
    obtain ⟨p, rfl⟩ := vertex.surjective v
    rw [hLabel]
    exact hValueNZ p
  have hInj : Function.Injective label := by
    intro u v hEq
    by_cases hu : u = g
    · by_contra hnuv
      have hv : v ≠ g := by intro hv; exact hnuv (hu.trans hv.symm)
      exact hLabelNZ ⟨v, hv⟩ (hEq.symm.trans (by simpa [hu] using hLabelRoot))
    · by_cases hv : v = g
      · exact (hLabelNZ ⟨u, hu⟩ (hEq.trans (by simpa [hv] using hLabelRoot))).elim
      · simp only [label, dite_eq_left hu, dite_eq_left hv] at hEq
        exact congrArg Subtype.val (vertex.symm.injective (hValueInj hEq))
  let edge : position ≃ G.edgeSet := vertex.trans (O.edgeEquiv hG)
  let colour (p : position) := edgeSum label (edge p).val
  have hColourRoot (i : Fin (k + 1)) : colour ⟨i, 0⟩ = lab i RootedChains.root := by
    have hp : O.parent (vertex ⟨i, 0⟩) = g := by
      change O.parent ((C i).vertex 0).val = g
      rw [(C i).first]
      exact (branch i).property
    change label (vertex ⟨i, 0⟩).val + label (O.parent (vertex ⟨i, 0⟩)) = _
    rw [hLabel, hp, hLabelRoot, add_zero]
    exact congrArg (lab i) ((C i).coeffAt_root)
  have hColourProper (i : Fin (k + 1)) (j : Fin (n i)) : colour ⟨i, j.succ⟩ =
      lab i (plus ((C i).coeffAt j.succ) ((C i).coeffAt ((C i).parentIndex j))) := by
    have hp : (vertex ⟨i, (C i).parentIndex j⟩).val = O.parent (vertex ⟨i, j.succ⟩) :=
      (C i).parentVertex j
    change label (vertex ⟨i, j.succ⟩).val + label (O.parent (vertex ⟨i, j.succ⟩)) = _
    rw [← hp, hLabel, hLabel]
    exact (hAdd i _ _).symm
  have hColourBlocks (i : Fin (k + 1)) : List.ofFn (fun j => colour ⟨i, j⟩) =
      lab i RootedChains.root :: colours Int.add (lab i start) ((first i :: rest i).map (lab i)) := by
    rw [List.ofFn_succ, hColourRoot, hShifts, map_chain_colours plus Int.add _ (hAdd i),
      (C i).properColours_in_order, List.map_ofFn]
    exact congrArg (List.cons (lab i RootedChains.root)) (congrArg List.ofFn (funext (hColourProper i)))
  have hColoursEq : flattenIndexed colour = (List.ofFn fun i =>
      lab i RootedChains.root :: colours Int.add (lab i start) ((first i :: rest i).map (lab i))).flatten :=
    congrArg List.flatten (congrArg List.ofFn (funext hColourBlocks))
  have hColourPerm : (flattenIndexed colour).Perm (flattenIndexed value) := by
    rw [hColoursEq, hRowsEq]
    exact hPerm
  have hColourInj := injective_of_nodup_flattenIndexed (hColourPerm.nodup_iff.mpr (hRowsEq ▸ hRows))
  have hColourNZ (e : Sym2 V) (he : e ∈ G.edgeSet) : edgeSum label e ≠ 0 := by
    obtain ⟨p, hp⟩ := edge.surjective ⟨e, he⟩
    obtain ⟨q, hq⟩ := mem_flattenIndexed.mp (hColourPerm.mem_iff.mp (mem_flattenIndexed.mpr ⟨p, rfl⟩))
    have heq : value q = edgeSum label e := by simpa [colour, hp] using hq
    exact fun h => hValueNZ q (heq.trans h)
  refine ⟨label, hInj, ⟨hLabelRoot, fun _ _ h => Or.inl (hInj h),
    fun u v _ _ hu hv => hInj (hu.trans hv.symm), ?_, ?_⟩, hColourNZ⟩
  · intro e he d hd hEq
    obtain ⟨p, hp⟩ := edge.surjective ⟨e, he⟩
    obtain ⟨q, hq⟩ := edge.surjective ⟨d, hd⟩
    have hpq : colour p = colour q := by simpa [colour, hp, hq] using hEq
    exact congrArg Subtype.val (hp.symm.trans ((congrArg edge (hColourInj hpq)).trans hq))
  · intro e he
    obtain ⟨p, hp⟩ := edge.surjective ⟨e, he⟩
    obtain ⟨q, hq⟩ := mem_flattenIndexed.mp (hColourPerm.mem_iff.mp (mem_flattenIndexed.mpr ⟨p, rfl⟩))
    exact ⟨(vertex q).val, (hLabel q).trans (by simpa [colour, hp] using hq)⟩

/-- A branch with a nonleaf root contains a proper descendant. -/
theorem branch_nontrivial_of_nonleaf {V : Type} [Finite V] {G : SimpleGraph V} (hG : G.IsTree)
    {g : V} (O : RootedOrientation G g) (b : O.Branch) (hb : ¬ IsLeafAt G b.val.val g) :
    Nontrivial (O.BranchVertex b) := by
  classical
  have hRootEdge := O.adjacent b.val
  rw [b.property] at hRootEdge
  have hAnother : ∃ a, G.Adj b.val.val a ∧ a ≠ g := by
    by_contra! h
    exact hb ⟨hRootEdge, h⟩
  obtain ⟨a, ha, haRoot⟩ := hAnother
  obtain ⟨w, hw, _⟩ := O.edge_is_parent_edge hG ⟨s(b.val.val, a), ha⟩
  have hw' : s(w.val, O.parent w) = s(b.val.val, a) := congrArg Subtype.val hw
  rcases (Sym2.mk_eq_mk_iff (p := (w.val, O.parent w)) (q := (b.val.val, a))).mp hw' with hw | hw
  · have hwRoot : w = b.val := Subtype.ext (congrArg Prod.fst hw)
    have hP : O.parent w = a := congrArg Prod.snd hw
    rw [hwRoot, b.property] at hP
    exact (haRoot hP.symm).elim
  · have hwA : w.val = a := congrArg Prod.fst hw
    have hwB : O.parent w = b.val.val := congrArg Prod.snd hw
    have hParent : O.parent w ≠ g := by rw [hwB]; exact b.val.property
    have hBranch : O.branchOf w = b := by
      rw [← O.branchOf_parent w hParent]
      have heq : (⟨O.parent w, hParent⟩ : {v : V // v ≠ g}) = b.val := Subtype.ext hwB
      rw [heq, O.branchOf_child]
    refine ⟨⟨O.branchRoot b, ⟨w, hBranch⟩, ?_⟩⟩
    intro hEq
    have heq : b.val.val = w.val := congrArg (fun v : O.BranchVertex b => v.val.val) hEq
    exact ha.ne (heq.trans hwA)

/-- The three-branch construction on a finite tree whose root has no leaf neighbours. -/
theorem rootedInteger_of_many_nontrivial_branches {V : Type} [Finite V] {G : SimpleGraph V}
    (hG : G.IsTree) {g : V} (O : RootedOrientation G g) (hCount : 3 ≤ Nat.card O.Branch)
    (hNonleaf : ∀ v, G.Adj v g → ¬ IsLeafAt G v g) :
    ∃ label : V → ℤ, Function.Injective label ∧ IsRootedIntegerLabelling G g label ∧
      ∀ e ∈ G.edgeSet, edgeSum label e ≠ 0 := by
  classical
  let : Fintype O.Branch := Fintype.ofFinite _
  let k := Nat.card O.Branch - 1
  have hk : 3 ≤ k + 1 := by dsimp [k]; omega
  have hCard : Fintype.card O.Branch = k + 1 := by rw [← Nat.card_eq_fintype_card]; dsimp [k]; omega
  let branch : Fin (k + 1) ≃ O.Branch := (Fintype.equivFinOfCardEq hCard).symm
  have hSize (i : Fin (k + 1)) : 1 < Nat.card (O.BranchVertex (branch i)) := by
    let : Fintype (O.BranchVertex (branch i)) := Fintype.ofFinite _
    have ha : G.Adj (branch i).val.val g := by
      simpa [(branch i).property] using O.adjacent (branch i).val
    have hnt := branch_nontrivial_of_nonleaf hG O (branch i) (hNonleaf _ ha)
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card_iff_nontrivial.mpr hnt
  let n (i : Fin (k + 1)) := Nat.card (O.BranchVertex (branch i)) - 1
  have hn (i) : 0 < n i := by have hi := hSize i; dsimp [n]; omega
  have C (i) : O.IndexedBranch (branch i) (n i) := by
    let : Fintype (O.BranchVertex (branch i)) := Fintype.ofFinite _
    apply O.indexedBranch
    rw [← Nat.card_eq_fintype_card]
    have hi := hSize i
    dsimp [n]
    omega
  exact rootedInteger_of_indexed_many_branches hG O hk branch n hn C

/-- Three nontrivial branches suffice even when trivial branches are present. -/
theorem rootedInteger_of_many_nonleaf_neighbours {V : Type} [Finite V] {G : SimpleGraph V}
    (hG : G.IsTree) (g : V)
    (hThree : 3 ≤ ({v | G.Adj v g ∧ ¬ IsLeafAt G v g} : Set V).ncard) :
    ∃ label : V → ℤ, Function.Injective label ∧ IsRootedIntegerLabelling G g label ∧
      ∀ e ∈ G.edgeSet, edgeSum label e ≠ 0 := by
  classical
  let S := leafNeighbours G g
  have hg : g ∉ S := fun h => h.ne rfl
  let kept : Set V := Sᶜ
  let gOld : kept := ⟨g, hg⟩
  let oldGraph := G.induce kept
  have hOldTree : oldGraph.IsTree :=
    induce_compl_leaves_isTree hG S ⟨g, hg⟩ (fun v hv => hv.subsingleton_neighborSet)
  let O := RootedOrientation.ofTree hOldTree gOld
  have hNoOldLeaves (v : kept) (hAdj : oldGraph.Adj v gOld) : ¬ IsLeafAt oldGraph v gOld := by
    intro hLeafOld
    have hAdj' : G.Adj v.val g := hAdj
    have hLeaf : IsLeafAt G v.val g := by
      refine ⟨hAdj', ?_⟩
      intro w hw
      have hw' : w ∉ S := by
        intro hws
        exact hAdj'.ne (hws.2 _ hw.symm)
      exact congrArg Subtype.val (hLeafOld.2 ⟨w, hw'⟩ hw)
    exact v.property hLeaf
  let neighbours := {v : V // G.Adj v g ∧ v ∉ S}
  let asBranch (v : neighbours) : O.Branch := by
    have hv : (⟨v.val, v.property.2⟩ : kept) ≠ gOld := fun he => v.property.1.ne (congrArg Subtype.val he)
    let w : {x : kept // x ≠ gOld} := ⟨⟨v.val, v.property.2⟩, hv⟩
    exact ⟨w, O.parent_eq_root_of_adj w v.property.1⟩
  let fromBranch (b : O.Branch) : neighbours := by
    have ha := O.adjacent b.val
    rw [b.property] at ha
    exact ⟨b.val.val.val, ha, b.val.val.property⟩
  let equiv : neighbours ≃ O.Branch :=
    ⟨asBranch, fromBranch, fun _ => Subtype.ext rfl, fun _ => Subtype.ext (Subtype.ext (Subtype.ext rfl))⟩
  have hBranchCount : 3 ≤ Nat.card O.Branch := (Nat.card_congr equiv) ▸ hThree
  obtain ⟨old, hOldInj, hOldLabel, hOldNZ⟩ :=
    rootedInteger_of_many_nontrivial_branches hOldTree O hBranchCount hNoOldLeaves
  obtain ⟨label, hLabel, hAgree, hPos, _⟩ :=
    restoreIntegerLeavesAtRoot S gOld (fun _ hv => hv) old hOldLabel
  have hUniqueZero (v : V) (hv : label v = 0) : v = g := by
    by_cases hvS : v ∈ S
    · exact ((hPos ⟨v, hvS⟩).ne' hv).elim
    · have he : old ⟨v, hvS⟩ = old gOld := (hAgree ⟨v, hvS⟩).symm.trans (hv.trans hOldLabel.1.symm)
      exact congrArg Subtype.val (hOldInj he)
  refine ⟨label, ?_, hLabel, ?_⟩
  · intro u v he
    rcases hLabel.2.1 u v he with heq | hZero
    · exact heq
    · exact (hUniqueZero u hZero).trans (hUniqueZero v (he.symm.trans hZero)).symm
  · intro e
    refine e.inductionOn ?_
    intro u v hAdj
    have hAdj' : G.Adj u v := hAdj
    by_cases hu : u ∈ S
    · obtain rfl := hu.2 v hAdj'
      rw [edgeSum_mk, hLabel.1, add_zero]
      exact (hPos ⟨u, hu⟩).ne'
    · by_cases hv : v ∈ S
      · obtain rfl := hv.2 u hAdj'.symm
        rw [edgeSum_mk, hLabel.1, zero_add]
        exact (hPos ⟨v, hv⟩).ne'
      · rw [edgeSum_mk, hAgree ⟨u, hu⟩, hAgree ⟨v, hv⟩]
        exact hOldNZ s(⟨u, hu⟩, ⟨v, hv⟩) hAdj'

end HarmoniousTrees
