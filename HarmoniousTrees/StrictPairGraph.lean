module

public import HarmoniousTrees.StrictPairPartition
public import HarmoniousTrees.TwoChainGraph

@[expose] public section

/-!
Use the strict opposite-parent pairing to repeat zero at the neighbour of the
original root leaf.
-/

namespace HarmoniousTrees.RootedOrientation.StrictPairChart

open TwoRootedChains

variable {W : Type*} [Finite W] {H : SimpleGraph W} {p : W}
  {O : RootedOrientation H p} {u v : O.Branch}

noncomputable def chainTree (C : O.StrictPairChart u v) (block : Block) : O.ChainTree :=
  ⟨C.boundary block, C.order block, C.ordered block⟩

noncomputable def firstGroup (C : O.StrictPairChart u v) : O.ChainGroup where
  first := C.chainTree .leftFirst
  second := some (C.chainTree .rightFirst)
  nontrivial := by
    intro he
    obtain ⟨hLeft, hRight⟩ := List.append_eq_nil_iff.mp he
    exact C.first_group_nonempty.elim (fun h => h hLeft) (fun h => h hRight)

noncomputable def secondGroup (C : O.StrictPairChart u v) : O.ChainGroup where
  first := C.chainTree .rightSecond
  second := some (C.chainTree .leftSecond)
  nontrivial := by
    intro he
    obtain ⟨hRight, hLeft⟩ := List.append_eq_nil_iff.mp he
    exact C.second_group_nonempty.elim (fun h => h hLeft) (fun h => h hRight)

noncomputable def signedForest (C : O.StrictPairChart u v) (block : Block) : O.SignedForest where
  seeds := [(C.boundary block).val]
  order := C.order block
  parentOrder := (C.ordered block).asBoundary
  multiples := [1]
  length_eq := rfl
  positive := by simp

noncomputable def graph (C : O.StrictPairChart u v) (hStrict : C.pair.HasStrictWitness) : O.TwoChainGraph where
  e := C.signedForest .rightForest
  f := C.signedForest .leftForest
  first := C.firstGroup
  second := C.secondGroup
  strict := by
    rcases C.strict_orders hStrict with ⟨hLeft, hRight⟩ | ⟨hLeft, hRight⟩ | hLeft | hRight
    · exact Or.inr (Or.inr (Or.inl ⟨hLeft, hRight⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hRight, hLeft⟩))
    · exact Or.inr (Or.inl hLeft)
    · exact Or.inl hRight

def old (_ : O.StrictPairChart u v) : List {x : W // x ≠ p} := [u.val, v.val]

theorem graph_order_perm (C : O.StrictPairChart u v) (hStrict : C.pair.HasStrictWitness) :
    (C.old ++ (C.graph hStrict).order).Perm C.vertices := by
  let part : ℕ → List {x : W // x ≠ p}
    | 0 => [u.val]
    | 1 => [v.val]
    | 2 => [C.pair.leftFirst]
    | 3 => [C.pair.rightFirst]
    | 4 => [C.pair.leftSecond]
    | 5 => [C.pair.rightSecond]
    | 6 => C.order .leftForest
    | 7 => C.order .rightForest
    | 8 => C.order .leftFirst
    | 9 => C.order .rightFirst
    | 10 => C.order .leftSecond
    | _ => C.order .rightSecond
  have h : ([0, 1, 2, 3, 5, 4, 7, 8, 9, 6, 11, 10] : List ℕ).Perm
      [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] := by decide
  simpa [part, old, graph, TwoChainGraph.order, firstGroup, secondGroup, ChainGroup.roots,
    ChainGroup.proper, chainTree, signedForest, vertices, blocks, boundary, List.append_assoc] using
      (h.map part).flatten

end HarmoniousTrees.RootedOrientation.StrictPairChart

namespace HarmoniousTrees

open RootedOrientation TwoRootedChains

/-- A strict pairing on the two surviving branches gives a rooted integer
labelling with a second zero at the neighbour p of the root leaf. -/
theorem rootedInteger_of_strict_pairs_at_p {V : Type} [Finite V] {G : SimpleGraph V}
    (hTree : G.IsTree) {g p : V} (hLeaf : IsLeafAt G g p)
    (O : RootedOrientation (belowLeaf G g) (belowLeafRoot hLeaf)) (u v : O.Branch)
    (C : O.StrictPairChart u v) (hStrict : C.pair.HasStrictWitness) :
    ∃ label : V → ℤ, IsRootedIntegerLabelling G g label ∧ label p = 0 := by
  classical
  let S := C.graph hStrict
  let r := belowLeafRoot hLeaf
  let value (w : {x : V // x ≠ g}) : ℤ :=
    if w = u.val.val then 1 else if w = v.val.val then -1 else 0
  have huv : u.val.val ≠ v.val.val := fun he => C.rootsNe (Subtype.ext (Subtype.ext he))
  have hRoot : value r = 0 := by
    simp [value, r, u.val.property.symm, v.val.property.symm]
  have hU : value u.val.val = 1 := by simp [value]
  have hV : value v.val.val = -1 := by simp [value, huv.symm]
  have hOldCover (w) : w ∈ C.old ++ S.order :=
    (C.graph_order_perm hStrict).mem_iff.mpr (C.vertices_mem w)
  have hOldDistinct : (C.old ++ S.order).Nodup :=
    (C.graph_order_perm hStrict).nodup_iff.mpr C.vertices_nodup
  have hInitialDistinct : (value r :: C.old.map (value ∘ Subtype.val)).Nodup := by
    simp only [StrictPairChart.old, List.map_cons, Function.comp_def, List.map_nil, hRoot, hU, hV]
    decide
  have hOldColours : (value r :: C.old.map (fun w => value w.val + value (O.parent w))).Perm
      (value r :: C.old.map (value ∘ Subtype.val)) := by
    simp only [StrictPairChart.old, List.map_cons, List.map_nil, Function.comp_def,
      show O.parent u.val = r from u.property, show O.parent v.val = r from v.property, hRoot, add_zero]
    exact List.Perm.refl _
  have hOldParents : ∀ w ∈ C.old ++ S.first.roots ++ S.second.roots,
      O.parent w = r ∨ ∃ q ∈ C.old, q.val = O.parent w := by
    intro w hw
    have hw' : w ∈ [u.val, v.val, C.pair.leftFirst, C.pair.rightFirst, C.pair.rightSecond,
        C.pair.leftSecond] := hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl u.property
    · exact Or.inl v.property
    · exact Or.inr ⟨u.val, List.mem_cons_self, C.leftFirst_parent.symm⟩
    · exact Or.inr ⟨v.val, by simp [StrictPairChart.old], C.rightFirst_parent.symm⟩
    · exact Or.inr ⟨v.val, by simp [StrictPairChart.old], C.rightSecond_parent.symm⟩
    · exact Or.inr ⟨u.val, List.mem_cons_self, C.leftSecond_parent.symm⟩
  have hFixedSeeds : ∀ w ∈ S.e.seeds ++ S.f.seeds, w = r ∨ ∃ q ∈ C.old, q.val = w := by
    intro w hw
    have h : w = v.val.val ∨ w = u.val.val := by simpa [S, StrictPairChart.graph,
      StrictPairChart.signedForest, StrictPairChart.boundary] using hw
    rcases h with rfl | rfl
    · exact Or.inr ⟨v.val, by simp [StrictPairChart.old], rfl⟩
    · exact Or.inr ⟨u.val, List.mem_cons_self, rfl⟩
  have hE : S.e.seeds.map value = S.e.multiples.map (fun m => -(m : ℤ)) := by
    change [value v.val.val] = [-1]
    rw [hV]
  have hF : S.f.seeds.map value = S.f.multiples.map (fun m => (m : ℤ)) := by
    change [value u.val.val] = [1]
    rw [hU]
  have hFirst : S.first.roots.map (value ∘ O.parent) = S.first.plan.rootShifts true := by
    change [value (O.parent C.pair.leftFirst), value (O.parent C.pair.rightFirst)] = [1, -1]
    rw [C.leftFirst_parent, C.rightFirst_parent, hU, hV]
  have hSecond : S.second.roots.map (value ∘ O.parent) = S.second.plan.rootShifts false := by
    change [value (O.parent C.pair.rightSecond), value (O.parent C.pair.leftSecond)] = [-1, 1]
    rw [C.rightSecond_parent, C.leftSecond_parent, hV, hU]
  obtain ⟨label, hLabel, hZeros⟩ := rootedInteger_of_graph_two_chains hTree hLeaf O S C.old value
    hOldCover hOldDistinct hInitialDistinct hOldColours hOldParents hFixedSeeds hE hF hFirst hSecond
  exact ⟨label, hLabel, hZeros r (Or.inl rfl) hRoot⟩

end HarmoniousTrees
