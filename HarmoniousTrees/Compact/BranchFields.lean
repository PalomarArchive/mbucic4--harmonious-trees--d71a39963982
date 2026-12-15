module

public import HarmoniousTrees.Compact.HeldAllocation
public import HarmoniousTrees.Compact.RetainedBranch
public import HarmoniousTrees.Compact.PacketClaims

@[expose] public section

/-! Use the descendants of the selected free packets as the held forest.
The saved region, if present, is disjoint from these closing assignments. -/

namespace HarmoniousTrees.Compact

variable {V J : Type*} [Fintype V] [DecidableEq V] [Fintype J]
  {T : SimpleGraph V} {D : ParentDepth V}

namespace RetainedBranch

theorem held_in_hull (B : RetainedBranch D) {P : PartialRows D.parent D.root}
    (F : FreePacket P) (hSub : F.taken ⊆ B.hull) :
    D.heldSet P.used.toFinset (F.rows.map Prod.fst).toFinset ⊆ B.hull := by
  intro v hv
  exact B.held_subset_hull _ (fun _ hw => hSub (Finset.mem_insert_of_mem hw))
    (ParentDepth.mem_heldSet.mp hv)

set_option maxHeartbeats 600000 in
theorem allocation (O : RootedOrientation T D.root)
    (hParent : ∀ v : {v : V // v ≠ D.root}, D.parent v.val = O.parent v)
    (P : PartialRows D.parent D.root) (hTmp : P.temporary = ∅)
    (target seeds : Finset V)
    (branch : J × Fin 3 → RetainedBranch D) (K : ℕ)
    (hPair : Pairwise (fun i j => Disjoint (branch i).hull (branch j).hull))
    (hSize : ∀ i, (branch i).hull.card ≤ K)
    (hIn : ∀ i, (branch i).hull ⊆ target)
    (hSaved : D.heldSet P.used.toFinset seeds ⊆ target)
    (hDis : ∀ i, Disjoint (D.heldSet P.used.toFinset seeds) (branch i).hull)
    (hReady : ∀ i, ∃ F : FreePacket P, F.temporary = ∅ ∧ F.spare ∉ P.used ∧
      F.taken ⊆ (branch i).hull ∧ ∀ a ∈ F.rows.map Prod.snd, a ∈ P.rows.map Prod.snd) :
    Nonempty (HeldAllocation J D P target (D.heldSet P.used.toFinset seeds) ∅ (K+2^K)) := by
  classical
  choose F hF hSpare hTaken hVal using hReady
  let starts (i) := ((F i).rows.map Prod.fst).toFinset
  let keys (i) := D.heldSet P.used.toFinset (starts i)
  have hKeys (i) : keys i ⊆ (branch i).hull := (branch i).held_in_hull (F i) (hTaken i)
  have hReuse (i) : ReusableClosing P (keys i) ∅ (K+2^K) :=
    (F i).held_closing O D rfl rfl hParent (hF i) (hSpare i) (hVal i) K
      ((Finset.card_le_card (hKeys i)).trans (hSize i))
  refine ⟨⟨seeds ∪ Finset.univ.biUnion starts,keys,fun _ => ∅,hReuse,
    fun {i j} h => Disjoint.mono (hKeys i) (hKeys j) (hPair h),by intro i j _; simp,
    fun i => (hKeys i).trans (hIn i),hSaved,fun i => Disjoint.mono_right (hKeys i) (hDis i),
    ?_,fun _ => Finset.empty_subset _,?_⟩⟩
  · intro v
    rw [D.heldRegion_union,Set.mem_union,D.heldRegion_biUnion]
    simp only [keys,ParentDepth.mem_heldSet,Finset.mem_univ,true_and]
  · intro v
    simp [hTmp]

end RetainedBranch

@[simp] theorem ParentDepth.heldSet_empty (D : ParentDepth V) (fixed : Finset V) :
    D.heldSet fixed ∅ = ∅ := by
  ext v
  simp [ParentDepth.heldRegion]

end HarmoniousTrees.Compact
