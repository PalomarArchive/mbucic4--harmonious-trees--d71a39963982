module

public import HarmoniousTrees.Compact.WindowBundle

@[expose] public section

/-! Use actual children of the first vertex, with the next path vertex
ordered last. The side child at the second vertex guarantees that there
is a nonempty forest after seeding. -/

namespace HarmoniousTrees.Compact.WindowBundle

open PathPlace.Side

variable {V : Type*} [DecidableEq V] [Fintype V] {D : ParentDepth V} {c K : ℕ}

set_option maxHeartbeats 1800000 in
noncomputable def side (m : Fin 3 → MarkedPath D.parent)
    (hDis : Pairwise (fun a b => Disjoint (m a).path.windowSites (m b).path.windowSites))
    (S : ∀ a, (m a).path.Side) (hs : ∀ a, (m a).slice = PathSlice.short (S a))
    (hC : ∀ a, (S a).childPool.card = c) (hcK : c ≤ K) : WindowBundle D m K := by
  let path := fun a => (m a).path
  let P := triple path S hC
  have hc : 0 < c := hC 0 ▸ (S 0).childPool_pos
  have hu (a) : P.upper a = (m a).upper := by rw [MarkedPath.upper,hs]; rfl
  have hl (a) : P.lower a = (m a).lower := by rw [MarkedPath.lower,hs]; rfl
  have hU : Function.Injective P.upper := by
    intro i j he
    rw [hu,hu] at he
    by_contra h
    exact Finset.disjoint_left.mp (MarkedPath.cross hDis h)
      (m i).upper_mem (he.symm ▸ (m j).upper_mem)
  have hL : Function.Injective P.lower := by
    intro i j he
    rw [hl,hl] at he
    exact MarkedPath.lower_injective hDis he
  have he : P.endpointsKeys.Nodup := by
    apply List.nodup_append.mpr
    refine ⟨List.nodup_ofFn_ofInjective hU,List.nodup_ofFn_ofInjective hL,?_⟩
    intro x hx y hy
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hy
    rw [hu,hl]
    exact MarkedPath.upper_ne_any_lower hDis i j
  refine ⟨P.endpointJob P.endpointsKeys.toFinset (Finset.Subset.refl _),?_,rfl,rfl,?_,?_⟩
  · intro v
    change v ∈ P.endpointsKeys.toFinset ↔ _
    simp only [List.mem_toFinset,SidePaths.Place.endpointsKeys,List.mem_append,List.mem_ofFn,hu,hl,
      MarkedPath.endpoints,Finset.mem_insert,Finset.mem_singleton]
    aesop
  · intro base ambient reserve C hPos
    apply P.endpointJob_installable base _ _ hc he
    unfold endpointCost
    apply le_add_of_nonneg_of_le hPos
    exact mul_le_mul (by omega) (by omega) (by positivity) (by positivity)
  intro T O hA R hull hD hCard hW hJob
  obtain ⟨a,b,hUp,hLow,hOff⟩ := hJob
  let starts := Finset.univ.biUnion (fun i => (m i).inside)
  let keys := D.heldSet R.used.toFinset starts
  have hRestore : Finset.univ.image (fun a => (m a).lower) = P.lowerVertices.toFinset := by
    ext v
    simp only [Finset.mem_image,Finset.mem_univ,true_and,List.mem_toFinset,
      SidePaths.Place.lowerVertices,List.mem_ofFn,hl]
  rw [hRestore]
  have hf (i) : P.first i ∈ (m i).inside :=
    (LocalWindow.short_inside (S i) (hs i)).mpr (.inl rfl)
  have hFree (i) : P.first i ∉ R.used := (hW i).fresh _ (hf i)
  have hSeed (v) (hv : v ∈ P.seedKeys) : v ∉ R.used := by
    obtain ⟨i,hi⟩ := P.seed_parent hv
    exact ((hW i).child_fresh (S i) (hs i) hi).1
  have hOnto (v) (hv : ∃ i, D.parent v = P.first i) : v ∈ P.seedKeys := by
    obtain ⟨i,hi⟩ := hv
    obtain ⟨j,hj⟩ := triple_children_onto path S hC i hi
    exact List.mem_map.mpr ⟨(i,j),Finset.mem_toList.mpr (Finset.mem_univ _),hj⟩
  have hNot (i) : D.parent (P.first i) ≠ P.first i := by
    rw [P.first_parent]
    exact fun e => hFree i (e ▸ (hUp i).1)
  have hn := triple_keys_nodup path S hC hNot hull hD (fun i => (hW i).in_hull (hf i))
    (fun i j hj => ((hW i).child_fresh (S i) (hs i) (P.children_parent i j hj)).2)
  have hUpper (i) := (hUp i).1
  have hExtra : ∃ v, v ∈ D.heldRegion R.used.toFinset P.seedKeys.toFinset ∧ v ∉ P.seedKeys := by
    apply triple_forest_nonempty path S hC D rfl R.used.toFinset (List.mem_toFinset.mpr R.root_used) 0
    · exact fun h => (hW 0).witness_fresh (S 0) (hs 0) (List.mem_toFinset.mp h)
    · exact fun h => (hW 0).fresh _ ((LocalWindow.short_inside (S 0) (hs 0)).mpr (.inr rfl))
        (List.mem_toFinset.mp h)
    · apply SidePaths.Place.no_seed_below_child R P hUpper
      rw [(S 0).witness_parent,(S 0).segment.2.1]
      exact hFree 0
  refine P.reusable_side R O D rfl hA hc a b hUp hLow hOff (List.nodup_ofFn_ofInjective hL)
    hn hSeed (P.first_outside R hUpper hFree) hExtra keys ?_ K hcK ?_
  · apply P.side_region R hFree hOnto hSeed starts
    · exact fun i => Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hf i⟩
    · intro v hv
      obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hv
      rcases (LocalWindow.short_inside (S i) (hs i)).mp hi with h|h
      · exact .inl ⟨i,h.symm⟩
      · exact .inr (hOnto _ ⟨i,h.symm ▸ (S i).segment.2.1⟩)
  · have hSub : keys ⊆ Finset.univ.biUnion hull := by
      intro v hv
      obtain ⟨i,hi,hh⟩ := (D.heldRegion_biUnion _ _ _).mp (ParentDepth.mem_heldSet.mp hv)
      exact Finset.mem_biUnion.mpr ⟨i,hi,(hW i).held (ParentDepth.mem_heldSet.mpr hh)⟩
    exact (Finset.card_le_card hSub).trans (Finset.card_biUnion_le.trans
      ((Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hCard i)).trans (by simp)))

end HarmoniousTrees.Compact.WindowBundle
