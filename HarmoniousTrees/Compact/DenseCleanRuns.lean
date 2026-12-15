module

public import HarmoniousTrees.Compact.DenseCorePaths
public import HarmoniousTrees.Compact.DenseTreeParents

@[expose] public section

/-! Extract disjoint directed nine-vertex runs avoiding the entire marked core. -/

open Finset
open scoped BigOperators Classical ZMod

namespace HarmoniousTrees.CompactDense

open Compact

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]
  {r : V} {M : ℕ}

structure CleanRuns (L : TreeLayers T r M) (I : Type*) where
  run : I × Fin 9 ↪ V
  clean : ∀ i j, run (i,j) ∉ L.core
  degree : ∀ i j, T.degree (run (i,j)) = 2
  parent : ∀ i (j : Fin 8), L.parent (run (i,j.succ)) = some (run (i,j.castSucc))

theorem skeleton_direction (hT : T.IsTree) (root : skeletonVertices T) (L : TreeLayers T root.val M) :
    let P := ParentDepth.ofTree (skeleton_isTree hT root.property) root
    ∀ v : skeletonVertices T, v ≠ root → L.parent v.val = some (P.parent v).val := by
  intro P
  have hAdj (v : skeletonVertices T) (h : v ≠ root) : T.Adj v.val (P.parent v).val := by
    let O := RootedOrientation.ofTree (skeleton_isTree hT root.property) root
    have he : P.parent v = O.parent ⟨v,h⟩ := by simp only [P,ParentDepth.ofTree,dite_eq_left h,O]
    rw [he]
    exact O.adjacent ⟨v,h⟩
  have hDepth (v : skeletonVertices T) (h : v ≠ root) : P.depth (P.parent v)+1 = P.depth v :=
    P.parent_depth _ (Nat.pos_of_ne_zero (fun he => h (P.eq_root v he)))
  have hMain (k) (v : skeletonVertices T) (hk : P.depth v < k) (hv : v ≠ root) :
      L.parent v.val = some (P.parent v).val := by
    induction k generalizing v with
    | zero => omega
    | succ k ih =>
      refine (L.edges _ _ (hAdj v hv)).resolve_right ?_
      intro h
      by_cases he : P.parent v = root
      · rw [he,L.root] at h
        contradiction
      have hd := hDepth v hv
      have hi := ih (P.parent v) (by omega) he
      have hx : P.parent (P.parent v) = v := Subtype.ext (Option.some.inj (hi.symm.trans h))
      have hd' := hDepth _ he
      rw [hx] at hd'
      omega
  exact fun v => hMain (P.depth v+1) v (Nat.lt_succ_self _)

theorem avoid_runs {J : Type*} [Fintype J] [DecidableEq J] (run : J × Fin 9 ↪ V)
    (core : Finset V) (k : ℕ) (h : k + core.card ≤ Fintype.card J) :
    ∃ pick : Fin k ↪ J, ∀ i j, run (pick i,j) ∉ core := by
  let bad := univ.filter (fun i : J => ∃ j, run (i,j) ∈ core)
  have hPick (i : bad) : ∃ j, run (i.val,j) ∈ core := (mem_filter.mp i.property).2
  choose j hj using hPick
  let f (i : bad) : core := ⟨run (i.val,j i),hj i⟩
  have hi : Function.Injective f := by
    intro i l he
    exact Subtype.ext (congrArg Prod.fst (run.injective (congrArg Subtype.val he)))
  have hc := Fintype.card_le_of_injective _ hi
  rw [Fintype.card_coe,Fintype.card_coe] at hc
  have hEnough : Fintype.card (Fin k) ≤ Fintype.card ↥(badᶜ : Finset J) := by
    rw [Fintype.card_fin,Fintype.card_coe,card_compl]
    omega
  obtain ⟨p⟩ := Function.Embedding.nonempty_of_card_le hEnough
  exact ⟨⟨fun i => (p i).val,fun _ _ he => p.injective (Subtype.ext he)⟩,fun i t ht =>
    mem_compl.mp (p i).property (mem_filter.mpr ⟨mem_univ _,t,ht⟩)⟩

set_option maxHeartbeats 850000 in
theorem choose_clean_runs [Fintype (skeletonVertices T)] (hT : T.IsTree)
    (root : skeletonVertices T) (L : TreeLayers T root.val M) (k e : ℕ) (hC : L.core.card ≤ e)
    (hRoom : 81*(k+e)+50*((denseLeafParents T).card+1) ≤ Fintype.card (skeletonVertices T)) :
    Nonempty (CleanRuns L (Fin k)) := by
  let P := ParentDepth.ofTree (skeleton_isTree hT root.property) root
  obtain ⟨ends,hCount,hAd,hGood⟩ := pack_dense_core_paths T hT root (k+e) hRoom
  have hIn (x : ends) (j : ℕ) (hj : j ≤ 8) : P.ancestor j x.val ∈ P.segment 8 x.val :=
    P.mem_segment.mpr ⟨j,hj,rfl⟩
  let v (x : ends × Fin 9) := (P.ancestor (8-x.2.val) x.1.val).val
  have hi : Function.Injective v := by
    rintro ⟨x,i⟩ ⟨y,j⟩ he
    have ha : P.ancestor (8-i.val) x.val = P.ancestor (8-j.val) y.val := Subtype.ext he
    have he' : x=y := by
      apply Subtype.ext
      by_contra hne
      exact disjoint_left.mp (hAd.2 x.val x.property y.val y.property hne)
        (hIn x (8-i.val) (by omega)) (ha.symm ▸ hIn y (8-j.val) (by omega))
    subst y
    have h := congrArg P.depth ha
    have hx : 8 ≤ P.depth x.val := hAd.1 _ x.property
    rw [P.depth_ancestor (by omega),P.depth_ancestor (by omega)] at h
    have heq : i=j := Fin.ext (by omega)
    rw [heq]
  let all : ends × Fin 9 ↪ V := ⟨v,hi⟩
  obtain ⟨pick,hFree⟩ := avoid_runs all L.core k (by rw [Fintype.card_coe,hCount]; omega)
  let run : Fin k × Fin 9 ↪ V := ⟨fun x => v (pick x.1,x.2),fun x y he =>
    Prod.ext (pick.injective (congrArg Prod.fst (hi he))) (congrArg (fun p : ends × Fin 9 => p.2) (hi he))⟩
  refine ⟨⟨run,hFree,fun i j => (hGood _ (pick i).property _ (hIn _ (8-j.val) (by omega))).2.1,?_⟩⟩
  intro i j
  change L.parent (P.ancestor (8-(j.val+1)) (pick i).val).val =
    some (P.ancestor (8-j.val) (pick i).val).val
  rw [show 8-j.val = 8-(j.val+1)+1 by omega,P.ancestor_succ]
  exact skeleton_direction hT root L _ (hGood _ (pick i).property _
    (hIn _ (8-(j.val+1)) (by omega))).2.2

end

end HarmoniousTrees.CompactDense
