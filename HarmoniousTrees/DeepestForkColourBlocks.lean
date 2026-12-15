module

public import HarmoniousTrees.BranchSchedule

@[expose] public section

/-!
The deepest-fork edge colours in their separate chain segments.
-/

namespace HarmoniousTrees.RootedChains

private theorem constant_shift_colours (x p : ℤ) (k : ℕ) :
    colours Int.add x (List.replicate k p) =
      (labels Int.add x (List.replicate k p)).map (fun value => value + p) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, colours, labels, List.map_cons, ih]
    rfl

theorem deepestFork_special_zero (base f : ℤ) (t p : Coeff) :
    evaluateFork base (forkScale f (oldLift p)) +
      evaluateFork base (forkInOld t p (forkScale f forkU)) = 0 := by
  simp [evaluateFork, evaluate, forkU, forkScale, forkInOld, oldLift]
  grind

@[simp] theorem forkFirst_root : forkFirst root = forkZ := by decide

@[simp] theorem forkSecond_root (x : Coeff) : forkSecond x root = forkV := by
  simp [forkSecond, root, forkV]

theorem deepestFork_colour_blocks (base : ℤ) (as zs vs cs : List Coeff) (p : Coeff) (k : ℕ) :
    let t := output plus start as
    let x := output plus start zs
    let z := output plus start vs
    let s := output plus start cs
    let w := forkLeaf x z k
    let old u := evaluateFork base (forkScale s.2 (oldLift u))
    let mid u := evaluateFork base (forkInOld t p (forkScale s.2 u))
    let final u := evaluateFork base (forkInOld t p (forkFinal w s u))
    let fromZ u := mid (forkFirst u)
    let fromV u := mid (forkSecond x u)
    deepestForkColours base as zs vs cs p k =
      [old root, final root, old p + mid forkU, mid forkU + mid forkZ, old p + mid forkV] ++
      ((colours plus start as).map old ++ ((colours plus start zs).map fromZ ++
        ((colours plus start vs).map fromV ++ ((List.range k).map (fun j => mid (forkLeaf x z j) + mid forkU) ++
          (colours plus start cs).map final)))) := by
  dsimp only
  let t := output plus start as
  let x := output plus start zs
  let z := output plus start vs
  let s := output plus start cs
  let w := forkLeaf x z k
  let old (u : Coeff) := evaluateFork base (forkScale s.2 (oldLift u))
  let mid (u : ForkForm) := evaluateFork base (forkInOld t p (forkScale s.2 u))
  let final (u : Coeff) := evaluateFork base (forkInOld t p (forkFinal w s u))
  let fromZ (u : Coeff) := mid (forkFirst u)
  let fromV (u : Coeff) := mid (forkSecond x u)
  have hOldAdd (u v : Coeff) : old (plus u v) = old u + old v := by
    simp only [old, fork_old_add, fork_scale_add, evaluate_fork_add]
  have hMidAdd (u v : ForkForm) : mid (forkAdd u v) = mid u + mid v := by
    simp only [mid, fork_scale_add, fork_in_old_add, evaluate_fork_add]
  have hZAdd (u v : Coeff) : fromZ (plus u v) = fromZ u + fromZ v := by
    simp only [fromZ, fork_first_add, hMidAdd]
  have hVAdd (u v : Coeff) : fromV (plus u v) = fromV u + fromV v := by
    simp only [fromV, fork_second_add, hMidAdd]
  have hFinalAdd (u v : Coeff) : final (plus u v) = final u + final v := by
    simp only [final, fork_final_add, fork_in_old_add, evaluate_fork_add]
  have hInZ : fromZ start = old t := by
    simp only [fromZ, mid, old, fork_in_old_scale, fork_first_input]
  have hInV : fromV start = fromZ x := by simp only [fromV, fromZ, fork_second_input]
  have hInLeaf : mid (forkLeaf x z 0) = fromV z := by simp only [fromV, fork_leaf_input]
  have hInFinal : final start = mid w := by simp only [final, mid, fork_final_input]
  have hLeafOut := map_chain_output forkAdd Int.add mid hMidAdd
    (forkLeaf x z 0) (List.replicate k forkU)
  rw [List.map_replicate, fork_leaf_output, hInLeaf, Nat.zero_add] at hLeafOut
  have hLeafRows := map_chain_labels forkAdd Int.add mid hMidAdd
    (forkLeaf x z 0) (List.replicate k forkU)
  rw [List.map_replicate, fork_leaf_labels, hInLeaf, List.map_map] at hLeafRows
  have hLeafColours : colours Int.add (fromV z) (List.replicate k (mid forkU)) =
      (List.range k).map (fun j => mid (forkLeaf x z j) + mid forkU) := by
    rw [constant_shift_colours, hLeafRows, List.map_map]
    simp only [Nat.zero_add, Function.comp_def]
  change [old root, final root, old p + mid forkU, mid forkU + mid forkZ, old p + mid forkV] ++
    colours Int.add (old start)
      (as.map old ++ (zs.map fromZ ++ (vs.map fromV ++ (List.replicate k (mid forkU) ++ cs.map final)))) = _
  rw [chain_colours_append, map_chain_colours plus Int.add _ hOldAdd,
    map_chain_output plus Int.add _ hOldAdd, ← hInZ,
    chain_colours_append, map_chain_colours plus Int.add _ hZAdd,
    map_chain_output plus Int.add _ hZAdd, ← hInV,
    chain_colours_append, map_chain_colours plus Int.add _ hVAdd,
    map_chain_output plus Int.add _ hVAdd,
    chain_colours_append, hLeafOut, ← hInFinal, hLeafColours, map_chain_colours plus Int.add _ hFinalAdd]

end HarmoniousTrees.RootedChains
