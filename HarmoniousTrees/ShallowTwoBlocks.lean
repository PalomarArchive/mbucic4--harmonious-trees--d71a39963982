module

public import HarmoniousTrees.ShallowBranches
public import HarmoniousTrees.BranchSchedule

@[expose] public section

/-! Read the individual vertex and colour blocks of the shallow two-child schedule. -/

namespace HarmoniousTrees.ShallowBranches

open RootedChains

theorem trace_eq_labels_append_output (input : Coeff) (shifts : List Coeff) :
    trace input shifts = labels plus input shifts ++ [output plus input shifts] := by
  induction shifts generalizing input with
  | nil => rfl
  | cons a rest _ => simp [trace, labels, output]

private theorem colours_replicate_add (x shift : ℤ) (n : ℕ) :
    colours Int.add x (List.replicate n shift) =
      (labels Int.add x (List.replicate n shift)).map (· + shift) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, colours, labels, ih]

theorem shallow_two_vertex_blocks (base : ℤ) (vs : List Coeff) (b k : ℕ) (atP : Bool) :
    let s := output plus start vs
    let val := evaluatePair base
    (0 :: (shallowTwoForms vs b k atP).map val) =
      [0, val (shallowP s), val (shallowZ s)] ++
        ((root :: labels plus start vs).map (val ∘ asLinear) ++
          ([val (asLinear s)] ++ ((shallowZRows s b).map val ++
            (shallowLastRows s b k atP).map val))) := by
  simp [shallowTwoForms, trace_eq_labels_append_output, List.map_append, List.map_map, List.append_assoc]

theorem shallow_two_colour_blocks (base : ℤ) (vs : List Coeff) (b k : ℕ) (atP : Bool) :
    let s := output plus start vs
    let val := evaluatePair base
    let p := val (shallowP s)
    let z := val (shallowZ s)
    let u := val (asLinear s)
    let t := val (asLinear root)
    let d := val (shallowShift s atP)
    shallowTwoColours base vs b k atP = [p, p + u, p + t, u + z] ++
      ((shallowLastRows s b k atP).map (fun v => val v + d) ++
        ((shallowZRows s b).map (fun v => val v + z) ++
          (colours plus start vs).map (val ∘ asLinear))) := by
  let s := output plus start vs
  let val := evaluatePair base
  have hPreOut (target shift : LinearCoeff) (m : ℕ) :
      output Int.add (val (prependRow target shift m)) (List.replicate m (val shift)) = val target := by
    have h := map_chain_output addPair Int.add val (evaluate_pair_add base)
      (prependRow target shift m) (List.replicate m shift)
    rwa [List.map_replicate, prepend_chain_output] at h
  have hPreColours (target shift : LinearCoeff) (m : ℕ) :
      colours Int.add (val (prependRow target shift m)) (List.replicate m (val shift)) =
        (prependRows target shift m).map (fun v => val v + val shift) := by
    have h := map_chain_labels addPair Int.add val (evaluate_pair_add base)
      (prependRow target shift m) (List.replicate m shift)
    rw [List.map_replicate, prepend_chain_labels] at h
    rw [colours_replicate_add, h, List.map_map]
    rfl
  have hMap : ∀ u v, (val ∘ asLinear) (plus u v) = (val ∘ asLinear) u + (val ∘ asLinear) v :=
    fun u v => by simpa [Function.comp_apply, as_linear_add_pair] using
      evaluate_pair_add base (asLinear u) (asLinear v)
  have hProper := map_chain_colours plus Int.add (val ∘ asLinear) hMap start vs
  change colours Int.add (val (asLinear start)) (vs.map (evaluatePair base ∘ asLinear)) =
    (colours plus start vs).map (evaluatePair base ∘ asLinear) at hProper
  simp only [shallowTwoColours]
  change [val (shallowP s), _, _, _] ++ _ = [val (shallowP s), _, _, _] ++ _
  rw [chain_colours_append, hPreOut, hPreColours]
  change _ ++ (_ ++ colours Int.add (val (prependRow (asLinear start) (shallowZ s) b)) _) = _
  rw [chain_colours_append, hPreOut, hPreColours, hProper]
  simp only [prependRows, shallowLastRows, shallowZRows, last_insertion_formula, z_insertion_formula]
  rfl

@[simp] theorem shallowZRows_length (s : Coeff) (b : ℕ) : (shallowZRows s b).length = b := by
  simp [shallowZRows]

@[simp] theorem shallowLastRows_length (s : Coeff) (b k : ℕ) (atP : Bool) :
    (shallowLastRows s b k atP).length = k := by
  simp [shallowLastRows]

@[simp] theorem shallowP_add_u (base : ℤ) (s : Coeff) :
    evaluatePair base (shallowP s) + evaluatePair base (asLinear s) = 0 := by
  simp [evaluatePair, evaluate, shallowP, asLinear]
  ring

theorem shallow_shift_value (base : ℤ) (s : Coeff) (atP : Bool) :
    evaluatePair base (shallowShift s atP) =
      if atP then evaluatePair base (shallowP s) else evaluatePair base (asLinear s) := by
  cases atP <;> rfl

end HarmoniousTrees.ShallowBranches
