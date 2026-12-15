module

public import HarmoniousTrees.MissingColour

@[expose] public section

/-! The held vertices control the missing color through explicit affine updates. -/

open Finset
open scoped BigOperators

namespace HarmoniousTrees.CompactDense

variable {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ} [NeZero n]

theorem reservedColour_insert_label (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (v : V) (hv : v ∉ S) (r : ℕ) (old : V → ZMod n) (x : ZMod n) :
    reservedColour G (insert v S) r (Function.update old v x) =
      reservedColour G S r old - ((G.degree v : ZMod n)-(r : ZMod n))*x := by
  have hSum : (∑ w ∈ S, ((G.degree w : ZMod n)-(r : ZMod n))*Function.update old v x w) =
      ∑ w ∈ S, ((G.degree w : ZMod n)-(r : ZMod n))*old w := by
    apply sum_congr rfl
    intro w hw
    rw [Function.update_of_ne (fun h : w=v => hv (h ▸ hw))]
  rw [reservedColour,reservedColour,sum_insert hv,Function.update_self,hSum]
  ring

theorem reservedColour_insert_two_leaves (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (v w : V) (hv : v ∉ S) (hw : w ∉ S) (hne : w ≠ v)
    (hV : G.degree v=1) (hW : G.degree w=1) (old : V → ZMod n) (x y : ZMod n) :
    reservedColour G (insert w (insert v S)) 2 (Function.update (Function.update old v x) w y) =
      reservedColour G S 2 old+x+y := by
  have hAway : w ∉ insert v S := fun h => (mem_insert.mp h).elim hne hw
  rw [reservedColour_insert_label G _ w hAway 2,reservedColour_insert_label G S v hv 2,hV,hW]
  push_cast
  ring

end HarmoniousTrees.CompactDense
