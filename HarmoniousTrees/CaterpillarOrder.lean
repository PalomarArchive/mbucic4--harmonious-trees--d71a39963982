module

public import HarmoniousTrees.Main

@[expose] public section

/-! An order that adds the leaves of each spine vertex before continuing to
the next spine vertex. Each step adds one vertex and one oriented edge. -/

namespace HarmoniousTrees

inductive CaterpillarOrder (V : Type*) : Set V → Set (V × V) → V → Prop
  | start (x : V) : CaterpillarOrder V {x} ∅ x
  | leaf {used : Set V} {edges : Set (V × V)} {x y : V}
      (fresh : y ∉ used) (prior : CaterpillarOrder V used edges x) :
      CaterpillarOrder V (insert y used) (insert (x, y) edges) x
  | advance {used : Set V} {edges : Set (V × V)} {x y : V}
      (fresh : y ∉ used) (prior : CaterpillarOrder V used edges x) :
      CaterpillarOrder V (insert y used) (insert (x, y) edges) y

end HarmoniousTrees
