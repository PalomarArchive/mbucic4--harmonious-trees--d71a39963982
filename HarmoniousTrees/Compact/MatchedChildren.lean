module

public import HarmoniousTrees.Compact.ChildMatching

@[expose] public section

/-! Separate the matched children by role. Core-core matches request two
returns, core-leaf matches use an immediate return, and leaf-leaf matches
remain available as opposite cycles. -/

namespace HarmoniousTrees.Compact

inductive MatchedChildren (Core Leaf : Type*) where
  | coreCore (left right : Core)
  | coreLeaf (left : Core) (right : Leaf)
  | leafCore (left : Leaf) (right : Core)
  | leafLeaf (left right : Leaf)

namespace MatchedChildren

variable {Core Leaf : Type*}

def classify : (Core ⊕ Leaf) × (Core ⊕ Leaf) → MatchedChildren Core Leaf
  | (.inl l, .inl r) => .coreCore l r
  | (.inl l, .inr r) => .coreLeaf l r
  | (.inr l, .inl r) => .leafCore l r
  | (.inr l, .inr r) => .leafLeaf l r

def left : MatchedChildren Core Leaf → Core ⊕ Leaf
  | .coreCore l _ => .inl l
  | .coreLeaf l _ => .inl l
  | .leafCore l _ => .inr l
  | .leafLeaf l _ => .inr l

def right : MatchedChildren Core Leaf → Core ⊕ Leaf
  | .coreCore _ r => .inl r
  | .coreLeaf _ r => .inr r
  | .leafCore _ r => .inl r
  | .leafLeaf _ r => .inr r

@[simp] theorem left_classify (p : (Core ⊕ Leaf) × (Core ⊕ Leaf)) : left (classify p) = p.1 := by
  rcases p with ⟨a | a, b | b⟩ <;> rfl

@[simp] theorem right_classify (p : (Core ⊕ Leaf) × (Core ⊕ Leaf)) : right (classify p) = p.2 := by
  rcases p with ⟨a | a, b | b⟩ <;> rfl

def coreVertices : MatchedChildren Core Leaf → List Core
  | .coreCore l r => [l, r]
  | .coreLeaf l _ => [l]
  | .leafCore _ r => [r]
  | .leafLeaf _ _ => []

def directLeaves : MatchedChildren Core Leaf → List Leaf
  | .coreCore _ _ => []
  | .coreLeaf _ r => [r]
  | .leafCore l _ => [l]
  | .leafLeaf _ _ => []

def cycleLeaves : MatchedChildren Core Leaf → List Leaf
  | .leafLeaf l r => [l, r]
  | _ => []

def coreVertex : Core ⊕ Leaf → Option Core := Sum.elim some (fun _ => none)

def leafVertex : Core ⊕ Leaf → Option Leaf := Sum.elim (fun _ => none) some

private theorem with_coreVertices (p : MatchedChildren Core Leaf) :
    p.coreVertices = [p.left, p.right].filterMap coreVertex := by
  cases p <;> rfl

private theorem with_leafVertices (p : MatchedChildren Core Leaf) :
    p.directLeaves ++ p.cycleLeaves = [p.left, p.right].filterMap leafVertex := by
  cases p <;> rfl

private theorem flatMap_left_right {A : Type*} (pairs : List A) (left right : A → Core ⊕ Leaf) :
    (pairs.flatMap (fun p => [left p, right p])).Perm (pairs.map left ++ pairs.map right) := by
  induction pairs with
  | nil => exact .nil
  | cons a rest ih =>
    change (left a :: right a :: rest.flatMap (fun p => [left p, right p])).Perm
      (left a :: (rest.map left ++ right a :: rest.map right))
    exact (ih.cons (right a) |>.trans List.perm_middle.symm).cons (left a)

private theorem filtered_inventory {A : Type*} {left right : List (Core ⊕ Leaf)} (packing : ChildPacking left right)
    (select : Core ⊕ Leaf → Option A) (role : MatchedChildren Core Leaf → List A)
    (hRole : ∀ p, role p = [p.left, p.right].filterMap select) :
    ((packing.pairs.map classify).flatMap role ++ packing.leftRest.filterMap select ++
      packing.rightRest.filterMap select).Perm ((left ++ right).filterMap select) := by
  let pairs := packing.pairs.map classify
  have hFiltered : (pairs.flatMap role).Perm
      ((packing.pairs.map Prod.fst ++ packing.pairs.map Prod.snd).filterMap select) := by
    conv_lhs => rw [show role = fun p => [p.left, p.right].filterMap select from funext hRole, ← List.filterMap_flatMap]
    have hp := (flatMap_left_right pairs MatchedChildren.left MatchedChildren.right).filterMap select
    simpa only [pairs, List.map_map, Function.comp_def, left_classify, right_classify] using hp
  have hSwap : ((packing.pairs.map Prod.fst ++ packing.pairs.map Prod.snd) ++
      (packing.leftRest ++ packing.rightRest)).Perm
      ((packing.pairs.map Prod.fst ++ packing.leftRest) ++ (packing.pairs.map Prod.snd ++ packing.rightRest)) := by
    simpa only [List.append_assoc] using
      (List.perm_append_comm_assoc (packing.pairs.map Prod.snd) packing.leftRest packing.rightRest).append_left
        (packing.pairs.map Prod.fst)
  have hInventory := (hSwap.trans (packing.left_perm.append packing.right_perm)).filterMap select
  simp only [List.filterMap_append] at hFiltered hInventory
  simpa only [List.filterMap_append, List.append_assoc] using
    (hFiltered.append_right (packing.leftRest.filterMap select ++ packing.rightRest.filterMap select)).trans hInventory

theorem core_inventory {left right : List (Core ⊕ Leaf)} (packing : ChildPacking left right) :
    ((packing.pairs.map classify).flatMap coreVertices ++ packing.leftRest.filterMap coreVertex ++
      packing.rightRest.filterMap coreVertex).Perm ((left ++ right).filterMap coreVertex) :=
  filtered_inventory packing coreVertex coreVertices with_coreVertices

theorem leaf_inventory {left right : List (Core ⊕ Leaf)} (packing : ChildPacking left right) :
    (((packing.pairs.map classify).flatMap (fun p => p.directLeaves ++ p.cycleLeaves)) ++
      packing.leftRest.filterMap leafVertex ++ packing.rightRest.filterMap leafVertex).Perm
      ((left ++ right).filterMap leafVertex) :=
  filtered_inventory packing leafVertex (fun p => p.directLeaves ++ p.cycleLeaves) with_leafVertices

end MatchedChildren

end HarmoniousTrees.Compact
