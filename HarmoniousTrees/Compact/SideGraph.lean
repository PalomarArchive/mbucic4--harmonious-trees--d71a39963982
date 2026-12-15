module

public import HarmoniousTrees.Compact.SidePaths

@[expose] public section

/-! The neutral side-path assignment uses the real incoming edges of the
three path segments and their first internal vertices' children. -/

namespace HarmoniousTrees.Compact.SidePaths

variable {V : Type*}

structure Place (parent : V → V) (c : ℕ) where
  upper : Fin 3 → V
  first : Fin 3 → V
  children : Fin 3 → ℕ → V
  lower : Fin 3 → V
  first_parent : ∀ i, parent (first i) = upper i
  children_parent : ∀ i j, j < c → parent (children i j) = first i
  lower_parent : ∀ i, parent (lower i) = children i (c-1)

def Place.vertices {parent : V → V} {c : ℕ} (P : Place parent c) : List V :=
  threeLists (fun i => P.first i :: P.lower i :: (List.range c).map (P.children i))

theorem Place.colours_balanced {parent : V → V} {c : ℕ} (P : Place parent c)
    (hc : 0 < c) (label : V → ℤ) (a b x : ℤ)
    (hp : ∀ i, label (P.upper i) = p a b i) (hq : ∀ i, label (P.lower i) = q c a b i)
    (hu : ∀ i, label (P.first i) = u a b x i)
    (hy : ∀ i j, j < c → label (P.children i j) = y c a b x i (j+1)) :
    (threeLists (fun i =>
      [label (parent (P.first i))+label (P.first i)] ++
        (List.range c).map (fun j => label (parent (P.children i j))+label (P.children i j)) ++
        [label (parent (P.lower i))+label (P.lower i)])).Perm
      (P.vertices.map label) := by
  have hC : (c-1)+1 = c := by omega
  have he (i : Fin 3) :
      (List.range c).map (fun j => label (parent (P.children i j))+label (P.children i j)) =
        childColours c a b x i := by
    apply List.map_congr_left
    intro j hj
    rw [P.children_parent i j (List.mem_range.mp hj),hu,hy i j (List.mem_range.mp hj)]
  have hV (i : Fin 3) :
      ((List.range c).map (P.children i)).map label = childLabels c a b x i := by
    rw [List.map_map]
    apply List.map_congr_left
    intro j hj
    exact hy i j (List.mem_range.mp hj)
  simp only [Place.vertices,threeLists,List.map_append,List.map_cons,List.map_nil,
    P.first_parent,P.lower_parent,hp,hq,hu,hy _ _ (by omega : c-1 < c),hC,he,hV]
  exact neutral c a b x

end HarmoniousTrees.Compact.SidePaths
