module

public import HarmoniousTrees.Compact.AffineChoices

@[expose] public section

/-! The neutral gadget on three paths whose first internal vertices have the
same positive number of children. -/

namespace HarmoniousTrees.Compact

namespace SidePaths

def r (a b : ℤ) : Fin 3 → ℤ := ![a,b,-a-b]

def p (a b : ℤ) (i : Fin 3) : ℤ := r a b (i+1)-2*r a b i

def q (c : ℕ) (a b : ℤ) (i : Fin 3) : ℤ := (c : ℤ)*r a b i

def u (a b x : ℤ) : Fin 3 → ℤ := ![-x,-x+p a b 0,-x+p a b 0+p a b 1]

def y (c : ℕ) (a b x : ℤ) (i : Fin 3) (j : ℕ) : ℤ :=
  q c a b i-(j : ℤ)*u a b x i

theorem u_advance (a b x : ℤ) (i : Fin 3) :
    u a b x i+p a b i = u a b x (i+1) := by
  fin_cases i <;> simp [u,p,r] <;> ring

theorem y_child_colour (c : ℕ) (a b x : ℤ) (i : Fin 3) (j : ℕ) :
    u a b x i+y c a b x i (j+1) = y c a b x i j := by
  simp only [y,Nat.cast_add,Nat.cast_one]
  ring

@[simp] theorem y_zero (c : ℕ) (a b x : ℤ) (i : Fin 3) :
    y c a b x i 0 = q c a b i := by simp [y]

theorem y_last_colour (c : ℕ) (a b x : ℤ) (i : Fin 3) :
    y c a b x i c+q c a b i = y c a b x (i+1) c := by
  simp only [y,q,← u_advance,p]
  ring

theorem u_affine (a b x : ℤ) (i : Fin 3) :
    u a b x i = -x+u a b 0 i := by
  fin_cases i <;> simp [u] <;> ring

theorem y_affine (c : ℕ) (a b x : ℤ) (i : Fin 3) (j : ℕ) :
    y c a b x i j = (j : ℤ)*x+y c a b 0 i j := by
  rw [y,u_affine,y]
  ring

theorem y_offset_difference (c : ℕ) (a b x : ℤ) (i : Fin 3) (j : ℕ) :
    y c a b x (i+1) j-y c a b x i j =
      ((c : ℤ)-j)*r a b (i+1)+(2*(j : ℤ)-c)*r a b i := by
  simp only [y,q,← u_advance,p]
  ring

def childLabels (c : ℕ) (a b x : ℤ) (i : Fin 3) : List ℤ :=
  (List.range c).map (fun j => y c a b x i (j+1))

def childColours (c : ℕ) (a b x : ℤ) (i : Fin 3) : List ℤ :=
  (List.range c).map (fun j => u a b x i+y c a b x i (j+1))

private theorem child_balance (c : ℕ) (a b x : ℤ) (i : Fin 3) :
    childColours c a b x i ++ [y c a b x i c] =
      q c a b i :: childLabels c a b x i := by
  simp only [childColours,childLabels,y_child_colour]
  change (List.range c).map (y c a b x i) ++ [c].map (y c a b x i) =
    q c a b i :: (List.range c).map (fun j => y c a b x i (j+1))
  rw [← List.map_append,← List.range_succ]
  rw [List.range_succ_eq_map]
  simp [Function.comp_def]

def threeLists {A : Type*} (L : Fin 3 → List A) : List A := L 0 ++ L 1 ++ L 2

/-- The incoming colours replace all three temporary lower-end colours and
otherwise permute the new labels on the paths and their immediate children. -/
theorem neutral (c : ℕ) (a b x : ℤ) :
    (threeLists (fun i => [p a b i+u a b x i] ++ childColours c a b x i ++
        [y c a b x i c+q c a b i])).Perm
      (threeLists (fun i => u a b x i :: q c a b i :: childLabels c a b x i)) := by
  classical
  apply List.perm_iff_count.mpr
  intro z
  have h (i : Fin 3) := congrArg (List.count z) (child_balance c a b x i)
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h 2
  simp only [threeLists,add_comm (p a b _),u_advance,y_last_colour,List.count_append,
    List.count_cons,List.count_nil] at h₀ h₁ h₂ ⊢
  have n₀ : (0 : Fin 3)+1 = 1 := by decide
  have n₁ : (1 : Fin 3)+1 = 2 := by decide
  have n₂ : (2 : Fin 3)+1 = 0 := by decide
  simp only [n₀,n₁,n₂] at h₀ h₁ h₂ ⊢
  omega

end SidePaths

end HarmoniousTrees.Compact
