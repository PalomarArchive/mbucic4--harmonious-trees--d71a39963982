module

public import HarmoniousTrees.Compact.CoreForms
public import HarmoniousTrees.Compact.LeafRoutes

@[expose] public section

/-! An exceptional child adds a leaf at `Q`. A provider child adds
one leaf at each of its opposite parents and doubles its affine slope. -/

namespace HarmoniousTrees.Compact

variable {Batch : Type*} [Fintype Batch] [DecidableEq Batch] {digit : Batch → ℤ}

namespace TwoDigitPath

variable (path : TwoDigitPath digit) (values : Batch → ℤ)

def exceptionalReturn (label : ℤ) : LeafRoute :=
  (path.leafRoute values).join (LeafRoute.direct (path.start.eval values) label)

@[simp] theorem exceptionalReturn_roles (label : ℤ) :
    (path.exceptionalReturn values label).source = path.finish.eval values ∧
    (path.exceptionalReturn values label).target = label ∧
    (path.exceptionalReturn values label).interior = (path.leafRoute values).interior ++ [path.start.eval values] :=
  ⟨rfl, rfl, rfl⟩

theorem exceptionalReturn_arrows (label : ℤ) :
    (path.exceptionalReturn values label).arrows =
      (path.leafRoute values).arrows ++ [(path.start.eval values, label)] := by
  exact LeafRoute.join_arrows _ _ rfl

theorem exceptionalReturn_shifts {Q label : ℤ} (hStart : path.start.eval values = label - Q) :
    ((path.exceptionalReturn values label).arrows.map (fun a => a.2 - a.1)) =
      ((path.leafRoute values).arrows.map (fun a => a.2 - a.1)) ++ [Q] := by
  rw [exceptionalReturn_arrows, List.map_append]
  have hEnd : label - path.start.eval values = Q := by omega
  simp [hEnd]

def providerReturn (label colour : ℤ) : LeafRoute :=
  ((LeafRoute.direct colour (path.finish.eval values)).join (path.leafRoute values)).join
    (LeafRoute.direct (path.start.eval values) label)

@[simp] theorem providerReturn_roles (label colour : ℤ) :
    (path.providerReturn values label colour).source = colour ∧
    (path.providerReturn values label colour).target = label ∧
    (path.providerReturn values label colour).interior =
      (path.finish.eval values) :: ((path.leafRoute values).interior ++ [path.start.eval values]) :=
  ⟨rfl, rfl, rfl⟩

theorem providerReturn_arrows (label colour : ℤ) :
    (path.providerReturn values label colour).arrows =
      (colour, path.finish.eval values) :: (path.leafRoute values).arrows ++ [(path.start.eval values, label)] := by
  rw [providerReturn, LeafRoute.join_arrows _ _ rfl, LeafRoute.join_arrows _ _ rfl]
  rfl

theorem providerReturn_shifts {label colour : ℤ} (hStart : path.start.eval values = 2 * label)
    (hFinish : path.finish.eval values = colour + label) :
    ((path.providerReturn values label colour).arrows.map (fun a => a.2 - a.1)) =
      label :: ((path.leafRoute values).arrows.map (fun a => a.2 - a.1)) ++ [-label] := by
  simp only [providerReturn_arrows, List.map_append, List.map_cons]
  have hA : path.finish.eval values - colour = label := by omega
  have hB : label - path.start.eval values = -label := by omega
  simp [hA, hB]

end TwoDigitPath

theorem double_providerForm_eval (b : Batch) (s : ℤ) (shifted : Bool) (neighbour : ℤ)
    (digit values : Batch → ℤ) :
    (providerForm digit b (2 * s) shifted neighbour).eval values =
      2 * (providerForm digit b s shifted 0).eval values + neighbour := by
  cases shifted <;> simp [providerForm, AffineForm.eval, singleAxis] <;> ring

omit [Fintype Batch] in
theorem double_providerForm_coeff_even (b x : Batch) (s : ℤ) (shifted : Bool) (neighbour : ℤ)
    (digit : Batch → ℤ) : (providerForm digit b (2 * s) shifted neighbour).coeff x % 2 = 0 := by
  by_cases h : x = b <;> simp [providerForm, singleAxis, h]

omit [Fintype Batch] in
theorem double_providerForm_coeff_zero (b x : Batch) (s : ℤ) (shifted : Bool) (neighbour : ℤ)
    (digit : Batch → ℤ) (h : x ≠ b) : (providerForm digit b (2 * s) shifted neighbour).coeff x = 0 := by
  simp [providerForm, singleAxis, h]

end HarmoniousTrees.Compact
