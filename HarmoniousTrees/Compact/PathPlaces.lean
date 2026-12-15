module

public import Mathlib.Tactic

@[expose] public section

/-! Locate twenty-four-edge places on the long split paths. -/

namespace HarmoniousTrees.Compact

def placeStart (i : ℕ) : ℕ := 54+150*i

def placeEnd (i : ℕ) : ℕ := placeStart i+24

theorem place_bounds {r i : ℕ} (hi : i < r/150) :
    54 ≤ placeStart i ∧ placeEnd i = placeStart i+24 ∧ placeEnd i+54 ≤ r := by
  have h := Nat.div_mul_le_self r 150
  refine ⟨?_,rfl,?_⟩ <;> simp only [placeEnd,placeStart] <;> omega

theorem place_gap {i j : ℕ} (h : i < j) : placeEnd i+54 ≤ placeStart j := by
  simp only [placeEnd,placeStart]
  omega

private theorem one_path_budget (r : ℕ) : r ≤ 150*(r/150)+149 := by
  have hd := Nat.mod_add_div r 150
  have hm := Nat.mod_lt r (by decide : 0 < 150)
  omega

theorem long_path_places_count (lengths : List ℕ) :
    lengths.sum ≤ 150*(lengths.map (· / 150)).sum+149*lengths.length := by
  induction lengths with
  | nil => simp
  | cons r rs ih =>
    have hr := one_path_budget r
    simp only [List.sum_cons,List.map_cons,List.length_cons]
    omega

theorem short_path_edges_count (lengths : List ℕ) :
    (lengths.filter (· < 54)).sum ≤ 53*lengths.length := by
  induction lengths with
  | nil => simp
  | cons r rest ih =>
    by_cases h : r < 54 <;> simp [h] <;> omega

end HarmoniousTrees.Compact
