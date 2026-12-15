module

public import HarmoniousTrees.Compact.UniformWalk

@[expose] public section

/-! Combining the uniform row and column walks for the margin correction. -/

namespace HarmoniousTrees.Compact

open Finset CycleTrades WalkCycles DenseExact

universe u v w

variable {G I : Type*} {R : Type u} {C : Type v}
variable [AddCommGroup G] [DecidableEq G] [Fintype I] [DecidableEq I] [Fintype R] [Fintype C]

omit [AddCommGroup G] in
private theorem uniform_destination_image {U A : Type*} [Fintype U] [Nonempty U] [Fintype A]
    (law : FiniteLaw A) (dest : A → U) (hDest : ∀ u, law.probability (fun p => dest p = u) = 1 / (Fintype.card U : ℝ))
    (label : U → G) (x : G) : law.probability (fun p => label (dest p) = x) =
      (∑ u : U, if label u = x then 1 else 0) / (Fintype.card U : ℝ) := by
  classical
  have hMap : law.map dest = FiniteLaw.uniform U := by
    apply FiniteLaw.ext_weight
    intro u
    rw [← FiniteLaw.probability_atom (law.map dest), FiniteLaw.probability_map, hDest]
    simp [FiniteLaw.uniform, one_div]
  rw [← FiniteLaw.probability_map law dest (fun u => label u = x), hMap]
  unfold FiniteLaw.probability
  rw [sum_div]
  apply sum_congr rfl
  intro u _
  by_cases hu : label u = x <;> simp [hu, FiniteLaw.uniform, one_div]

variable {shift : I → G} {row : R → G} {col : C → G} (rows columns : Finset G)

omit [Fintype I] in
/-- Joined live walks supply the entire path family with its exact endpoint laws. -/
theorem exists_margin_path_family [Nonempty R] [Nonempty C] {L : ℕ}
    (rowWalk : ∀ r, UniformLiveWalk.{u, w} shift rows columns (fun x => Sum.inl (row x)) r L)
    (colWalk : ∀ c, UniformLiveWalk.{v, w} shift rows columns (fun y => Sum.inr (col y)) c L) :
    ∃ (Sample : Sum R C → Type w) (finite : ∀ z, Fintype (Sample z)),
      let _ := finite
      ∃ P : MarginPathFamily shift row col Sample,
      (∀ z p, (P.path z p).length ≤ L) ∧
      (∀ z p e, e ∈ P.path z p → isLiveEdge rows columns e) ∧
      (∀ x, P.rowMass x = (∑ r : R, if row r = x then 1 else 0) / (Fintype.card R : ℝ)) ∧
      (∀ y, P.columnMass y = (∑ c : C, if col c = y then 1 else 0) / (Fintype.card C : ℝ)) ∧
      (∀ r i x, P.meanLoad (.inl r) i x = @FiniteLaw.expect (rowWalk r).Sample (rowWalk r).finite
        (rowWalk r).law (fun p => pathLoad ((rowWalk r).path p) i x)) ∧
      (∀ c i x, P.meanLoad (.inr c) i x = @FiniteLaw.expect (colWalk c).Sample (colWalk c).finite
        (colWalk c).law (fun p => pathLoad ((colWalk c).path p) i x)) := by
  classical
  let Sample : Sum R C → Type w
    | .inl r => (rowWalk r).Sample
    | .inr c => (colWalk c).Sample
  let finite (z : Sum R C) : Fintype (Sample z) := match z with
    | .inl r => (rowWalk r).finite
    | .inr c => (colWalk c).finite
  let _ (z : Sum R C) : Fintype (Sample z) := finite z
  let P : MarginPathFamily shift row col Sample := {
    law := fun | .inl r => (rowWalk r).law | .inr c => (colWalk c).law
    path := fun | .inl r, p => (rowWalk r).path p | .inr c, p => (colWalk c).path p
    finish := fun | .inl r, p => .inl (row ((rowWalk r).dest p)) | .inr c, p => .inr (col ((colWalk c).dest p))
    traces := fun | .inl r, p => (rowWalk r).traces p | .inr c, p => (colWalk c).traces p
    valid := fun | .inl r, p, e, he => ((rowWalk r).valid p e he).1
                 | .inr c, p, e, he => ((colWalk c).valid p e he).1
    rowMass := fun x => (∑ r : R, if row r = x then 1 else 0) / (Fintype.card R : ℝ)
    columnMass := fun y => (∑ c : C, if col c = y then 1 else 0) / (Fintype.card C : ℝ)
    row_probability := by
      intro z x
      cases z with
      | inl r =>
        let _ := (rowWalk r).finite
        change (rowWalk r).law.probability (fun p => Sum.inl (row ((rowWalk r).dest p)) =
          (Sum.inl x : Sum G G)) = _
        simpa only [Sum.inl.injEq] using uniform_destination_image (rowWalk r).law (rowWalk r).dest
          (rowWalk r).destination row x
      | inr c =>
        let _ := (colWalk c).finite
        change (colWalk c).law.probability (fun p => Sum.inr (col ((colWalk c).dest p)) =
          (Sum.inl x : Sum G G)) = 0
        simp [FiniteLaw.probability]
    column_probability := by
      intro z y
      cases z with
      | inl r =>
        let _ := (rowWalk r).finite
        change (rowWalk r).law.probability (fun p => Sum.inl (row ((rowWalk r).dest p)) =
          (Sum.inr y : Sum G G)) = 0
        simp [FiniteLaw.probability]
      | inr c =>
        let _ := (colWalk c).finite
        change (colWalk c).law.probability (fun p => Sum.inr (col ((colWalk c).dest p)) =
          (Sum.inr y : Sum G G)) = _
        simpa only [Sum.inr.injEq] using uniform_destination_image (colWalk c).law (colWalk c).dest
          (colWalk c).destination col y }
  refine ⟨Sample, finite, P, ?_, ?_, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  · intro z
    cases z with
    | inl r => exact (rowWalk r).length
    | inr c => exact (colWalk c).length
  · intro z
    cases z with
    | inl r => exact fun p e he => ((rowWalk r).valid p e he).2
    | inr c => exact fun p e he => ((colWalk c).valid p e he).2

end HarmoniousTrees.Compact
