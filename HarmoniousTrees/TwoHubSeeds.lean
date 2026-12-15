module

public import HarmoniousTrees.TwoHubInteger

@[expose] public section

/-! Seed flow labellings for the paths and short branch configurations at two hubs. -/

namespace HarmoniousTrees.TwoShift

def pathColours : List ℤ → List ℤ
  | u :: v :: tail => (u + v) :: pathColours (v :: tail)
  | _ => []

def sites (xs : List ℤ) : Set ℤ := {x | x ∈ xs}

theorem sites_insert (x : ℤ) (xs : List ℤ) : sites (x :: xs) = insert x (sites xs) := by
  ext y
  simp [sites]

structure HubPathSeed (order : ℕ) (extraRows extraCols : List ℤ) where
  second : ℤ
  tail : List ℤ
  second_pos : 0 < second
  order_eq : tail.length + 2 = order
  endpoint : (second :: tail).getLast? = some 1
  radius : ℤ
  radius_pos : 0 < radius
  direction : ℤ → Bool
  rows_nodup : ((0 :: second :: tail) ++ extraRows).Nodup
  cols_nodup : (pathColours (0 :: second :: tail) ++ extraCols).Nodup
  flow : BoundedIntegerFlow radius (sites ((0 :: second :: tail) ++ extraRows))
    (sites (pathColours (0 :: second :: tail) ++ extraCols)) direction

namespace HubPathSeed

variable {k : ℕ} {extraRows extraCols : List ℤ}

noncomputable def lengthen (seed : HubPathSeed k extraRows extraCols) : HubPathSeed (k + 2) extraRows extraCols := by
  let a := seed.second
  let u := 4 * seed.radius
  let l := a - u
  let next := changeRun (Set.Ico l (l + a)) false seed.direction
  have ha : a ∈ sites ((0 :: seed.second :: seed.tail) ++ extraRows) := by simp [a, sites]
  obtain ⟨hU, hUC, hL, hLC, hFlow⟩ := seed.flow.lengthen_first_edge seed.second_pos (seed.flow.rows ha).2
  have hRPerm : ((0 :: u :: l :: a :: seed.tail) ++ extraRows).Perm
      (l :: u :: ((0 :: a :: seed.tail) ++ extraRows)) := by
    simp only [List.cons_append]
    exact (List.Perm.swap u 0 _).trans (((List.Perm.swap l 0 _).cons u).trans (List.Perm.swap l u _))
  have hCPerm : (pathColours (0 :: u :: l :: a :: seed.tail) ++ extraCols).Perm
      ((l + a) :: u :: (pathColours (0 :: a :: seed.tail) ++ extraCols)) := by
    simp only [pathColours, zero_add, List.cons_append]
    have hu : u + l = a := by unfold l; omega
    rw [hu]
    exact ((List.Perm.swap (l + a) a _).cons u).trans (List.Perm.swap (l + a) u _)
  have hRows : sites ((0 :: u :: l :: a :: seed.tail) ++ extraRows) =
      insert l (insert u (sites ((0 :: a :: seed.tail) ++ extraRows))) := by
    rw [← sites_insert, ← sites_insert]
    exact Set.ext fun _ => hRPerm.mem_iff
  have hCols : sites (pathColours (0 :: u :: l :: a :: seed.tail) ++ extraCols) =
      insert (l + a) (insert u (sites (pathColours (0 :: a :: seed.tail) ++ extraCols))) := by
    rw [← sites_insert, ← sites_insert]
    exact Set.ext fun _ => hCPerm.mem_iff
  have hRNe : l ≠ u := by
    have haM := (seed.flow.rows ha).2
    have hM := seed.radius_pos
    unfold l u a at *
    omega
  have hCNe : l + a ≠ u := by
    have haM := (seed.flow.rows ha).2
    have hM := seed.radius_pos
    unfold l u a at *
    omega
  refine ⟨u, l :: a :: seed.tail, by have h := seed.radius_pos; dsimp [u]; omega, ?_, ?_, u,
    by have h := seed.radius_pos; dsimp [u]; omega, next, ?_, ?_, ?_⟩
  · have h := seed.order_eq
    simp only [List.length_cons]
    omega
  · simpa [List.getLast?_cons] using seed.endpoint
  · apply hRPerm.nodup_iff.mpr
    exact List.nodup_cons.mpr ⟨(fun hm => (List.mem_cons.mp hm).elim hRNe hL),
      List.nodup_cons.mpr ⟨hU, seed.rows_nodup⟩⟩
  · apply hCPerm.nodup_iff.mpr
    exact List.nodup_cons.mpr ⟨(fun hm => (List.mem_cons.mp hm).elim hCNe hLC),
      List.nodup_cons.mpr ⟨hUC, seed.cols_nodup⟩⟩
  · rw [hRows, hCols]
    exact hFlow

end HubPathSeed

theorem bounded_of_gap_lists (values colours : List ℤ) (z M : ℤ)
    (hLeast : ∀ x ∈ values, z ≤ x) (hz : z ∈ values)
    (hColours : sites colours = sites values \ {z})
    (hValues : ∀ x ∈ values, x ∈ Set.Icc (-M) M) :
    BoundedIntegerFlow M (sites values) (sites colours) (fun x => decide (x < z)) := by
  have hzBound := hValues z hz
  refine ⟨?_, hValues, ?_, ?_, ?_⟩
  · rw [hColours]
    exact integer_flow_of_least_gap _ _ hz hLeast
  · intro x hx
    rw [hColours] at hx
    exact hValues x hx.1
  · intro x hx
    exact decide_eq_true (hx.trans_le hzBound.1)
  · intro x hx
    exact decide_eq_false (not_lt.mpr (hzBound.2.trans hx.le))

def edge_seed : HubPathSeed 2 [] [] := by
  refine ⟨1, [], by decide, rfl, rfl, 1, by decide, fun x => decide (x < 0), ?_, ?_, ?_⟩
  · decide
  · decide
  · apply bounded_of_gap_lists _ _ 0 1
    · simp
    · decide
    · ext x; simp [sites, pathColours]; omega
    · intro x hx; simp at hx; change -1 ≤ x ∧ x ≤ 1; omega

def six_edge_seed : HubPathSeed 7 [] [] := by
  refine ⟨2, [-1, 4, -4, 3, 1], by decide, rfl, rfl, 4, by decide, fun x => decide (x < -4), ?_, ?_, ?_⟩
  · decide
  · decide
  · apply bounded_of_gap_lists _ _ (-4) 4
    · intro x hx; simp at hx; omega
    · decide
    · ext x; simp [sites, pathColours]; omega
    · intro x hx; simp at hx; change -4 ≤ x ∧ x ≤ 4; omega

def midpoint_two_edge_seed : HubPathSeed 3 [-2, 3] [0, 1] := by
  refine ⟨2, [1], by decide, rfl, rfl, 3, by decide, fun x => decide (x < -2), ?_, ?_, ?_⟩
  · decide
  · decide
  · apply bounded_of_gap_lists _ _ (-2) 3
    · intro x hx; simp at hx; omega
    · decide
    · ext x; simp [sites, pathColours]; omega
    · intro x hx; simp at hx; change -3 ≤ x ∧ x ≤ 3; omega

def endpoint_two_edge_seed : HubPathSeed 3 [-2, 3] [-1, 1] := by
  refine ⟨2, [1], by decide, rfl, rfl, 3, by decide, fun x => decide (x < -2 ∨ x = -1), ?_, ?_, ?_⟩
  · decide
  · decide
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have hR : sites ([0, 2, 1] ++ [-2, 3]) = ({0, 2, 1, -2, 3} : Set ℤ) := by ext x; simp [sites]
      have hC : sites (pathColours [0, 2, 1] ++ [-1, 1]) = ({2, 3, -1, 1} : Set ℤ) := by
        ext x; simp [sites, pathColours]
      exact hR.symm ▸ hC.symm ▸ short_integer_flow
    · intro x hx; simp [sites] at hx; change -3 ≤ x ∧ x ≤ 3; omega
    · intro x hx; simp [sites, pathColours] at hx; change -3 ≤ x ∧ x ≤ 3; omega
    · intro x hx; exact decide_eq_true (Or.inl (by omega))
    · intro x hx; exact decide_eq_false (by omega)

def midpoint_four_edge_seed : HubPathSeed 5 [3] [1] := by
  refine ⟨4, [-2, 2, 1], by decide, rfl, rfl, 4, by decide, fun x => decide (x < -2), ?_, ?_, ?_⟩
  · decide
  · decide
  · apply bounded_of_gap_lists _ _ (-2) 4
    · intro x hx; simp at hx; omega
    · decide
    · ext x; simp [sites, pathColours]; omega
    · intro x hx; simp at hx; change -4 ≤ x ∧ x ≤ 4; omega

end HarmoniousTrees.TwoShift
