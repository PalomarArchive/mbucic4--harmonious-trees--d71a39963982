module

public import HarmoniousTrees.TwoRootedChains
public import HarmoniousTrees.Compact.AffineChoices

@[expose] public section

/-! The affine rows of one of the three compact closing groups. -/

namespace HarmoniousTrees.Compact

open RootedChains TwoRootedChains

def rawStart : RawRow := ⟨start,0⟩

def RawEarlier (assigned : List RawRow) (input : RawRow) : List RawRow → Prop
  | [] => True
  | shift :: rest =>
    shift ∈ assigned ∧ RawEarlier (input :: assigned) (rawAdd input shift) rest

theorem RawEarlier.projection {assigned shifts : List RawRow} {input : RawRow}
    (h : RawEarlier assigned input shifts) :
    EarlierParents (assigned.map RawRow.coeff) input.coeff (shifts.map RawRow.coeff) := by
  induction shifts generalizing assigned input with
  | nil => trivial
  | cons shift rest ih =>
    exact ⟨List.mem_map_of_mem h.1, ih h.2⟩

structure ClosingGroup where
  seeds : List RawRow
  shifts : List RawRow
  seeds_nodup : seeds.Nodup
  seeds_coeff : ∀ seed ∈ seeds, seed.coeff.1 = 0 ∧ 0 < seed.coeff.2
  nonempty : shifts ≠ []
  earlier : RawEarlier seeds rawStart shifts

namespace ClosingGroup

def chainLabels (g : ClosingGroup) : List RawRow := labels rawAdd rawStart g.shifts

def terminal (g : ClosingGroup) : RawRow := output rawAdd rawStart g.shifts

def rows (g : ClosingGroup) : List RawRow := g.seeds ++ g.chainLabels

theorem terminal_coeff (g : ClosingGroup) :
    g.terminal.coeff = output plus start (g.shifts.map RawRow.coeff) := by
  simpa only [terminal,rawStart] using
    (map_chain_output rawAdd plus RawRow.coeff (fun _ _ => rfl) rawStart g.shifts).symm

theorem chainLabels_coeff (g : ClosingGroup) :
    g.chainLabels.map RawRow.coeff = labels plus start (g.shifts.map RawRow.coeff) := by
  simpa only [chainLabels,rawStart] using
    (map_chain_labels rawAdd plus RawRow.coeff (fun _ _ => rfl) rawStart g.shifts).symm

private theorem seed_projection (g : ClosingGroup) :
    g.seeds.map RawRow.coeff = forestParents (g.seeds.map (fun s => s.coeff.2)) := by
  rw [forestParents,List.map_map]
  apply List.map_congr_left
  intro s hs
  exact Prod.ext (g.seeds_coeff s hs).1 rfl

theorem chain_trace_data (g : ClosingGroup) :
    ((g.chainLabels.map RawRow.coeff) ++ [g.terminal.coeff]).Nodup ∧
    (∀ u ∈ (g.chainLabels.map RawRow.coeff) ++ [g.terminal.coeff], 0 < u.1) ∧
    0 < g.terminal.coeff.2 := by
  have hValid := g.earlier.projection
  rw [g.seed_projection] at hValid
  have hm (m : ℕ) (h : m ∈ g.seeds.map (fun s => s.coeff.2)) : 0 < m := by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp h
    exact (g.seeds_coeff s hs).2
  obtain ⟨hn, hp, hB⟩ := forest_trace_data _ _ hm hValid
  have hNe : g.shifts.map RawRow.coeff ≠ [] := by simpa using g.nonempty
  simpa only [g.chainLabels_coeff,g.terminal_coeff,trace] using And.intro hn ⟨hp,hB hNe⟩

theorem A_pos (g : ClosingGroup) : 0 < g.terminal.coeff.1 :=
  g.chain_trace_data.2.1 _ (by simp)

theorem B_pos (g : ClosingGroup) : 0 < g.terminal.coeff.2 := g.chain_trace_data.2.2

theorem rows_nodup (g : ClosingGroup) : g.rows.Nodup := by
  obtain ⟨hn,hPos,_⟩ := g.chain_trace_data
  have hdn := (List.nodup_append.mp hn).1
  refine List.nodup_append.mpr ⟨g.seeds_nodup,hdn.of_map,?_⟩
  intro s hs l hl he
  subst l
  have h := hPos s.coeff (List.mem_append_left _ (List.mem_map_of_mem hl))
  rw [(g.seeds_coeff s hs).1] at h
  omega

theorem chain_label_coeff_data (g : ClosingGroup) {row : RawRow} (h : row ∈ g.chainLabels) :
    row.coeff ≠ g.terminal.coeff ∧ row.coeff.2 ≤ g.terminal.coeff.2 :=
  ⟨(List.nodup_append.mp g.chain_trace_data.1).2.2 _
    (List.mem_map_of_mem h) _ (by simp), by
      rw [g.terminal_coeff]
      have he : row.coeff ∈ g.chainLabels.map RawRow.coeff := List.mem_map_of_mem h
      rw [g.chainLabels_coeff] at he
      exact (chain_coefficients_le_output _ _ he).2⟩

theorem row_zero_second (g : ClosingGroup) {row : RawRow} (h : row ∈ g.rows)
    (hZero : row.coeff.2 = 0) : row = rawStart := by
  rcases List.mem_append.mp h with hSeed | hChain
  · exact (Nat.ne_of_gt (g.seeds_coeff row hSeed).2 hZero).elim
  · obtain ⟨shift,rest,he⟩ := List.exists_cons_of_ne_nil g.nonempty
    have hRaw : row ∈ rawStart :: labels rawAdd (rawAdd rawStart shift) rest := by
      simpa only [chainLabels,he,labels] using hChain
    rcases List.mem_cons.mp hRaw with hFirst | hTail
    · exact hFirst
    · have hEarlier := g.earlier
      rw [he] at hEarlier
      have hShift : 0 < shift.coeff.2 := (g.seeds_coeff shift hEarlier.1).2
      have hFormal : row.coeff ∈ labels plus (plus start shift.coeff) (rest.map RawRow.coeff) := by
        have hMem : row.coeff ∈ (labels rawAdd (rawAdd rawStart shift) rest).map RawRow.coeff :=
          List.mem_map_of_mem hTail
        rw [← map_chain_labels rawAdd plus RawRow.coeff (fun _ _ => rfl)] at hMem
        exact hMem
      have hBounds := (trace_bounds _ _ (List.mem_append_left _
        hFormal : row.coeff ∈ trace (plus start shift.coeff) (rest.map RawRow.coeff))).2
      simp only [plus,start,zero_add,hZero] at hBounds
      omega

theorem row_endpoints (g : ClosingGroup) {row : RawRow} (h : row ∈ g.rows) :
    EndpointShape (g.terminal.coeff.2 : ℤ) (solved g.terminal.coeff row.coeff) := by
  let t := g.terminal.coeff
  have hA : 0 < t.1 := g.A_pos
  have hB : 0 < t.2 := g.B_pos
  rcases List.mem_append.mp h with hSeed | hChain
  · have ⟨ha,hb⟩ := g.seeds_coeff row hSeed
    have hNZ : (solved t row.coeff).1 ≠ 0 := by
      simp only [solved, ha, Nat.cast_zero, mul_zero,zero_sub,neg_ne_zero]
      exact mul_ne_zero (by omega) (by omega)
    exact ⟨fun hz => by simp [solved] at hz; omega, fun he => (hNZ he).elim⟩
  · obtain ⟨hDiff,hLe⟩ := g.chain_label_coeff_data hChain
    constructor
    · intro hb
      have hb' : row.coeff.2 = 0 := by simpa [solved] using hb
      simp [solved,g.row_zero_second h hb',rawStart,start]
    · intro ha
      have hz : row.coeff.2 ≠ 0 := by
        intro hb
        have hp : 0 < row.coeff.1 :=
          g.chain_trace_data.2.1 _ (List.mem_append_left _ (List.mem_map_of_mem hChain))
        have h : (t.2 : ℤ) * row.coeff.1 ≠ 0 := mul_ne_zero (by omega) (by omega)
        exact h (by simpa [solved,t,hb] using ha)
      have hNe : row.coeff.2 ≠ t.2 := by
        intro hb
        have hDiff' : row.coeff ≠ t := hDiff
        apply hDiff'
        apply solved_injective hB
        rw [solves_terminal]
        exact Prod.ext ha (by simp [solved,hb])
      dsimp only [t] at hNe
      simp only [solved]
      omega

theorem solved_rows_nodup (g : ClosingGroup) :
    (g.rows.map (solveGroup g.terminal)).Nodup :=
  g.rows_nodup.map (fun _ _ he => solve_group_injective g.B_pos he)

end ClosingGroup

end HarmoniousTrees.Compact
