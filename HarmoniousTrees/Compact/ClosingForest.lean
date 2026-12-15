module

public import HarmoniousTrees.Compact.ClosingResidues
public import HarmoniousTrees.BoundaryOrderedForest

@[expose] public section

/-! Realize the raw closing forms on an actual parent-ordered graph forest. -/

namespace HarmoniousTrees.Compact

open RootedChains TwoRootedChains

def rawShifts (prior : List RawRow) (input : RawRow) : List ℕ → List RawRow
  | [] => []
  | p :: rest =>
    let shift := prior[p]?.getD rawStart
    shift :: rawShifts (prior ++ [input]) (rawAdd input shift) rest

@[simp] theorem rawShifts_length (prior : List RawRow) (input : RawRow) (parents : List ℕ) :
    (rawShifts prior input parents).length = parents.length := by
  induction parents generalizing prior input with
  | nil => rfl
  | cons p rest ih => simp [rawShifts,ih]

theorem rawShifts_earlier {prior assigned : List RawRow} {input : RawRow} {parents : List ℕ}
    (h : ValidParents prior.length parents) (hPrior : ∀ p ∈ prior, p ∈ assigned) :
    RawEarlier assigned input (rawShifts prior input parents) := by
  induction parents generalizing prior assigned input with
  | nil => trivial
  | cons p rest ih =>
    obtain ⟨hp,hRest⟩ := h
    have hFound : prior[p]?.getD rawStart ∈ prior := by
      rw [List.getElem?_eq_getElem hp]
      exact List.getElem_mem _
    refine ⟨hPrior _ hFound, ih (by simpa using hRest) ?_⟩
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · exact List.mem_cons_of_mem _ (hPrior _ hq)
    · exact List.mem_cons.mpr (Or.inl (List.mem_singleton.mp hq))

theorem rawShifts_final_lookup {prior : List RawRow} {input : RawRow} {parents : List ℕ}
    (h : ValidParents prior.length parents) :
    let shifts := rawShifts prior input parents
    let final := prior ++ labels rawAdd input shifts
    shifts = parents.map (fun i => final[i]?.getD rawStart) := by
  induction parents generalizing prior input with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨hp,hRest⟩ := h
    let shift := prior[p]?.getD rawStart
    let other := rawShifts (prior ++ [input]) (rawAdd input shift) rest
    change shift :: other = (p :: rest).map
      (fun i => (prior ++ (input :: labels rawAdd (rawAdd input shift) other))[i]?.getD rawStart)
    congr 1
    · exact (congrArg (fun x => x.getD rawStart) (List.getElem?_append_left hp)).symm
    · simpa only [other,List.append_assoc,List.singleton_append] using
        ih (prior := prior ++ [input]) (input := rawAdd input shift) (by simpa using hRest)

theorem chain_colours_zip {α : Type} (add : α → α → α) (input : α) (shifts : List α) :
    colours add input shifts = List.zipWith add (labels add input shifts) shifts := by
  induction shifts generalizing input with
  | nil => rfl
  | cons s rest ih => simp [colours,labels,ih]

namespace ClosingForest

variable {V : Type*} {G : SimpleGraph V} {root : V} {O : RootedOrientation G root}
  {seeds : List V} {order : List {v : V // v ≠ root}}

def group (F : O.BoundaryOrderedForest seeds order) (seedRows : List RawRow)
    (hLength : seedRows.length = seeds.length) (hSeeds : seedRows.Nodup)
    (hCoeff : ∀ s ∈ seedRows, s.coeff.1 = 0 ∧ 0 < s.coeff.2) (hOrder : order ≠ []) :
    ClosingGroup where
  seeds := seedRows
  shifts := rawShifts seedRows rawStart F.parents
  seeds_nodup := hSeeds
  seeds_coeff := hCoeff
  nonempty := by
    intro he
    have hLen := congrArg List.length he
    simp only [rawShifts_length,RootedOrientation.BoundaryOrderedForest.parents,List.length_ofFn,
      List.length_nil,List.length_eq_zero_iff] at hLen
    exact hOrder hLen
  earlier := rawShifts_earlier (by simpa only [hLength] using F.parents_valid) (fun _ h => h)

theorem colour_values {A : Type} (F : O.BoundaryOrderedForest seeds order)
    (value : V → A) (add : A → A → A) (evaluate : RawRow → A)
    (hAdd : ∀ u v, evaluate (rawAdd u v) = add (evaluate u) (evaluate v))
    (prior : List RawRow) (input : RawRow)
    (hSeeds : seeds.map value = prior.map evaluate)
    (hRows : order.map (value ∘ Subtype.val) =
      (labels rawAdd input (rawShifts prior input F.parents)).map evaluate) :
    order.map (fun v => add (value v.val) (value (O.parent v))) =
      (colours rawAdd input (rawShifts prior input F.parents)).map evaluate := by
  have hLen : prior.length = seeds.length := by
    simpa only [List.length_map] using congrArg List.length hSeeds.symm
  have hParents := rawShifts_final_lookup (prior := prior) (input := input)
    (hLen.symm ▸ F.parents_valid)
  rw [map_endpoint_sums,chain_colours_zip]
  change List.zipWith add (order.map (value ∘ Subtype.val)) (order.map (value ∘ O.parent)) = _
  rw [F.parent_values value (evaluate rawStart),hRows,List.map_append,List.map_map,hSeeds,hRows,
    ← List.map_append,List.map_zipWith,List.zipWith_map]
  simp only [List.getElem?_map,Option.getD_map,hAdd]
  have hMap := congrArg (List.map evaluate) hParents
  simp only [List.map_map,Function.comp_def] at hMap
  rw [← List.zipWith_map_right,← hMap,List.zipWith_map_right]

end ClosingForest

end HarmoniousTrees.Compact
