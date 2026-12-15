module

public import HarmoniousTrees.Compact.GraphReturnPath
public import HarmoniousTrees.Compact.ReturnRequests

@[expose] public section

/-! Allocate digits for the actual list of matched and unmatched core-arrow
requests. Exceptional starting children use the adjusted displacement. -/

namespace HarmoniousTrees.Compact.ReservoirCoreSetup

open GroupedRankPairs

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [Fintype G.edgeSet] [DecidableRel G.Adj] {g : V}
variable {O : RootedOrientation G g} {hTree : G.IsTree}
variable {hubs candidates : Finset V} {hubLabel : V → ℤ} {Q I B : ℕ}
variable {rank : {v : V // v ∉ hubs} ≃ Rank I}
variable (core : ReservoirCoreSetup O hTree hubs candidates hubLabel (Q : ℤ) I B rank)

abbrev exceptionalVertices : Finset V := exceptionalParents Finset.univ core.providers O.totalParent B (I / B)

variable (requests : List (CoreReturnRequest {v : V // v ≠ g}))

noncomputable def actualRequestShifts (i : Fin requests.length) : ℕ :=
  let child := requests[i.val].first
  (ProviderLayout.childDisplacement core child (decide (child.val ∈ core.exceptionalVertices))).natAbs

def actualRequestStarts (i : Fin requests.length) : Finset V :=
  requests[i.val].startVertices Subtype.val core.exceptionalVertices

theorem exists_actual_request_layout (hg : g ∈ hubs) (hQ : 0 < Q) (hB : 100 ≤ B) {k M : ℕ}
    (hM : 0 < M) (hCount : requests.length ≤ I + k)
    (hParent : ∀ i : Fin requests.length, O.parent requests[i.val].first ∉ core.providers ∧
      O.parent requests[i.val].first ≠ g)
    (hMargin : 12 + 12 * k + 2 * (2 * Q / M + 1 + M) + 4 * batchCapacity B ≤ I / B) :
    Nonempty (core.ProviderLayout (Finset.univ : Finset (Fin requests.length))
      (core.actualRequestShifts requests) M (core.actualRequestStarts requests)) := by
  refine core.exists_provider_layout Finset.univ (core.actualRequestShifts requests) M (core.actualRequestStarts requests)
    hB hM (by simpa using hCount) ?_ ?_ ?_ hMargin
  · intro i _
    let child := requests[i.val].first
    exact (ProviderLayout.fixed_parent_displacement core hg hQ child (hParent i).1 (hParent i).2
      (decide (child.val ∈ core.exceptionalVertices))).2.1
  · intro i _
    exact requests[i.val].startVertices_card _ _
  · intro i _ x hx
    exact requests[i.val].startVertices_ordinary _ _ hx

theorem actual_request_first_avoids_marked_exception (hg : g ∈ hubs) (i : Fin requests.length) :
    decide (requests[i.val].first.val ∈ core.exceptionalVertices) = true → requests[i.val].first.val ∉ core.providers := by
  intro h hp
  exact Finset.disjoint_left.mp (core.exceptional_not_marked hg) (of_decide_eq_true h) (Finset.mem_insert_of_mem hp)

theorem exists_primary_request_paths (hg : g ∈ hubs) (hQ : 0 < Q) {M : ℕ}
    (layout : core.ProviderLayout (Finset.univ : Finset (Fin requests.length))
      (core.actualRequestShifts requests) M (core.actualRequestStarts requests))
    (hM : 0 < M) (hMQ : M ≤ Q)
    (hParent : ∀ i : Fin requests.length, O.parent requests[i.val].first ∉ core.providers ∧
      O.parent requests[i.val].first ≠ g) :
    ∃ path : Fin requests.length → TwoDigitPath (layout.allocation.batchDigit (m := 12 * (I / B))),
      ∀ i : Fin requests.length,
        let req := (⟨i, Finset.mem_univ i⟩ : (Finset.univ : Finset (Fin requests.length)))
        let child := requests[i.val].first
        let exceptional := decide (child.val ∈ core.exceptionalVertices)
        (path i).first = layout.allocation.batchFor req true ∧
        (path i).second = layout.allocation.batchFor req false ∧
        (path i).orientation = (ProviderLayout.childDisplacement core child exceptional).sign ∧
        ∀ values : ProviderLayout.Batch core layout → ℤ,
          let x := ProviderLayout.integerLabel core layout values child.val
          let y := x + ProviderLayout.integerLabel core layout values (O.parent child)
          (path i).start.eval values = (if child.val ∈ core.providers then 2 * x else x - if exceptional then Q else 0) ∧
          (path i).finish.eval values = (if child.val ∈ core.providers then y + x else y) := by
  classical
  suffices hp : ∀ i : Fin requests.length,
    let req := (⟨i, Finset.mem_univ i⟩ : (Finset.univ : Finset (Fin requests.length)))
    let child := requests[i.val].first
    let exceptional := decide (child.val ∈ core.exceptionalVertices)
    ∃ path : TwoDigitPath (layout.allocation.batchDigit (m := 12 * (I / B))),
      path.first = layout.allocation.batchFor req true ∧ path.second = layout.allocation.batchFor req false ∧
      path.orientation = (ProviderLayout.childDisplacement core child exceptional).sign ∧
      ∀ values : ProviderLayout.Batch core layout → ℤ,
        let x := ProviderLayout.integerLabel core layout values child.val
        let y := x + ProviderLayout.integerLabel core layout values (O.parent child)
        path.start.eval values = (if child.val ∈ core.providers then 2 * x else x - if exceptional then Q else 0) ∧
        path.finish.eval values = (if child.val ∈ core.providers then y + x else y) by
    choose path hPaths using hp
    exact ⟨path, hPaths⟩
  intro i
  let req := (⟨i, Finset.mem_univ i⟩ : (Finset.univ : Finset (Fin requests.length)))
  let child := requests[i.val].first
  let exceptional := decide (child.val ∈ core.exceptionalVertices)
  have hShift := ProviderLayout.fixed_parent_displacement core hg hQ child (hParent i).1 (hParent i).2 exceptional
  refine ProviderLayout.exists_core_child_return core layout req child exceptional
    (core.actual_request_first_avoids_marked_exception requests hg i) ?_ (hParent i).1 hShift.1 hM hMQ hShift.2.1 rfl
  intro hf
  exact (requests[i.val]).startVertices_mem Subtype.val core.exceptionalVertices (List.mem_cons_self ..) (of_decide_eq_false hf)

theorem exists_secondary_core_request_path (hg : g ∈ hubs) (hQ : 0 < Q) {M : ℕ}
    (layout : core.ProviderLayout (Finset.univ : Finset (Fin requests.length))
      (core.actualRequestShifts requests) M (core.actualRequestStarts requests))
    (hM : 0 < M) (hMQ : M ≤ Q) (i : Fin requests.length) (v : {v : V // v ≠ g})
    (hSecond : requests[i.val].second = some v) (hParent : O.parent v ∉ core.providers) (hAway : O.parent v ≠ g)
    (hOpposite : ProviderLayout.childDisplacement core v (decide (v.val ∈ core.exceptionalVertices)) =
      -ProviderLayout.childDisplacement core requests[i.val].first (decide (requests[i.val].first.val ∈ core.exceptionalVertices))) :
    let req := (⟨i, Finset.mem_univ i⟩ : (Finset.univ : Finset (Fin requests.length)))
    let exceptional := decide (v.val ∈ core.exceptionalVertices)
    ∃ path : TwoDigitPath (layout.allocation.batchDigit (m := 12 * (I / B))),
      path.first = layout.allocation.batchFor req true ∧ path.second = layout.allocation.batchFor req false ∧
      path.orientation = -(ProviderLayout.childDisplacement core requests[i.val].first
        (decide (requests[i.val].first.val ∈ core.exceptionalVertices))).sign ∧
      ∀ values : ProviderLayout.Batch core layout → ℤ,
        let x := ProviderLayout.integerLabel core layout values v.val
        let y := x + ProviderLayout.integerLabel core layout values (O.parent v)
        path.start.eval values = (if v.val ∈ core.providers then 2 * x else x - if exceptional then Q else 0) ∧
        path.finish.eval values = (if v.val ∈ core.providers then y + x else y) := by
  classical
  let req := (⟨i, Finset.mem_univ i⟩ : (Finset.univ : Finset (Fin requests.length)))
  let exceptional := decide (v.val ∈ core.exceptionalVertices)
  have hExc : exceptional = true → v.val ∉ core.providers := fun h hp =>
    (Finset.disjoint_left.mp (core.exceptional_not_marked hg)) (of_decide_eq_true h) (Finset.mem_insert_of_mem hp)
  have hStarts : exceptional = false → v.val ∈ core.actualRequestStarts requests i := by
    intro h
    apply (requests[i.val]).startVertices_mem _ _ _ (of_decide_eq_false h)
    simp [CoreReturnRequest.coreChildren, hSecond]
  have hBound := ProviderLayout.fixed_parent_displacement core hg hQ v hParent hAway exceptional
  have hMag : core.actualRequestShifts requests i = (ProviderLayout.childDisplacement core v exceptional).natAbs := by
    change _ = (ProviderLayout.childDisplacement core v (decide (v.val ∈ core.exceptionalVertices))).natAbs
    rw [hOpposite, Int.natAbs_neg]
    rfl
  obtain ⟨path, hFirst, hNext, hSign, hValues⟩ := ProviderLayout.exists_core_child_return core layout req v exceptional
    hExc hStarts hParent hBound.1 hM hMQ (hMag.trans_le hBound.2.1) hMag
  refine ⟨path, hFirst, hNext, ?_, hValues⟩
  rw [hSign]
  change (ProviderLayout.childDisplacement core v (decide (v.val ∈ core.exceptionalVertices))).sign = _
  rw [hOpposite, Int.sign_neg]

end HarmoniousTrees.Compact.ReservoirCoreSetup
