module

public import HarmoniousTrees.Compact.IntervalPlaces
public import HarmoniousTrees.Compact.OrdinaryBudget

@[expose] public section

/-! In the trunk-dominant case the fixed rows and the available long
intervals obey the manuscript's linear budgets. -/

namespace HarmoniousTrees.Compact.ParentDepth

open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V] (P : ParentDepth V)
  {D H : Finset V}

noncomputable def fixedShort (hRoot : P.root ∈ P.splitVertices D H) : Finset V :=
  P.splitVertices D H ∪
    ((P.runEnds D H).filter (fun v => P.runLength hRoot v < 54)).biUnion (P.run hRoot)

theorem fixedShort_card (hRoot : P.root ∈ P.splitVertices D H) :
    (P.fixedShort hRoot).card ≤ 54*(P.splitVertices D H).card := by
  let small := (P.runEnds D H).filter (fun v => P.runLength hRoot v < 54)
  have hEach (v : V) (hv : v ∈ small) : (P.run hRoot v).card ≤ 53 := by
    have hShort := (Finset.mem_filter.mp hv).2
    have hUsed := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1
    have hPos := Nat.pos_of_ne_zero (fun h => (Finset.mem_erase.mp hUsed).1 (P.eq_root v h))
    rw [P.run_card hRoot hPos]
    omega
  have hSub : small ⊆ P.splitVertices D H :=
    fun _ h => (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2
  have hUnion : (small.biUnion (P.run hRoot)).card ≤ 53*(P.splitVertices D H).card := calc
    _ ≤ ∑ v ∈ small,(P.run hRoot v).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ small,53 := Finset.sum_le_sum hEach
    _ = 53*small.card := by simp [Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ (Finset.card_le_card hSub)
  have hCard := Finset.card_union_le (P.splitVertices D H) (small.biUnion (P.run hRoot))
  change (P.fixedShort hRoot).card ≤ _ at hCard
  omega

theorem fixedShort_disjoint_places (hRoot : P.root ∈ P.splitVertices D H)
    (hClosed : ∀ v ∈ D, 0 < P.depth v → P.parent v ∈ D) {s : V × ℕ}
    (hs : s ∈ P.pathPlaces hRoot) :
    Disjoint (P.fixedShort hRoot) (P.placeVertices s) := by
  apply Finset.disjoint_left.mpr
  intro v hFix hPlace
  rcases Finset.mem_union.mp hFix with hSplit|hr
  · exact Finset.disjoint_left.mp (P.place_avoids_split hRoot hs) hPlace hSplit
  · obtain ⟨w,hw,hMem⟩ := Finset.mem_biUnion.mp hr
    obtain ⟨hEnd,hLen⟩ := Finset.mem_filter.mp hw
    have hOn := P.place_mem_run hRoot hs hPlace
    have hSite := (Finset.mem_filter.mp hs).2.1
    by_cases he : s.1 = w
    · have h := (Finset.mem_filter.mp hs).2.2
      rw [he] at h
      omega
    · have hDis := (P.run_partition hRoot hClosed).2
      exact Finset.disjoint_left.mp (hDis hSite hEnd he) hOn hMem

theorem trunk_case_budget (H ends : Finset V) (hg : P.root ∈ H) (seed : ℕ)
    (hH : H.card ≤ seed)
    (hDom : ordinaryDepth*seed ≤ (P.trunk H ends).card)
    (hEnd : (ordinaryDepth+1)*ends.card ≤ (P.trunk H ends).card)
    (hLarge : 1000 ≤ (P.trunk H ends).card) :
    let D := P.trunk H ends
    let hRoot : P.root ∈ P.splitVertices D H :=
      Finset.mem_union_left _ (Finset.mem_union_left _ hg)
    ordinaryDepth*(P.fixedShort hRoot).card ≤ 300*D.card ∧
      D.card ≤ 200*(P.pathPlaces hRoot).card := by
  intro D hRoot
  have hClosed (v : V) (hv : v ∈ D) (hPos : 0 < P.depth v) : P.parent v ∈ D :=
    P.trunk_parent hv hPos
  have hgD : P.root ∈ D := P.terminals_in_trunk (Finset.mem_union_left _ hg)
  have hSplit := P.splitVertices_card D H hgD hClosed
  have hLeaves := (Finset.card_le_card (P.trunkLeaves_subset H ends)).trans
    (Finset.card_union_le _ _)
  rw [P.terminalVertices_trunk H ends] at hSplit
  change ordinaryDepth*seed ≤ D.card at hDom
  change (ordinaryDepth+1)*ends.card ≤ D.card at hEnd
  have hSplitBound : ordinaryDepth*(P.splitVertices D H).card ≤ 5*D.card := by
    simp only [ordinaryDepth] at hDom hEnd ⊢
    omega
  have hFixed := P.fixedShort_card hRoot
  have hCover := P.pathPlaces_cover_count hRoot hClosed
  have hEndsSmall : (P.runEnds D H).card ≤ (P.splitVertices D H).card :=
    Finset.card_le_card (fun _ h => (Finset.mem_filter.mp h).2)
  have hCount : D.card-1 ≤ 150*(P.pathPlaces hRoot).card+149*(P.runEnds D H).card := by
    have hErase := Finset.card_erase_add_one hgD
    omega
  refine ⟨?_,enough_trunk_places hLarge ?_ hCount⟩
  · simp only [ordinaryDepth] at hSplitBound ⊢
    omega
  · exact (Nat.mul_le_mul_left _ hEndsSmall).trans hSplitBound

end HarmoniousTrees.Compact.ParentDepth
