module

public import HarmoniousTrees.Compact.PaletteLeafExposure
public import HarmoniousTrees.Compact.AdaptiveTail

@[expose] public section

/-! Label the inactive leaves after the missing colour has been chosen. -/

namespace HarmoniousTrees.Compact

open Finset DenseExact

variable {V G : Type*} [DecidableEq V] [AddCommGroup G] [Fintype G] [DecidableEq G]

def paletteLeafScheduleLabel (initial : V → G) (leaves : List V) : ∀ n, (Fin n → G) → V → G
  | 0, _ => initial
  | n + 1, history =>
    if hn : n < leaves.length then
      Function.update (paletteLeafScheduleLabel initial leaves n (Fin.init history)) leaves[n] (history (Fin.last n))
    else paletteLeafScheduleLabel initial leaves n (Fin.init history)

theorem exists_palette_leaf_schedule_law (T : SimpleGraph V) [DecidableRel T.Adj]
    (prescribed : Finset V) (initial : V → G) (hInitial : RainbowOn T prescribed initial)
    (c : G) (hc : c ∉ batchOldColours T prescribed initial)
    (leaves : List V) (hNodup : leaves.Nodup) (hNew : ∀ v ∈ leaves, v ∉ prescribed)
    (root : V → V) (hLeaf : ∀ v ∈ leaves, IsLeafAt T v (root v) ∧ root v ∈ prescribed)
    (hBudget : ∀ j < leaves.length, ∀ label : V → G,
      let old := prescribed ∪ (leaves.take j).toFinset
      2 * ((old.image label).card + (insert c (batchOldColours T old label)).card) ≤ Fintype.card G) :
    ∃ next : ∀ j, (Fin j → G) → FiniteLaw G,
      (∀ j history f, (∀ x, 0 ≤ f x) → (next j history).expect f ≤ 2 * (FiniteLaw.uniform G).expect f) ∧
      ∀ j ≤ leaves.length, ∀ history, supportedHistory next j history →
        let old := prescribed ∪ (leaves.take j).toFinset
        let label := paletteLeafScheduleLabel initial leaves j history
        RainbowOn T old label ∧ c ∉ batchOldColours T old label := by
  classical
  let old (j : ℕ) := prescribed ∪ (leaves.take j).toFinset
  let label := paletteLeafScheduleLabel initial leaves
  let good (j : ℕ) (history : Fin j → G) :=
    RainbowOn T (old j) (label j history) ∧ c ∉ batchOldColours T (old j) (label j history)
  have hStep (j : ℕ) (hj : j < leaves.length) (history : Fin j → G) (hPast : good j history) := by
    have hLeafMem : leaves[j] ∈ leaves := List.getElem_mem hj
    have hFree : leaves[j] ∉ old j := by
      intro hv
      rcases mem_union.mp hv with hv | hv
      · exact hNew leaves[j] hLeafMem hv
      · have hi := (List.mem_take_iff_idxOf_lt hLeafMem).mp (List.mem_toFinset.mp hv)
        rw [hNodup.idxOf_getElem j hj] at hi
        omega
    exact exists_palette_leaf_law T (old j) (label j history) hPast.1 hFree
      (mem_union_left _ (hLeaf leaves[j] hLeafMem).2) (hLeaf leaves[j] hLeafMem).1
      c hPast.2 (hBudget j hj (label j history))
  choose law hAccept hDom using hStep
  let uni := FiniteLaw.uniform G
  let next (j : ℕ) (history : Fin j → G) : FiniteLaw G :=
    if hj : j < leaves.length then
      if h : good j history then law j hj history h else uni
    else uni
  refine ⟨next, ?_, ?_⟩
  · intro j history f hf
    have hUni : uni.expect f ≤ 2 * uni.expect f := by
      have h := uni.expect_le (f := fun _ => 0) hf
      rw [FiniteLaw.expect_const] at h
      linarith
    unfold next
    split_ifs with hj h
    · exact hDom j hj history h f hf
    · exact hUni
    · exact hUni
  · intro j
    induction j with
    | zero =>
      intro _ history _
      simpa only [List.take_zero, List.toFinset_nil, Finset.union_empty, paletteLeafScheduleLabel]
        using And.intro hInitial hc
    | succ j ih =>
      intro hj history hs
      have hJ : j < leaves.length := by omega
      obtain ⟨hPrefix, hWeight⟩ := hs
      have hPast : good j (Fin.init history) := ih hJ.le (Fin.init history) hPrefix
      have hW : 0 < (law j hJ (Fin.init history) hPast).weight (history (Fin.last j)) := by
        simpa only [next, dite_eq_left hJ, dite_eq_left hPast] using hWeight
      have hSites : old (j + 1) = insert leaves[j] (old j) := by
        simp only [old, List.take_succ_eq_append_getElem hJ, List.toFinset_append,
          List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
        rw [← Finset.union_assoc, Finset.union_comm _ {leaves[j]}, Finset.singleton_union]
      have hLab : label (j + 1) history =
          Function.update (label j (Fin.init history)) leaves[j] (history (Fin.last j)) := by
        simp only [label, paletteLeafScheduleLabel, dite_eq_left hJ]
      have hGood : good (j + 1) history := by
        unfold good
        rw [hSites, hLab]
        exact hAccept j hJ (Fin.init history) hPast (history (Fin.last j)) hW
      exact hGood

end HarmoniousTrees.Compact
