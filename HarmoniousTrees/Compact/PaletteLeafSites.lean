module

public import HarmoniousTrees.Compact.PaletteLeafSchedule
public import HarmoniousTrees.Compact.ReserveExposure

@[expose] public section

/-! The two deleted sites of an inactive leaf are translates of fixed singletons. -/

namespace HarmoniousTrees.Compact

open Finset TradePlacement

variable {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ} [NeZero n]

def paletteLeafOffset (initial : V → ZMod n) (leaves : List V) (root : V → V) (j : ℕ) (side : Bool) :
    ZMod n :=
  if h : j < leaves.length then if side then initial (root leaves[j]) else 0 else 0

theorem palette_leaf_sites (T : SimpleGraph V) [DecidableRel T.Adj]
    (prescribed : Finset V) (initial : V → ZMod n)
    (leaves : List V) (hNodup : leaves.Nodup) (hNew : ∀ v ∈ leaves, v ∉ prescribed)
    (root : V → V) (hLeaf : ∀ v ∈ leaves, IsLeafAt T v (root v) ∧ root v ∈ prescribed)
    (k : ℕ) (hk : k ≤ leaves.length) (history : Fin k → ZMod n) :
    let sites := prescribed ∪ (leaves.take k).toFinset
    let f := paletteLeafScheduleLabel initial leaves k history
    let extra := reserveSites (fun _ => ∅) (fun j s => {paletteLeafOffset initial leaves root j s}) k history
    (∀ v ∈ prescribed, f v = initial v) ∧
    reservedColour T sites 1 f = reservedColour T prescribed 1 initial ∧
    sites.image f = prescribed.image initial ∪ extra false ∧
    batchOldColours T sites f = batchOldColours T prescribed initial ∪ extra true := by
  classical
  induction k with
  | zero => simp [paletteLeafScheduleLabel, reserveSites]
  | succ j ih =>
    have hj : j < leaves.length := hk
    let old := prescribed ∪ (leaves.take j).toFinset
    let label := paletteLeafScheduleLabel initial leaves j (Fin.init history)
    let extra := reserveSites (fun _ => ∅) (fun k s => {paletteLeafOffset initial leaves root k s})
      j (Fin.init history)
    let v := leaves[j]
    let z := history (Fin.last j)
    have hm : v ∈ leaves := List.getElem_mem hj
    have hFree : v ∉ old := by
      intro hv
      rcases mem_union.mp hv with h | h
      · exact hNew _ hm h
      · have hi := (List.mem_take_iff_idxOf_lt hm).mp (List.mem_toFinset.mp h)
        dsimp only [v] at hi
        rw [hNodup.idxOf_getElem j hj] at hi
        omega
    have hSites : prescribed ∪ (leaves.take (j + 1)).toFinset = insert v old := by
      simp only [old, List.take_succ_eq_append_getElem hj, List.toFinset_append,
        List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
      rw [← Finset.union_assoc, Finset.union_comm _ {leaves[j]}, Finset.singleton_union]
    have hLabel : paletteLeafScheduleLabel initial leaves (j + 1) history = Function.update label v z := by
      simp only [paletteLeafScheduleLabel, dite_eq_left hj] <;> rfl
    obtain ⟨hAt, hC, hRows, hCols⟩ := ih hj.le (Fin.init history)
    have hAgree (x : V) (hx : x ∈ old) : Function.update label v z x = label x :=
      Function.update_of_ne (show x ≠ v from fun he => hFree (he ▸ hx)) _ _
    obtain ⟨hL, hRoot⟩ := hLeaf v hm
    have hOnly : old.filter (T.Adj v) = {root v} := by
      ext x
      rw [mem_filter, mem_singleton]
      exact ⟨fun h => hL.2 _ h.2, fun he => he.symm ▸ ⟨mem_union_left _ hRoot,hL.1⟩⟩
    dsimp only
    rw [hSites, hLabel]
    refine ⟨fun x hx => (hAgree x (mem_union_left _ hx)).trans (hAt x hx), ?_, ?_, ?_⟩
    · exact (reservedColour_inactive_leaf T old label hFree hL z).trans hC
    · have hOld : old.image (Function.update label v z) = prescribed.image initial ∪ extra false :=
        (image_congr hAgree).trans hRows
      rw [image_insert, Function.update_self, hOld]
      simp [extra, reserveSites, translated, paletteLeafOffset, hj, z, ← union_assoc]
    · have hEdge : batchOldColours T old label = batchOldColours T prescribed initial ∪ extra true := hCols
      have hParent : label (root v) = initial (root v) := hAt _ hRoot
      rw [batchOldColours_insert T old label hFree z, hEdge, hOnly, image_singleton, hParent]
      simp [extra, reserveSites, translated, paletteLeafOffset, hj, z, v, ← union_assoc, add_comm]

end HarmoniousTrees.Compact
