module

public import HarmoniousTrees.Compact.DenseHeldStep

@[expose] public section

/-! Attach the held leaves individually while preserving the selected missing colour. -/

open Finset
open scoped Classical

namespace HarmoniousTrees.CompactDense

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {n K : ℕ} [NeZero n]

def denseHeldBan (T : SimpleGraph V) [DecidableRel T.Adj] (S : Finset V) (f : V → ZMod n)
    (draw : ZMod n → Fin 3) (c : ZMod n) :=
  insert c ((S.image f ∪ denseUsedColours T S f).filter (fun w => draw w=2))

theorem attach_dense_held_leaves (T : SimpleGraph V) [DecidableRel T.Adj] {r : V} {p : ℝ}
    (draw : ZMod n → Fin 3) (hDraw : HeldLeafSuccess (K := K) p draw) (hK : 0 < K)
    (B : ℕ) (hRoom : ((B*(3+K)+2*(1+K) : ℕ) : ℝ) ≤ (n : ℝ)*p^4/2)
    (leaves : Finset V) (hLeaf : ∀ v ∈ leaves, IsLeafAt T v r) (S : Finset V) (f : V → ZMod n)
    (hr : r ∈ S) (hAway : Disjoint leaves S) (hPart : DensePartial T S f) (c : ZMod n)
    (hc : c=reservedColour T S 1 f) (hC : c ∉ denseUsedColours T S f)
    (hBudget : (denseHeldBan T S f draw c).card+2*leaves.card ≤ B) :
    ∃ g : V → ZMod n, DensePartial T (leaves ∪ S) g ∧ c=reservedColour T (leaves ∪ S) 1 g ∧
      c ∉ denseUsedColours T (leaves ∪ S) g ∧ (∀ w ∈ S, g w=f w) ∧
      (denseHeldBan T (leaves ∪ S) g draw c).card ≤ (denseHeldBan T S f draw c).card+2*leaves.card := by
  induction leaves using Finset.induction_on generalizing S f with
  | empty => exact ⟨f,by simpa using hPart,by simpa using hc,by simpa using hC,fun _ _ => rfl,by simp⟩
  | @insert v rest hvRest ih =>
    have hv : v ∉ S := fun h => disjoint_left.mp hAway (mem_insert_self _ _) h
    let newS := insert v S
    let F := denseHeldBan T S f draw c
    have hF : F.card ≤ B := by change F.card+2*(insert v rest).card ≤ B at hBudget; omega
    have hAllowance : ((F.card*(3+K)+2*(1+K) : ℕ) : ℝ) ≤ (n : ℝ)*p^4/2 :=
      (show ((F.card*(3+K)+2*(1+K) : ℕ) : ℝ) ≤ ((B*(3+K)+2*(1+K) : ℕ) : ℝ) by
        exact_mod_cast Nat.add_le_add_right (Nat.mul_le_mul_right _ hF) _).trans hRoom
    obtain ⟨x,hx,hXA,_,_,_,_⟩ := held_leaf_repair draw hDraw (f r) (f r) 0 ⟨0,hK⟩ F hAllowance
    let next := Function.update f v x
    let color := x+f r
    have hNonLabel : x ∉ S.image f := fun h => hx.2 (mem_insert_of_mem
      (mem_filter.mpr ⟨mem_union_left _ h,hx.1⟩))
    have hEdge := hLeaf v (mem_insert_self _ _)
    have hFresh (w : V) (_ : w ∈ S) (h : T.Adj v w) : x+f w ∉ denseUsedColours T S f := by
      rw [hEdge.2 w h]
      exact fun h => hXA.2 (mem_insert_of_mem (mem_filter.mpr ⟨mem_union_right _ h,hXA.1⟩))
    obtain ⟨hNext,hRows,hCols⟩ := dense_vertex_extension T S f hPart v hv x hNonLabel hFresh
    have hNeighbours : S ∩ T.neighborFinset v = {r} := by
      ext w
      simp only [mem_inter,mem_singleton,T.mem_neighborFinset]
      exact ⟨fun h => hEdge.2 w h.2,fun h => h.symm ▸ ⟨hr,hEdge.1⟩⟩
    rw [hNeighbours,image_singleton] at hCols
    change denseUsedColours T newS next=denseUsedColours T S f ∪ {color} at hCols
    have hC' : c ∉ denseUsedColours T newS next := by
      rw [hCols]
      intro h
      rcases mem_union.mp h with h | h
      · exact hC h
      · apply hXA.2
        change color ∈ F
        rw [← mem_singleton.mp h]
        exact mem_insert_self _ _
    have hc' : c=reservedColour T newS 1 next := by
      have hDeg : T.degree v=1 := (SimpleGraph.degree_eq_one_iff_existsUnique_adj).mpr ⟨r,hEdge.1,hEdge.2⟩
      change c=reservedColour T (insert v S) 1 (Function.update f v x)
      rw [reservedColour_insert_label T S v hv 1 f x,hDeg]
      simpa using hc
    have hBan : (denseHeldBan T newS next draw c).card ≤ F.card+2 := by
      have hSub : denseHeldBan T newS next draw c ⊆ insert x (insert color F) := by
        intro w hw
        rw [denseHeldBan,hRows,hCols] at hw
        rcases mem_insert.mp hw with rfl | hw
        · exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))
        · obtain ⟨ha,hb⟩ := mem_filter.mp hw
          rcases mem_union.mp ha with ha | ha
          · rcases mem_insert.mp ha with rfl | ha
            · exact mem_insert_self _ _
            · exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨mem_union_left _ ha,hb⟩)))
          · rcases mem_union.mp ha with ha | ha
            · exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨mem_union_right _ ha,hb⟩)))
            · exact mem_insert_of_mem (mem_insert.mpr (Or.inl (mem_singleton.mp ha)))
      exact (card_le_card hSub).trans ((card_insert_le _ _).trans (Nat.add_le_add_right (card_insert_le _ _) 1))
    have hAway' : Disjoint rest newS := disjoint_left.mpr fun w hw hs =>
      (mem_insert.mp hs).elim (fun h => hvRest (h ▸ hw)) (fun h => disjoint_left.mp hAway (mem_insert_of_mem hw) h)
    have hBudget' : (denseHeldBan T newS next draw c).card+2*rest.card ≤ B := by
      rw [card_insert_of_notMem hvRest] at hBudget
      change F.card+2*(rest.card+1) ≤ B at hBudget
      omega
    obtain ⟨g,hFull,hBalance,hColor,hExt,hCount⟩ := ih (fun w hw => hLeaf w (mem_insert_of_mem hw))
      newS next (mem_insert_of_mem hr) hAway' hNext hc' hC' hBudget'
    have hSet : rest ∪ newS=insert v rest ∪ S := by ext w; simp [newS]
    rw [hSet] at hFull hBalance hColor hCount
    refine ⟨g,hFull,hBalance,hColor,fun w hw => ?_,?_⟩
    · exact (hExt w (mem_insert_of_mem hw)).trans (Function.update_of_ne (fun h : w=v => hv (h ▸ hw)) _ _)
    · rw [card_insert_of_notMem hvRest]
      change (denseHeldBan T (insert v rest ∪ S) g draw c).card ≤ F.card+2*(rest.card+1)
      omega

end

end HarmoniousTrees.CompactDense
