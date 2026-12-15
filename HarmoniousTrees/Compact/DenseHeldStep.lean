module

public import HarmoniousTrees.Compact.DenseVertexStep
public import HarmoniousTrees.Compact.DenseMissingColour
public import HarmoniousTrees.Compact.DenseHeldLeafRepair

@[expose] public section

/-! Insert the held nonleaf while keeping the colour it determines unused. -/

open Finset
open scoped Classical

namespace HarmoniousTrees.CompactDense

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {n K : ℕ} [NeZero n]

theorem insert_dense_held_nonleaf (T : SimpleGraph V) [DecidableRel T.Adj] (S : Finset V)
    (f : V → ZMod n) (hPart : DensePartial T S f) (v : V) (hv : v ∉ S)
    (d : Fin K) (hDegree : T.degree v=d.val+2)
    (a b : ZMod n) (hAdjacent : ∀ w ∈ S, T.Adj v w → f w=a ∨ f w=b)
    {p : ℝ} (draw : ZMod n → Fin 3) (hDraw : HeldLeafSuccess (K := K) p draw)
    (forbidden : Finset (ZMod n))
    (hLabels : ∀ w ∈ S.image f, draw w=2 → w ∈ forbidden)
    (hColours : ∀ w ∈ denseUsedColours T S f, draw w=2 → w ∈ forbidden)
    (hRoom : ((forbidden.card*(3+K)+2*(1+K) : ℕ) : ℝ) ≤ (n : ℝ)*p^4/2) :
    ∃ x : ZMod n, let g := Function.update f v x
      draw x=2 ∧ DensePartial T (insert v S) g ∧
      reservedColour T (insert v S) 1 g ∉ denseUsedColours T (insert v S) g ∧
      draw (reservedColour T (insert v S) 1 g)=2 ∧
      (∀ w ∈ S, T.Adj v w → draw (x+f w)=2) ∧
      (insert v S).image g=insert x (S.image f) ∧
      denseUsedColours T (insert v S) g=denseUsedColours T S f ∪
        (S ∩ T.neighborFinset v).image (fun w => x+f w) := by
  let c₀ := reservedColour T S 1 f
  obtain ⟨x,hx,hA,hB,hSpare,hAne,hBne⟩ := held_leaf_repair draw hDraw a b c₀ d forbidden hRoom
  let g := Function.update f v x
  let c := reservedColour T (insert v S) 1 g
  have hC : c=c₀-((d.val : ZMod n)+1)*x := by
    rw [show c = reservedColour T (insert v S) 1 (Function.update f v x) from rfl,
      reservedColour_insert_label T S v hv 1 f x,hDegree]
    push_cast
    ring
  have hFresh (w : V) (hw : w ∈ S) (h : T.Adj v w) : x+f w ∉ denseUsedColours T S f := by
    intro hc
    rcases hAdjacent w hw h with he | he
    · rw [he] at hc
      exact hA.2 (hColours _ hc hA.1)
    · rw [he] at hc
      exact hB.2 (hColours _ hc hB.1)
  obtain ⟨hNext,hRows,hSet⟩ := dense_vertex_extension T S f hPart v hv x (fun h => hx.2 (hLabels _ h hx.1)) hFresh
  refine ⟨x,hx.1,hNext,?_,?_,?_,hRows,hSet⟩
  · change c ∉ denseUsedColours T (insert v S) g
    rw [hSet]
    intro hc
    rcases mem_union.mp hc with he | he
    · exact hSpare.2 (hColours _ (hC ▸ he) hSpare.1)
    · obtain ⟨w,hw,he⟩ := mem_image.mp he
      obtain ⟨hS,hAdj⟩ := mem_inter.mp hw
      rcases hAdjacent w hS ((T.mem_neighborFinset _ _).mp hAdj) with h | h
      · exact hAne (hC.symm.trans (he.symm.trans (congrArg (x+·) h)))
      · exact hBne (hC.symm.trans (he.symm.trans (congrArg (x+·) h)))
  · change draw c=2
    rw [hC]
    exact hSpare.1
  · intro w hw h
    rcases hAdjacent w hw h with he | he
    · rw [he]
      exact hA.1
    · rw [he]
      exact hB.1

end

end HarmoniousTrees.CompactDense
