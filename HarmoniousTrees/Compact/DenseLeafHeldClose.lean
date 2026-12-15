module

public import HarmoniousTrees.Compact.DenseLeafResidual
public import HarmoniousTrees.Compact.DenseHeldStep
public import HarmoniousTrees.Compact.DenseLeafRepairBatch

@[expose] public section

/-! Expose the last nonleaf and its leaves, then finish the pending leaf matching. -/

open Finset
open scoped Classical

namespace HarmoniousTrees.CompactDense

open DenseExact

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {n K : ℕ} [NeZero n]

theorem expose_dense_held_nonleaf (T : SimpleGraph V) [DecidableRel T.Adj] (S : Finset V)
    (f : V → ZMod n) (hPart : DensePartial T S f) (v : V) (hv : v ∉ S)
    (hEarlier : (S ∩ T.neighborFinset v).card ≤ 2)
    (hDegree : 2 ≤ T.degree v) (hDegree' : T.degree v < K+2)
    {p : ℝ} (draw : ZMod n → Fin 3) (hDraw : HeldLeafSuccess (K := K) p draw)
    (c₀ : ZMod n) (B : ℕ) (hRoom : ((B*(3+K)+2*(1+K) : ℕ) : ℝ) ≤ (n : ℝ)*p^4/2)
    (hCost : (denseHeldBan T S f draw c₀).card ≤ B) :
    ∃ g : V → ZMod n, let c := reservedColour T (insert v S) 1 g
      DensePartial T (insert v S) g ∧ (∀ u ∈ S, g u=f u) ∧
      c ∉ denseUsedColours T (insert v S) g ∧
      (denseHeldBan T (insert v S) g draw c).card ≤ (denseHeldBan T S f draw c₀).card+4 := by
  let W := S ∩ T.neighborFinset v
  let F := denseHeldBan T S f draw c₀
  obtain ⟨a,b,hCover⟩ := two_values_cover (W.image f) (card_image_le.trans hEarlier)
  let d : Fin K := ⟨T.degree v - 2,by omega⟩
  have hD : T.degree v=d.val+2 := by dsimp only [d]; omega
  have hAdj (w) (hw : w ∈ S) (h : T.Adj v w) : f w=a ∨ f w=b :=
    hCover _ (mem_image_of_mem f (mem_inter.mpr ⟨hw,(T.mem_neighborFinset _ _).mpr h⟩))
  have hAllowance : ((F.card*(3+K)+2*(1+K) : ℕ) : ℝ) ≤ (n : ℝ)*p^4/2 :=
    (Nat.cast_le.mpr (Nat.add_le_add_right (Nat.mul_le_mul_right _ hCost) _)).trans hRoom
  obtain ⟨x,_,hNext,hFresh,_,_,hRows,hCols⟩ := insert_dense_held_nonleaf T S f hPart v hv d hD a b hAdj
    draw hDraw F (fun _ hw he => mem_insert_of_mem (mem_filter.mpr ⟨mem_union_left _ hw,he⟩))
      (fun _ hw he => mem_insert_of_mem (mem_filter.mpr ⟨mem_union_right _ hw,he⟩)) hAllowance
  let g := Function.update f v x
  let c := reservedColour T (insert v S) 1 g
  let new := W.image (fun w => x+f w)
  refine ⟨g,hNext,fun u hu => Function.update_of_ne (fun e : u=v => hv (e ▸ hu)) _ _,hFresh,?_⟩
  have hSub : denseHeldBan T (insert v S) g draw c ⊆ insert c (insert x (F ∪ new)) := by
    intro z hz
    change (insert v S).image g=insert x (S.image f) at hRows
    change denseUsedColours T (insert v S) g=denseUsedColours T S f ∪ new at hCols
    rw [denseHeldBan,hRows,hCols] at hz
    rcases mem_insert.mp hz with rfl | hz
    · exact mem_insert_self _ _
    apply mem_insert_of_mem
    obtain ⟨hm,hz⟩ := mem_filter.mp hz
    rcases mem_union.mp hm with hm | hm
    · rcases mem_insert.mp hm with rfl | hm
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_union_left _ (mem_insert_of_mem (mem_filter.mpr ⟨mem_union_left _ hm,hz⟩)))
    · rcases mem_union.mp hm with hm | hm
      · exact mem_insert_of_mem (mem_union_left _ (mem_insert_of_mem (mem_filter.mpr ⟨mem_union_right _ hm,hz⟩)))
      · exact mem_insert_of_mem (mem_union_right _ hm)
  have hn : new.card ≤ 2 := card_image_le.trans hEarlier
  refine (card_le_card hSub).trans ((card_insert_le _ _).trans ?_)
  have hx := card_insert_le x (F ∪ new)
  have hu := card_union_le F new
  change (insert x (F ∪ new)).card+1 ≤ F.card+4
  omega

set_option maxHeartbeats 500000 in
theorem finish_dense_leaf_residual (T : SimpleGraph V) [DecidableRel T.Adj] (hTree : T.IsTree)
    (hN : Fintype.card V=n) (pending : Finset V) (parent : pending → ↑(pendingᶜ : Finset V))
    (hParent : Function.Injective parent) (hLeaf : ∀ v : pending, IsLeafAt T v.val (parent v).val)
    (v : V) (leaves S : Finset V) (hv : v ∉ S) (hHeld : ∀ w ∈ leaves, IsLeafAt T w v)
    (hApart : Disjoint leaves (insert v S)) (hAll : leaves ∪ insert v S=pendingᶜ)
    (hEarlier : (S ∩ T.neighborFinset v).card ≤ 2)
    (hDegree : 2 ≤ T.degree v) (hDegree' : T.degree v < K+2)
    (f : V → ZMod n) (hPart : DensePartial T S f) (hRoot : ∃ u ∈ S, f u=0)
    (hMarks : ∀ w : pending, (parent w).val ∈ S ∧ f (parent w) ≠ 0)
    {p : ℝ} (draw : ZMod n → Fin 3) (hDraw : HeldLeafSuccess (K := K) p draw)
    (c₀ : ZMod n) (B : ℕ) (hRoom : ((B*(3+K)+2*(1+K) : ℕ) : ℝ) ≤ (n : ℝ)*p^4/2)
    (hCost : (denseHeldBan T S f draw c₀).card+4+2*leaves.card ≤ B)
    (b e : ℝ) (hExact : DenseExactSampleGood (leafZeroSumModel draw) b)
    (hSize : ∀ i, |((leafModel draw i).card : ℝ)-pending.card| ≤ e)
    (hSmall : 2*(B : ℝ)+e ≤ (n : ℝ)^(1-50*b))
    (hMiss : (missedLeafMarks (denseLeafMarks pending parent) f draw).card ≤ B) :
    ∃ label : V → ZMod n, IsRainbowBijection T label := by
  obtain ⟨g,hG,hAgree,hFresh,hBan⟩ := expose_dense_held_nonleaf T S f hPart v hv hEarlier hDegree
    hDegree' draw hDraw c₀ B hRoom (by omega)
  let c := reservedColour T (insert v S) 1 g
  have hCap : (denseHeldBan T (insert v S) g draw c).card+2*leaves.card ≤ B :=
    (Nat.add_le_add_right hBan _).trans hCost
  obtain ⟨u,hU,hRes,hSpare,hOld,hBound⟩ := attach_dense_held_leaves T draw hDraw (by omega) B hRoom
    leaves hHeld (insert v S) g (mem_insert_self _ _) hApart hG c rfl hFresh hCap
  rw [hAll] at hU hRes hSpare hBound
  have hKeep (x) (hx : x ∈ S) : u x=f x := (hOld x (mem_insert_of_mem hx)).trans (hAgree x hx)
  have hNewRoot : ∃ r ∈ (pendingᶜ : Finset V), u r=0 := by
    obtain ⟨r,hr,he⟩ := hRoot
    exact ⟨r,by rw [← hAll]; exact mem_union_right _ (mem_insert_of_mem hr),(hKeep _ hr).trans he⟩
  have hMark (w : pending) : u (parent w) ≠ 0 := by
    rw [hKeep _ (hMarks w).1]
    exact (hMarks w).2
  have hSame : missedLeafMarks (denseLeafMarks pending parent) u draw =
      missedLeafMarks (denseLeafMarks pending parent) f draw := by
    apply filter_congr
    intro x hx
    obtain ⟨w,_,rfl⟩ := mem_image.mp hx
    rw [hKeep _ (hMarks w).1]
  rw [← hSame] at hMiss
  have hPay := hBound.trans hCap
  rw [hRes] at hSpare hPay
  obtain ⟨label,hRain,_⟩ := close_dense_leaf_residual T hTree hN pending parent hParent hLeaf u hU
    hSpare hNewRoot hMark draw b e B hExact hSize hSmall hMiss hPay
  exact ⟨label,hRain⟩

end
end HarmoniousTrees.CompactDense
