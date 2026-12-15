module

public import HarmoniousTrees.Compact.DenseLaneRepair
public import HarmoniousTrees.Compact.DenseMissingColour

@[expose] public section

/-! Set the missing colour by choosing both held leaves at once, with distinct new edge sums. -/

open Finset
open scoped BigOperators Classical ZMod

namespace HarmoniousTrees.CompactDense

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]
  {S : Finset V} {n : ℕ} [NeZero n] {f : V → ZMod n} {v w a b : V}
  {p : ℝ} {d : ZMod n → PathCoin}

namespace PathDraw

theorem pendant_degree (h : IsLeafAt T v a) : T.degree v = 1 := by
  have hSet : T.neighborFinset v = {a} := by
    ext x
    rw [T.mem_neighborFinset,mem_singleton]
    exact ⟨h.2 x,fun e => e.symm ▸ h.1⟩
  rw [← T.card_neighborFinset_eq_degree,hSet,card_singleton]

theorem put_pendant (hF : DensePartial T S f) (h : IsLeafAt T v a) (hv : v ∉ S) (ha : a ∈ S)
    (x : ZMod n) (hx : x ∉ S.image f) (hc : x+f a ∉ denseUsedColours T S f) :
    let g := Function.update f v x
    DensePartial T (insert v S) g ∧ (insert v S).image g = insert x (S.image f) ∧
      denseUsedColours T (insert v S) g = insert (x+f a) (denseUsedColours T S f) := by
  have hSet : S ∩ T.neighborFinset v = {a} := by
    ext y
    rw [mem_inter,T.mem_neighborFinset,mem_singleton]
    exact ⟨fun hh => h.2 _ hh.2,by rintro rfl; exact ⟨ha,h.1⟩⟩
  obtain ⟨hu,hL,hC⟩ := dense_vertex_extension T S f hF v hv x hx (fun y _ he => by rw [h.2 _ he]; exact hc)
  refine ⟨hu,hL,?_⟩
  rw [hC,hSet,image_singleton,union_comm,singleton_union]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 3200 in
theorem finish_held (hd : repairs p d) (hF : DensePartial T S f)
    (hV : IsLeafAt T v a) (hW : IsLeafAt T w b) (hv : v ∉ S) (hw : w ∉ S)
    (hne : w ≠ v) (ha : a ∈ S) (hb : b ∈ S)
    (hRoom : ((3*(expense d T S f + 3) : ℕ):ℝ) ≤ (n:ℝ)*pathMenuProbability p/2) :
    let A := insert w (insert v S)
    ∃ g : V → ZMod n, DensePartial T A g ∧ (∀ u ∈ S, g u=f u) ∧
      reservedColour T A 2 g ∉ denseUsedColours T A g ∧ expense d T A g ≤ expense d T S f + 4 := by
  intro A
  let c := reservedColour T S 2 f
  let F := forbidden d T S f
  have hBound : F.card ≤ expense d T S f := forbidden_card
  obtain ⟨x,y,hX,hY,hXY,hXA,hYB,hC,hDiff,hXc,hYc⟩ := choose_dense_held_path_leaves d hd
    (f a) (f b) c F ((Nat.cast_le.mpr (Nat.mul_le_mul_left 3 (Nat.add_le_add_right hBound 3))).trans hRoom)
  have hLabel {z : ZMod n} (hz : z ∈ Y d \ F) : z ∉ S.image f :=
    fun h => (mem_sdiff.mp hz).2 (mem_union_left _ (mem_inter.mpr ⟨h,(mem_sdiff.mp hz).1⟩))
  have hCol {z : ZMod n} (hz : z ∈ Z d \ F) : z ∉ denseUsedColours T S f :=
    fun h => (mem_sdiff.mp hz).2 (mem_union_right _ (mem_inter.mpr ⟨h,colour_start (mem_sdiff.mp hz).1⟩))
  let g := Function.update f v x
  let u := Function.update g w y
  obtain ⟨hG,hL,hK⟩ := put_pendant hF hV hv ha x (hLabel hX) (hCol hXA)
  have hKeep (z) (hz : z ∈ S) : g z = f z := Function.update_of_ne (fun h : z=v => hv (h ▸ hz)) _ _
  have hNew : y ∉ (insert v S).image g := by
    rw [show g = Function.update f v x from rfl,hL]
    exact fun h => (mem_insert.mp h).elim (Ne.symm hXY) (hLabel hY)
  have hNew' : y+g b ∉ denseUsedColours T (insert v S) g := by
    rw [hKeep b hb,show g = Function.update f v x from rfl,hK]
    exact fun h => (mem_insert.mp h).elim (Ne.symm hDiff) (hCol hYB)
  obtain ⟨hU,hL',hK'⟩ := put_pendant hG hW (fun h => (mem_insert.mp h).elim hne hw)
    (mem_insert_of_mem hb) y hNew hNew'
  have hLab : A.image u = insert y (insert x (S.image f)) := hL'.trans (congrArg (insert y) hL)
  have hUsed : denseUsedColours T A u =
      insert (y+f b) (insert (x+f a) (denseUsedColours T S f)) := by
    change denseUsedColours T _ (Function.update (Function.update f v x) w y) = _
    rw [hK',hK,show Function.update f v x b = f b from hKeep _ hb]
  refine ⟨u,hU,fun z hz => (Function.update_of_ne (fun he : z=w => hw (he ▸ hz)) _ _).trans
    (hKeep z hz),?_,?_⟩
  · have hc : reservedColour T A 2 u = c+x+y :=
      reservedColour_insert_two_leaves T S v w hv hw hne (pendant_degree hV) (pendant_degree hW) f x y
    rw [hc,hUsed]
    intro h
    rcases mem_insert.mp h with he | h
    · exact hYc he.symm
    exact (mem_insert.mp h).elim (Ne.symm hXc) (hCol hC)
  · have hGrow (z t : ZMod n) (U Q : Finset (ZMod n)) :
        (insert t (insert z U) ∩ Q).card ≤ (U ∩ Q).card+2 := by
      have hSub : insert t (insert z U) ∩ Q ⊆ insert t (insert z (U ∩ Q)) := by
        intro x hx
        simp only [mem_insert,mem_inter] at hx ⊢
        tauto
      have := card_le_card hSub
      have := card_insert_le t (insert z (U ∩ Q))
      have := card_insert_le z (U ∩ Q)
      omega
    unfold expense
    rw [hLab,hUsed]
    have := hGrow x y (S.image f) (Y d)
    have := hGrow (x+f a) (y+f b) (denseUsedColours T S f) (colours d)
    omega

end PathDraw

end

end HarmoniousTrees.CompactDense
