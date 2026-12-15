module

public import HarmoniousTrees.Compact.DenseHeldLeaves

@[expose] public section

/-! Repair a collection of unrelated vertices with at most two earlier neighbours. -/

open Finset
open scoped Classical

namespace HarmoniousTrees.CompactDense

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {n K : ℕ} [NeZero n]

theorem two_values_cover {A : Type*} [DecidableEq A] [Nonempty A] (s : Finset A) (h : s.card ≤ 2) :
    ∃ a b, ∀ w ∈ s, w=a ∨ w=b := by
  by_cases hS : s.Nonempty
  · obtain ⟨a,ha⟩ := hS
    let rest := s.erase a
    have hs : rest.card ≤ 1 := by rw [card_erase_of_mem ha]; omega
    by_cases hR : rest.Nonempty
    · obtain ⟨b,hb⟩ := hR
      exact ⟨a,b,fun w hw => by
        by_cases he : w=a
        · exact Or.inl he
        · exact Or.inr (card_le_one_iff.mp hs (mem_erase.mpr ⟨he,hw⟩) hb)⟩
    · exact ⟨a,a,fun w hw => Or.inl (by by_contra h; exact hR ⟨w,mem_erase.mpr ⟨h,hw⟩⟩)⟩
  · exact ⟨Classical.choice ‹Nonempty A›,Classical.choice ‹Nonempty A›,fun w hw => (hS ⟨w,hw⟩).elim⟩

theorem repair_dense_leaf_vertex (T : SimpleGraph V) [DecidableRel T.Adj] (draw : ZMod n → Fin 3)
    {p : ℝ} (hDraw : HeldLeafSuccess (K := K) p draw) (hK : 0 < K)
    (S : Finset V) (f : V → ZMod n) (hPart : DensePartial T S f) (c : ZMod n)
    (v : V) (hv : v ∉ S) (hEarlier : (S ∩ T.neighborFinset v).card ≤ 2)
    (hRoom : ((((denseHeldBan T S f draw c).card*(3+K)+2*(1+K) : ℕ)) : ℝ) ≤ (n : ℝ)*p^4/2) :
    ∃ x, let g := Function.update f v x
      DensePartial T (insert v S) g ∧ draw x=2 ∧
      (∀ w ∈ S, T.Adj v w → draw (x+f w)=2 ∧ x+f w ≠ c) ∧
      (c ∉ denseUsedColours T S f → c ∉ denseUsedColours T (insert v S) g) ∧
      (∀ y ∈ denseUsedColours T (insert v S) g, draw y ≠ 2 → y ∈ denseUsedColours T S f) ∧
      (denseHeldBan T (insert v S) g draw c).card ≤ (denseHeldBan T S f draw c).card+3 := by
  let W := S ∩ T.neighborFinset v
  let F := denseHeldBan T S f draw c
  obtain ⟨a,b,hCover⟩ := two_values_cover (W.image f) (card_image_le.trans hEarlier)
  obtain ⟨x,hx,ha,hb,_,_,_⟩ := held_leaf_repair draw hDraw a b 0 ⟨0,hK⟩ F hRoom
  let g := Function.update f v x
  have hValues (w : V) (hw : w ∈ S) (h : T.Adj v w) : draw (x+f w)=2 ∧ x+f w ∉ F := by
    have hh := hCover (f w) (mem_image_of_mem _ (mem_inter.mpr ⟨hw,(T.mem_neighborFinset v w).mpr h⟩))
    exact hh.elim (fun h => h.symm ▸ ha) (fun h => h.symm ▸ hb)
  have hLabel : x ∉ S.image f := fun he => hx.2 (mem_insert_of_mem (mem_filter.mpr ⟨mem_union_left _ he,hx.1⟩))
  have hColour (w : V) (hw : w ∈ S) (h : T.Adj v w) : x+f w ∉ denseUsedColours T S f := fun hc =>
    (hValues w hw h).2 (mem_insert_of_mem (mem_filter.mpr ⟨mem_union_right _ hc,(hValues w hw h).1⟩))
  obtain ⟨hG,hLabels,hColours⟩ := dense_vertex_extension T S f hPart v hv x hLabel hColour
  have hC (w : V) (hw : w ∈ S) (h : T.Adj v w) : x+f w ≠ c :=
    fun he => (hValues w hw h).2 (he.symm ▸ mem_insert_self _ _)
  refine ⟨x,hG,hx.1,fun w hw h => ⟨(hValues w hw h).1,hC w hw h⟩,?_,?_,?_⟩
  · intro h
    rw [hColours]
    intro hz
    rcases mem_union.mp hz with hz | hz
    · exact h hz
    · obtain ⟨w,hw,hz⟩ := mem_image.mp hz
      exact hC w (mem_inter.mp hw).1 ((T.mem_neighborFinset _ _).mp (mem_inter.mp hw).2) hz
  · intro y hy hn
    rw [hColours] at hy
    rcases mem_union.mp hy with hy | hy
    · exact hy
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
    exact (hn (hValues w (mem_inter.mp hw).1 ((T.mem_neighborFinset _ _).mp (mem_inter.mp hw).2)).1).elim
  · let new := W.image (fun w => x+f w)
    have hSub : denseHeldBan T (insert v S) g draw c ⊆ insert x (F ∪ new) := by
      intro z hz
      rw [denseHeldBan,hLabels,hColours] at hz
      rcases mem_insert.mp hz with rfl | hz
      · exact mem_insert_of_mem (mem_union_left _ (mem_insert_self _ _))
      · obtain ⟨hm,hz⟩ := mem_filter.mp hz
        rcases mem_union.mp hm with hm | hm
        · rcases mem_insert.mp hm with rfl | hm
          · exact mem_insert_self _ _
          · exact mem_insert_of_mem (mem_union_left _ (mem_insert_of_mem (mem_filter.mpr ⟨mem_union_left _ hm,hz⟩)))
        · rcases mem_union.mp hm with hm | hm
          · exact mem_insert_of_mem (mem_union_left _ (mem_insert_of_mem (mem_filter.mpr ⟨mem_union_right _ hm,hz⟩)))
          · exact mem_insert_of_mem (mem_union_right _ hm)
    have hNew : new.card ≤ 2 := card_image_le.trans hEarlier
    exact (card_le_card hSub).trans ((card_insert_le _ _).trans (by
      have h := card_union_le F new
      change (F ∪ new).card+1 ≤ F.card+3
      omega))

theorem repair_dense_leaf_independent (T : SimpleGraph V) [DecidableRel T.Adj] (draw : ZMod n → Fin 3)
    {p : ℝ} (hDraw : HeldLeafSuccess (K := K) p draw) (hK : 0 < K)
    (B : ℕ) (hRoom : ((B*(3+K)+2*(1+K) : ℕ) : ℝ) ≤ (n : ℝ)*p^4/2)
    (R S : Finset V) (hDisj : Disjoint R S) (hIndependent : ∀ v ∈ R, ∀ w ∈ R, ¬T.Adj v w)
    (hEarlier : ∀ v ∈ R, (S ∩ T.neighborFinset v).card ≤ 2) (f : V → ZMod n) (hPart : DensePartial T S f)
    (c : ZMod n) (hBudget : (denseHeldBan T S f draw c).card+3*R.card ≤ B) :
    ∃ g : V → ZMod n, DensePartial T (R ∪ S) g ∧ (∀ w ∈ S, g w=f w) ∧ (∀ v ∈ R, draw (g v)=2) ∧
      (∀ y ∈ denseUsedColours T (R ∪ S) g, draw y ≠ 2 → y ∈ denseUsedColours T S f) ∧
      (denseHeldBan T (R ∪ S) g draw c).card ≤ (denseHeldBan T S f draw c).card+3*R.card := by
  induction R using Finset.induction_on generalizing S f with
  | empty => exact ⟨f,by simpa using hPart,fun _ _ => rfl,by simp,by rw [empty_union]; exact fun _ hy _ => hy,by simp⟩
  | @insert v rest hvRest ih =>
    have hv : v ∉ S := fun h => disjoint_left.mp hDisj (mem_insert_self _ _) h
    let F := denseHeldBan T S f draw c
    have hF : F.card ≤ B := by change F.card+3*(insert v rest).card ≤ B at hBudget; omega
    have hAllowance : ((F.card*(3+K)+2*(1+K) : ℕ) : ℝ) ≤ (n : ℝ)*p^4/2 :=
      (show ((F.card*(3+K)+2*(1+K) : ℕ) : ℝ) ≤ ((B*(3+K)+2*(1+K) : ℕ) : ℝ) by
        exact_mod_cast Nat.add_le_add_right (Nat.mul_le_mul_right _ hF) _).trans hRoom
    obtain ⟨x,hNext,hX,_,_,hColours,hF'⟩ := repair_dense_leaf_vertex T draw hDraw hK S f hPart c v hv
      (hEarlier v (mem_insert_self _ _)) hAllowance
    let next := Function.update f v x
    let newS := insert v S
    have hAway : Disjoint rest newS := disjoint_left.mpr fun w hw hs =>
      (mem_insert.mp hs).elim (fun h => hvRest (h ▸ hw)) (fun h => disjoint_left.mp hDisj (mem_insert_of_mem hw) h)
    have hSetEarlier (w : V) (hw : w ∈ rest) : newS ∩ T.neighborFinset w=S ∩ T.neighborFinset w := by
      ext z
      simp only [newS,mem_inter,mem_insert]
      refine ⟨fun ⟨h,hz⟩ => ⟨h.resolve_left (fun hz' => ?_),hz⟩,fun h => ⟨Or.inr h.1,h.2⟩⟩
      have he := (T.mem_neighborFinset w z).mp hz
      exact hIndependent w (mem_insert_of_mem hw) v (mem_insert_self _ _) (hz' ▸ he)
    have hBudget' : (denseHeldBan T newS next draw c).card+3*rest.card ≤ B := by
      rw [card_insert_of_notMem hvRest] at hBudget
      change F.card+3*(rest.card+1) ≤ B at hBudget
      change (denseHeldBan T newS next draw c).card ≤ F.card+3 at hF'
      omega
    obtain ⟨g,hFull,hExt,hDrawNew,hPres,hBan⟩ := ih newS hAway
      (fun w hw u hu => hIndependent w (mem_insert_of_mem hw) u (mem_insert_of_mem hu))
      (fun w hw => by rw [hSetEarlier w hw]; exact hEarlier w (mem_insert_of_mem hw)) next hNext hBudget'
    have hSet : rest ∪ newS=insert v rest ∪ S := by ext w; simp [newS]
    rw [hSet] at hFull hPres hBan
    refine ⟨g,hFull,fun w hw => ?_,fun w hw => ?_,fun y hy hn => hColours y (hPres y hy hn) hn,?_⟩
    · exact (hExt w (mem_insert_of_mem hw)).trans (Function.update_of_ne (fun h : w=v => hv (h ▸ hw)) _ _)
    · rcases mem_insert.mp hw with rfl | hw
      · rw [hExt w (mem_insert_self _ _)]
        simpa [next] using hX
      · exact hDrawNew w hw
    · rw [card_insert_of_notMem hvRest]
      change (denseHeldBan T (insert v rest ∪ S) g draw c).card ≤ F.card+3*(rest.card+1)
      change (denseHeldBan T newS next draw c).card ≤ F.card+3 at hF'
      omega

end

end HarmoniousTrees.CompactDense
