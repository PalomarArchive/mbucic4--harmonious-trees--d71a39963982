module

public import HarmoniousTrees.Compact.DenseStageLoss
public import HarmoniousTrees.Compact.DenseStarEmbedding

@[expose] public section

/-! Conflict costs after the star positions have been assigned.
Only the small initial forest can consume sites in the subsequent blocks. -/

open Finset
open scoped Classical BigOperators

namespace HarmoniousTrees.CompactDense

noncomputable section

variable {V I : Type*} [Fintype I] [Fintype V] [DecidableEq V] {n : ℕ} [NeZero n]

structure DenseStarFootprint (T : SimpleGraph V) [DecidableRel T.Adj] (S A : Finset V)
    (f g : V → ZMod n) (X Z : Finset (ZMod n)) : Prop where
  labels : A.image g ⊆ S.image f ∪ X
  colours : denseUsedColours T A g ⊆ denseUsedColours T S f ∪ Z

theorem dense_star_footprint (T : SimpleGraph V) [DecidableRel T.Adj]
    (S : Finset V) (f g : V → ZMod n) (hOld : ∀ v ∈ S, g v=f v)
    (parent : I → S) (filled : I → Finset V) (X Z : Finset (ZMod n))
    (hOnly : ∀ i v, v ∈ filled i → ∀ w, (w ∈ S ∨ ∃ j, w ∈ filled j) → T.Adj v w → w=(parent i).val)
    (hSites : ∀ i v, v ∈ filled i → g v ∈ X ∧ g v+f (parent i).val ∈ Z) :
    DenseStarFootprint T S (S ∪ univ.biUnion filled) f g X Z := by
  let A := S ∪ univ.biUnion filled
  have hA (v) (hv : v ∈ A) : v ∈ S ∨ ∃ i, v ∈ filled i := by simpa [A] using hv
  have hCol (v w) (hv : v ∈ A) (hn : v ∉ S) (hw : w ∈ A) (he : T.Adj v w) :
      g v+g w ∈ Z := by
    obtain ⟨i,hi⟩ := (hA v hv).resolve_left hn
    rw [hOnly i v hi w (hA w hw) he,hOld _ (parent i).property]
    exact (hSites i v hi).2
  constructor
  · intro x hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    rcases hA v hv with h | ⟨i,hi⟩
    · exact mem_union_left _ (mem_image.mpr ⟨v,h,(hOld v h).symm⟩)
    · exact mem_union_right _ (hSites i v hi).1
  · intro x hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    induction e using Sym2.inductionOn with
    | _ v w =>
      obtain ⟨ha,hv,hw⟩ := (denseUsedEdges_mk T A v w).mp he
      rw [edgeSum_mk]
      by_cases h : v ∈ S
      · by_cases h' : w ∈ S
        · rw [hOld v h,hOld w h']
          exact mem_union_left _ (mem_image.mpr ⟨s(v,w),(denseUsedEdges_mk T S v w).mpr ⟨ha,h,h'⟩,rfl⟩)
        · rw [add_comm]
          exact mem_union_right _ (hCol w v hw h' hv ha.symm)
      · exact mem_union_right _ (hCol v w hv h hw ha)

variable {T : SimpleGraph V} [DecidableRel T.Adj] {S A : Finset V} {f g : V → ZMod n}
  {X Z : Finset (ZMod n)}

theorem denseUsedColours_card (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsAcyclic)
    (S : Finset V) (f : V → ZMod n) : (denseUsedColours T S f).card ≤ S.card := by
  have hSub : denseUsedColours T S f ⊆ Compact.batchOldColours T S f := by
    intro x hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    induction e using Sym2.inductionOn with
    | _ v w =>
      obtain ⟨ha,hv,hw⟩ := (denseUsedEdges_mk T S v w).mp he
      exact mem_image.mpr ⟨(v,w),mem_filter.mpr ⟨mem_product.mpr ⟨hv,hw⟩,ha⟩,rfl⟩
  exact (card_le_card hSub).trans (Compact.card_batchOldColours_le T hT S f)

theorem DenseStarFootprint.loss (h : DenseStarFootprint T S A f g X Z) (hTree : T.IsAcyclic)
    (labels colours : ℕ → Finset (ZMod n)) (short : ℕ → ℕ) (N : ℕ)
    (hX : ∀ i < N, Disjoint X (labels i)) (hZ : ∀ i < N, Disjoint Z (colours i))
    (hL : ∀ i j, i < j → j < N → Disjoint (labels i) (labels j))
    (hC : ∀ i j, i < j → j < N → Disjoint (colours i) (colours j)) :
    (∑ i ∈ range N, denseStageLoss T A g labels colours short i) ≤
      (∑ i ∈ range N, short i) + 2*S.card := by
  refine le_trans ?_ (dense_total_stage_loss T hTree S f labels colours short N hL hC)
  apply sum_le_sum
  intro i hi
  have hInter {U R M Y : Finset (ZMod n)} (hU : U ⊆ R ∪ M) (hd : Disjoint M Y) :
      (U ∩ Y).card ≤ (R ∩ Y).card := by
    apply card_le_card
    intro x hx
    obtain ⟨a,b⟩ := mem_inter.mp hx
    exact mem_inter.mpr ⟨(mem_union.mp (hU a)).resolve_right (fun he => disjoint_left.mp hd he b),b⟩
  exact Nat.add_le_add (Nat.add_le_add_left (hInter h.labels (hX i (mem_range.mp hi))) _)
    (hInter h.colours (hZ i (mem_range.mp hi)))

theorem DenseStarFootprint.held (h : DenseStarFootprint T S A f g X Z) (hTree : T.IsAcyclic)
    (draw : ZMod n → Fin 3) (c : ZMod n)
    (hX : ∀ x ∈ X, draw x ≠ 2) (hZ : ∀ x ∈ Z, draw x ≠ 2) :
    (denseHeldBan T A g draw c).card ≤ 2*S.card+1 := by
  have hSub : ((A.image g ∪ denseUsedColours T A g).filter (fun w => draw w=2)) ⊆
      S.image f ∪ denseUsedColours T S f := by
    intro w hw
    obtain ⟨hMem,hDraw⟩ := mem_filter.mp hw
    rcases mem_union.mp hMem with hL | hC
    · exact mem_union_left _ ((mem_union.mp (h.labels hL)).resolve_right (fun he => hX w he hDraw))
    · exact mem_union_right _ ((mem_union.mp (h.colours hC)).resolve_right (fun he => hZ w he hDraw))
  refine (card_insert_le _ _).trans (Nat.add_le_add_right ((card_le_card hSub).trans ?_) _)
  refine (card_union_le _ _).trans ?_
  rw [two_mul]
  exact Nat.add_le_add card_image_le (denseUsedColours_card T hTree S f)

end
end HarmoniousTrees.CompactDense
