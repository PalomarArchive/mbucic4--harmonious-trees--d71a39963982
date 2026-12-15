module

public import HarmoniousTrees.Compact.DenseBatchExtension
public import HarmoniousTrees.Compact.DenseApprox

@[expose] public section

/-! Discard conflicts in a dense matching and use its surviving rows to extend the forest. -/

open Finset
open scoped Classical

namespace HarmoniousTrees.CompactDense

noncomputable section

variable {V : Type*} {n s : ℕ} [NeZero n] {G : SimpleGraph V}

def cleanDenseMatching (w : Fin s → ZMod n) (P : Finset (Fin s × ZMod n))
    (usedLabels usedColours : Finset (ZMod n)) : Finset (Fin s × ZMod n) :=
  P.filter (fun p => p.2 ∉ usedLabels ∧ w p.1+p.2 ∉ usedColours)

theorem clean_dense_matching_intersect_card (w : Fin s → ZMod n) (V C : Finset (ZMod n))
    (P : Finset (Fin s × ZMod n)) (hP : PairMatching w V C P)
    (usedLabels usedColours : Finset (ZMod n)) :
    P.card ≤ (cleanDenseMatching w P usedLabels usedColours).card+(usedLabels ∩ V).card+(usedColours ∩ C).card := by
  let clean := cleanDenseMatching w P usedLabels usedColours
  let R := P.filter (fun p => p.2 ∈ usedLabels)
  let Q := P.filter (fun p => w p.1+p.2 ∈ usedColours)
  have hRows (p : Fin s × ZMod n) (hp : p ∈ P) : p.2 ∈ V := (mem_goodPairs.mp (hP.edges hp)).1
  have hCols (p : Fin s × ZMod n) (hp : p ∈ P) : w p.1+p.2 ∈ C := (mem_goodPairs.mp (hP.edges hp)).2
  have hR : R.card ≤ (usedLabels ∩ V).card := card_le_card_of_injOn Prod.snd
    (fun p hp => mem_inter.mpr ⟨(mem_filter.mp hp).2,hRows p (mem_filter.mp hp).1⟩)
    (fun _ ha _ hb he => hP.rows (mem_filter.mp ha).1 (mem_filter.mp hb).1 he)
  have hQ : Q.card ≤ (usedColours ∩ C).card := card_le_card_of_injOn (fun p => w p.1+p.2)
    (fun p hp => mem_inter.mpr ⟨(mem_filter.mp hp).2,hCols p (mem_filter.mp hp).1⟩)
    (fun _ ha _ hb he => hP.colours (mem_filter.mp ha).1 (mem_filter.mp hb).1 he)
  have hCover : P ⊆ clean ∪ R ∪ Q := by
    intro p hp
    by_cases hRow : p.2 ∈ usedLabels
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hp,hRow⟩))
    · by_cases hCol : w p.1+p.2 ∈ usedColours
      · exact mem_union_right _ (mem_filter.mpr ⟨hp,hCol⟩)
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hp,hRow,hCol⟩))
  exact (card_le_card hCover).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add_left hR _)) hQ))

theorem clean_dense_matching_card (w : Fin s → ZMod n) (V C : Finset (ZMod n))
    (P : Finset (Fin s × ZMod n)) (hP : PairMatching w V C P)
    (usedLabels usedColours : Finset (ZMod n)) :
    P.card ≤ (cleanDenseMatching w P usedLabels usedColours).card+usedLabels.card+usedColours.card :=
  (clean_dense_matching_intersect_card w V C P hP usedLabels usedColours).trans
    (add_le_add (add_le_add le_rfl (card_le_card inter_subset_left)) (card_le_card inter_subset_left))

theorem extend_from_dense_batch_matching (core : Set V) (old : core → ZMod n)
    (hOldInj : Function.Injective old) (hOldColours : HasDistinctEdgeSums (G.induce core) old)
    (batch : Fin s ↪ V) (parent : Fin s → core)
    (hNew : ∀ i, batch i ∉ core) (hParent : ∀ i, G.Adj (batch i) (parent i).val)
    (hOnly : ∀ i x, x ∈ core ∪ Set.range batch → G.Adj (batch i) x → x=(parent i).val)
    (V₀ C₀ : Finset (ZMod n)) (P : Finset (Fin s × ZMod n))
    (hP : PairMatching (fun i => old (parent i)) V₀ C₀ P)
    (usedLabels usedColours : Finset (ZMod n))
    (hBadRows : Set.range old ⊆ (usedLabels : Set (ZMod n)))
    (hBadCols : ∀ e : (G.induce core).edgeSet, edgeSum old e.val ∈ usedColours) :
    let clean := cleanDenseMatching (fun i => old (parent i)) P usedLabels usedColours
    let used := core ∪ Set.range (fun q : clean => batch q.val.1)
    ∃ label : used → ZMod n, Function.Injective label ∧ HasDistinctEdgeSums (G.induce used) label ∧
      (∀ v : core, label ⟨v.val,Or.inl v.property⟩=old v) ∧
      (∀ p : clean, label ⟨batch p.val.1,Or.inr ⟨p,rfl⟩⟩=p.val.2) ∧
      P.card ≤ clean.card+usedLabels.card+usedColours.card := by
  intro clean used
  let chosen : clean ↪ V := ⟨fun q => batch q.val.1,fun x y h => Subtype.ext
    (hP.occurrences (mem_filter.mp x.property).1 (mem_filter.mp y.property).1 (batch.injective h))⟩
  have hChosen := fun q : clean => hNew q.val.1
  have hUnique (q : clean) (v : V) (hv : v ∈ core ∪ Set.range chosen) (h : G.Adj (chosen q) v) :
      v=(parent q.val.1).val := by
    apply hOnly _ _ _ h
    rcases hv with hv | ⟨c,rfl⟩
    · exact Or.inl hv
    · exact Or.inr ⟨c.val.1,rfl⟩
  have hRows : Function.Injective (fun q : clean => q.val.2) :=
    fun a b he => Subtype.ext (hP.rows (mem_filter.mp a.property).1 (mem_filter.mp b.property).1 he)
  have hCols : Function.Injective (fun q : clean => q.val.2+old (parent q.val.1)) := by
    intro a b he
    exact Subtype.ext (hP.colours (mem_filter.mp a.property).1 (mem_filter.mp b.property).1
      (by simpa only [add_comm] using he))
  have hRowsAway (q : clean) : q.val.2 ∉ Set.range old := fun h =>
    (mem_filter.mp q.property).2.1 (hBadRows h)
  have hColsAway (q : clean) (e : (G.induce core).edgeSet) : q.val.2+old (parent q.val.1) ≠ edgeSum old e.val := by
    intro he
    have he' : old (parent q.val.1)+q.val.2 = edgeSum old e.val := by simpa only [add_comm] using he
    exact (mem_filter.mp q.property).2.2 (he'.symm ▸ hBadCols e)
  obtain ⟨label,hInj,hDistinct,hOld,hPart,_⟩ := extend_dense_successful_batch core old hOldInj hOldColours chosen
    (fun q => parent q.val.1) (fun q => q.val.2) hChosen (fun q => hParent q.val.1) hUnique hRows hRowsAway hCols hColsAway
  exact ⟨label,hInj,hDistinct,hOld,hPart,clean_dense_matching_card _ _ _ _ hP _ _⟩

end

end HarmoniousTrees.CompactDense
