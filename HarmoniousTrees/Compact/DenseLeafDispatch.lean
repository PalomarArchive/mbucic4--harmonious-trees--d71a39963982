module

public import HarmoniousTrees.Compact.DenseLeafLoss

@[expose] public section

/-! Pass the initial placement and the stage supply to the held-vertex and leaf completion lemmas. -/

open Finset
open scoped BigOperators Classical ZMod

namespace HarmoniousTrees.CompactDense

open DenseExact

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]
  {r v : V} {m n k K : ℕ} [NeZero n] {b p : ℝ} {c : Bool} {draw : ZMod n → Fin 3} {old : V → ZMod n}

structure LeafFrame (T : SimpleGraph V) [DecidableRel T.Adj] (r v : V) (m : ℕ) where
  pending : Finset V
  parent : pending → ↑(pendingᶜ : Finset V)
  inj : Function.Injective parent
  leaf : ∀ w : pending, IsLeafAt T w.val (parent w).val
  size : pending.card = m
  leaves : Finset V
  region : Finset V
  root : r ∈ region
  held : v ∉ region
  pendant : ∀ w ∈ leaves, IsLeafAt T w v
  apart : Disjoint leaves (insert v region)
  cover : leaves ∪ insert v region = pendingᶜ
  earlier : (region ∩ T.neighborFinset v).card ≤ 2
  degree : 2 ≤ T.degree v
  neighbours : leaves.card ≤ T.degree v
  contains : ∀ w : pending, (parent w).val ∈ region ∧ (parent w).val ≠ r
  closed : ∀ {M} (L : TreeLayers T r M), T.neighborFinset v ⊆ L.core →
    ∀ x ∈ region, x ∉ L.core → ∀ u, L.parent x = some u → u ∈ region

namespace LeafFrame

variable (G : LeafFrame T r v m)

def marks := denseLeafMarks G.pending G.parent

theorem mark_size : G.marks.card = m := by
  unfold marks denseLeafMarks
  have hi : Function.Injective (fun x : G.pending => (G.parent x).val) := Subtype.val_injective.comp G.inj
  rw [card_image_of_injective _ hi,card_univ,Fintype.card_coe,G.size]

theorem mark_sub : G.marks ⊆ G.region := by
  intro x hx
  obtain ⟨w,_,rfl⟩ := mem_image.mp hx
  exact (G.contains w).1

omit [NeZero n] in
theorem space (hN : Fintype.card V = n) : G.region.card + G.marks.card ≤ n := by
  have hs : G.region ⊆ (G.pendingᶜ : Finset V) := by rw [← G.cover]; exact (subset_insert _ _).trans subset_union_right
  have h := card_le_card hs
  rw [card_compl,hN,G.size] at h
  have h' := card_le_univ G.pending
  rw [G.size,hN] at h'
  rw [G.mark_size]
  omega

set_option maxHeartbeats 850000 in
theorem dispatch (hT : T.IsTree) (hN : Fintype.card V = n) (L : TreeLayers T r (denseM n b))
    (hForce : T.neighborFinset v ⊆ L.core) (hC : L.core.card ≤ denseSlack n b)
    (W : LeafStart L G.region G.marks b c draw old)
    (hb : StageBounds n b) (hk : denseM n b ≤ k) (hk' : (k:ℝ) ≤ (n:ℝ)^(1-50*(100*b)))
    (hMarks : c = false → ∀ u, (G.marks.filter (T.Adj u)).card ≤ k)
    (hDeg : T.degree v ≤ K) (hK : K ≤ denseSlack n b) (hPos : 0 < denseSlack n b)
    (hDraw : HeldLeafSuccess (K := K) p draw)
    (hRoom : (((150*denseSlack n b)*(3+K)+2*(1+K) : ℕ) : ℝ) ≤ (n : ℝ)*p^4/2)
    (hExact : DenseExactSampleGood (leafZeroSumModel draw) b)
    (hSize : ∀ i, |((leafModel draw i).card : ℝ)-m| ≤ (n : ℝ)^(3/5 : ℝ))
    (hE : (n : ℝ)^(3/5 : ℝ) ≤ denseSlack n b)
    (hSmall : 2*((150*denseSlack n b : ℕ) : ℝ)+(n : ℝ)^(3/5 : ℝ) ≤ (n : ℝ)^(1-50*b)) :
    ∃ label : V → ZMod n, IsRainbowBijection T label := by
  obtain ⟨A⟩ := (W.F.timeline (G.closed L hForce)).supply W.P.pools hb rfl hk hk' hMarks
  have hA (i) := abs_le.mp ((hSize i).trans hE)
  have hLow : G.marks.card ≤ (leafModel draw 0).card + denseSlack n b := by
    rw [G.mark_size]
    exact_mod_cast (show (m:ℝ) ≤ ((leafModel draw 0).card:ℝ) + denseSlack n b by linarith [(hA 0).1])
  have hHigh (i) : (leafModel draw i).card ≤ G.marks.card + denseSlack n b := by
    rw [G.mark_size]
    exact_mod_cast (show ((leafModel draw i).card:ℝ) ≤ (m:ℝ) + denseSlack n b by linarith [(hA i).2])
  have hCost := A.missed.trans (W.cost_bound G.mark_sub (G.space hN) hC hLow hHigh)
  have hBudget := W.budget _ _ hCost hC (G.neighbours.trans (hDeg.trans hK)) hPos
  refine rainbow_of_dense_leaf_stages T hT hN G.pending G.parent G.inj G.leaf v G.leaves
    W.F.before W.F.batch (2*denseM n b) ?_ G.pendant ?_ ?_ ?_ G.degree (by omega)
    W.label ?_ r ?_ W.zero ?_ draw hDraw _ hRoom b _ hExact ?_ hSmall A.X A.Y A.short
    (fun i _ => W.F.before_next i) A.stage (fun i hi x hx => W.P.rows _ x (A.labels i hi hx))
    (fun i hi x hx => W.P.cols x (A.colours i hi hx)) A.separateX A.separateY ?_
    (L.small G.region) old (W.R ∪ leafExtra c draw) (W.Z ∪ leafExtra c draw) ?_
    (fun i hi => (W.P.avoidRows _).mono_right (A.labels i hi))
    (fun i hi => W.P.avoidCols.mono_right (A.colours i hi)) W.P.oldRows W.P.oldCols ?_
  · rw [W.F.before_last]; exact G.held
  · rw [W.F.before_last]; exact G.apart
  · rw [W.F.before_last]; exact G.cover
  · rw [W.F.before_last]; exact G.earlier
  · rw [W.F.before_zero]; exact W.partialRows
  · rw [W.F.before_zero]; exact W.F.root_mem G.root
  · rw [W.F.before_last]; exact G.contains
  · rw [G.size]; exact hSize
  · intro i hi w hw hm x hx
    have ht := (W.F.batch_tag (i := ⟨i,hi⟩) hw).mpr hm
    have hx' := A.labels i hi hx
    rw [ht] at hx'
    exact W.P.hit x hx'
  · rw [W.F.before_zero]; exact W.footprint
  · rw [W.F.before_zero]; exact hBudget

end LeafFrame

end

end HarmoniousTrees.CompactDense
