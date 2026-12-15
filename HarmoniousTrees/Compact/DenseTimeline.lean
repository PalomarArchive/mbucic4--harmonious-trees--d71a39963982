module

public import HarmoniousTrees.Compact.DenseTime

@[expose] public section

/-! Verify the geometry needed by every matching stage using the original tree distances. -/

open Finset
open scoped BigOperators Classical ZMod

namespace HarmoniousTrees.CompactDense

noncomputable section

namespace Front

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]
  {r : V} {M : ℕ} {L : TreeLayers T r M} {region marks : Finset V} {common : Bool}
  (F : Front L region marks common)

structure Timeline (S : ℕ → Finset V) : Prop where
  fresh : ∀ v ∈ F.waiting, v ∉ S (L.time marks v)
  parent : ∀ v ∈ F.waiting, ∀ u, L.parent v = some u → u ∈ S (L.time marks v)
  earlier : ∀ v ∈ F.waiting, ∀ w ∈ S (L.time marks v), T.Adj v w → L.level w ≤ L.level v
  high : ∀ v ∈ F.waiting, ∀ u, L.parent v = some u → M < T.degree u → u ∈ region

variable {F} {S : ℕ → Finset V} {k : ℕ}

theorem Timeline.geometry (H : F.Timeline S) (hk : M ≤ k)
    (hMarks : common = false → ∀ u, (marks.filter (T.Adj u)).card ≤ k)
    (i : Fin (2*M)) : BatchGeometry T (S i) (F.batch i) (F.group i) k := by
  constructor
  · apply disjoint_left.mpr
    intro v hv
    obtain ⟨h,he⟩ := mem_filter.mp hv
    rw [← he]
    exact H.fresh v h
  · intro v hv w hw
    obtain ⟨h,he⟩ := mem_filter.mp hv
    obtain ⟨h',he'⟩ := mem_filter.mp hw
    exact L.levels_distinct (F.waiting_outside h) (F.waiting_outside h')
      (L.time_same marks (he.trans he'.symm))
  · intro v hv
    obtain ⟨h,he⟩ := mem_filter.mp hv
    rw [← he]
    exact L.two_earlier (F.waiting_outside h) (H.earlier v h)
  · exact F.group_sub i
  · intro v hv
    obtain ⟨h,he⟩ := mem_filter.mp (F.group_sub i hv)
    have hn := F.waiting_outside h
    obtain ⟨u,hu⟩ := L.parent_of_outside hn
    have hb : v ∉ L.exceptional ∪ L.stars region marks ∪ (if common then marks else ∅) :=
      (mem_sdiff.mp (mem_filter.mp hv).1).2
    have hx : v ∉ L.exceptional := fun hx => hb (mem_union_left _ (mem_union_left _ hx))
    have hs : u ∈ S i := by rw [← he]; exact H.parent v h u hu
    refine ⟨⟨u,hs⟩,L.adjacent _ _ hu,?_,?_⟩
    · intro w hw ha
      rw [← he] at hw
      exact L.single_earlier hn hu hx _ ha (H.earlier v h w hw ha)
    change ((F.group i).filter (T.Adj u)).card ≤ k
    by_cases hm : v ∈ marks
    · have htag := (F.batch_tag (F.group_sub _ hv)).mpr hm
      have hd : common = false := by
        by_contra! hf
        exact hb (mem_union_right _ (by simpa [Bool.eq_true_of_not_eq_false hf] using hm))
      have hSub : F.group i ⊆ marks :=
        fun w hw => (F.batch_tag (F.group_sub _ hw)).mp htag
      exact (card_le_card (filter_subset_filter _ hSub)).trans (hMarks hd u)
    · have hLow : T.degree u ≤ M := by
        by_contra! hh
        have hg : u ∈ highDegree T M ∩ region :=
          mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hh⟩,H.high v h u hu hh⟩
        exact hb (mem_union_left _ (mem_union_right _ (mem_filter.mpr
          ⟨(mem_sdiff.mp h).1,hn,hm,hx,u,hg,hu⟩)))
      have hSub : (F.group i).filter (T.Adj u) ⊆ T.neighborFinset u :=
        fun w hw => (T.mem_neighborFinset _ _).mpr (mem_filter.mp hw).2
      exact (card_le_card hSub).trans ((T.card_neighborFinset_eq_degree u).le.trans (hLow.trans hk))

variable {n : ℕ} [NeZero n] {b : ℝ}

def losses (F : Front L region marks common) (P : StagePools n b) :=
  F.waiting.card - F.eligible.card + P.deficit markTag F.demand + 2*denseSlack n b

theorem Timeline.supply (H : F.Timeline S) (P : StagePools n b) (hb : StageBounds n b)
    (he : M = denseM n b) (hk : M ≤ k) (hk' : (k : ℝ) ≤ (n : ℝ)^(1-50*(100*b)))
    (hMarks : common = false → ∀ u, (marks.filter (T.Adj u)).card ≤ k) :
    Nonempty (StageSupply T P S F.batch (markTag (M := M)) (F.losses P)) := by
  have hp : 1 ≤ k := (show 0 < M from he.symm ▸ hb.positive).trans_le hk
  have h := hb.supply P S F.batch (markTag (M := M)) F.group
    (by rw [he]) hp hk' (H.geometry hk hMarks)
  unfold losses
  rw [← F.batch_sum,← F.demand_sum]
  exact h

end Front

end

end HarmoniousTrees.CompactDense
