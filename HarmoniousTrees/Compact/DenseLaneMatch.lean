module

public import HarmoniousTrees.Compact.DenseLanePlan
public import HarmoniousTrees.Compact.DenseLeafStages

@[expose] public section

/-! Discard overlapping assignments by charging a distinct occupied label or colour to each discarded pair. -/

open Finset
open scoped BigOperators Classical ZMod

namespace HarmoniousTrees.CompactDense

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]
  {S R A : Finset V} {n : ℕ} [NeZero n] {c : Bool} {f : V → ZMod n}
  {X Y : Finset (ZMod n)} {q : ℕ}

def laneBlocked (c : Bool) (X U : Finset (ZMod n)) :=
  X.filter (fun x => ¬Disjoint (laneLabels c x) U)

theorem laneBlocked_card (U : Finset (ZMod n))
    (hSep : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → Disjoint (laneLabels c x) (laneLabels c y)) :
    (laneBlocked c X U ∩ X).card ≤ (U ∩ laneSupport c X).card := by
  let K := laneBlocked c X U ∩ X
  have pick (x : K) : ∃ z, z ∈ laneLabels c x.val ∧ z ∈ U :=
    not_disjoint_iff.mp (mem_filter.mp (mem_inter.mp x.property).1).2
  choose g hg hg' using pick
  have hi : Function.Injective g := by
    intro x y he
    by_contra h
    exact disjoint_left.mp (hSep _ (mem_inter.mp x.property).2 _ (mem_inter.mp y.property).2
      (fun e => h (Subtype.ext e))) (hg x) (he.symm ▸ hg y)
  have hSub : univ.image g ⊆ U ∩ laneSupport c X := by
    intro z hz
    obtain ⟨x,_,rfl⟩ := mem_image.mp hz
    exact mem_inter.mpr ⟨hg' x,mem_biUnion.mpr ⟨x.val,(mem_inter.mp x.property).2,hg x⟩⟩
  have h := card_le_card hSub
  rw [card_image_of_injective _ hi,card_univ,Fintype.card_coe] at h
  exact h

set_option maxHeartbeats 1050000 in
theorem DenseLeafStage.lane_plan (H : DenseLeafStage T S R X Y q) (hF : DensePartial T S f)
    (hSep : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → Disjoint (laneLabels c x) (laneLabels c y)) :
    ∃ (D : Finset V) (val : V → ZMod n), D ⊆ R ∧ LanePlan T S D c f val ∧
      (∀ v ∈ D, val v ∈ X) ∧ (∀ v ∈ D, laneIncoming T S f v (val v) ⊆ Y) ∧
      R.card ≤ D.card + (q + (S.image f ∩ laneSupport c X).card + (denseUsedColours T S f ∩ Y).card) := by
  obtain ⟨s,batch,parent,P,hR,_,hOnly,hM,ht⟩ := H.supply f hF
  let w (i) := f (parent i)
  let U := S.image f
  let Q := denseUsedColours T S f
  let good := cleanDenseMatching w P (laneBlocked c X U) Q
  let site (p : good) := batch p.val.1
  let D := univ.image site
  have hP (p : good) : p.val ∈ P := (mem_filter.mp p.property).1
  have hX (p : good) := (mem_goodPairs.mp (hM.edges (hP p))).1
  have hY (p : good) := (mem_goodPairs.mp (hM.edges (hP p))).2
  have hInj : Function.Injective site := fun p t h => Subtype.ext
    (hM.occurrences (hP p) (hP t) (batch.injective h))
  let val := Function.extend site (fun p : good => p.val.2) (fun _ => 0)
  have hAt (p : good) : val (site p)=p.val.2 := hInj.extend_apply _ _ _
  have hCol (p : good) (z) (hz : z ∈ laneIncoming T S f (site p) (val (site p))) :
      z=w p.val.1+p.val.2 := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    obtain ⟨hs,ha⟩ := mem_inter.mp hu
    have he := hOnly p.val.1 u hs ((T.mem_neighborFinset _ _).mp ha)
    change val (site p)+f u = _
    rw [hAt,he,add_comm]
  refine ⟨D,val,?_,⟨?_,?_,?_,?_⟩,?_,?_,?_⟩
  · intro v hv
    obtain ⟨p,_,rfl⟩ := mem_image.mp hv
    exact hR _
  · intro v hv
    obtain ⟨p,_,rfl⟩ := mem_image.mp hv
    rw [hAt]
    by_contra hn
    exact (mem_filter.mp p.property).2.1 (mem_filter.mpr ⟨hX p,hn⟩)
  · intro v hv
    obtain ⟨p,_,rfl⟩ := mem_image.mp hv
    apply disjoint_left.mpr
    intro z hz
    rw [hCol p z hz]
    exact (mem_filter.mp p.property).2.2
  · intro v hv u hu h
    obtain ⟨p,_,rfl⟩ := mem_image.mp hv
    obtain ⟨t,_,rfl⟩ := mem_image.mp hu
    rw [hAt,hAt]
    exact hSep _ (hX p) _ (hX t) (fun he =>
      h (congrArg site (Subtype.ext (hM.rows (hP p) (hP t) he))))
  · intro v hv u hu h
    obtain ⟨p,_,rfl⟩ := mem_image.mp hv
    obtain ⟨t,_,rfl⟩ := mem_image.mp hu
    apply disjoint_left.mpr
    intro z hz hz'
    exact h (congrArg site (Subtype.ext (hM.colours (hP p) (hP t)
      ((hCol p z hz).symm.trans (hCol t z hz')))))
  · intro v hv
    obtain ⟨p,_,rfl⟩ := mem_image.mp hv
    rw [hAt]
    exact hX p
  · intro v hv z hz
    obtain ⟨p,_,rfl⟩ := mem_image.mp hv
    rw [hCol p z hz]
    exact hY p
  · have h := clean_dense_matching_intersect_card w X Y P hM (laneBlocked c X U) Q
    change P.card ≤ good.card + _ + _ at h
    have hd : D.card = good.card := by
      unfold D
      rw [card_image_of_injective _ hInj,card_univ,Fintype.card_coe]
    have he := laneBlocked_card U hSep
    change R.card ≤ D.card + (q + (U ∩ laneSupport c X).card + (Q ∩ Y).card)
    omega

end

end HarmoniousTrees.CompactDense
