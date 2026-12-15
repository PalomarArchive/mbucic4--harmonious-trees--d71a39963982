module

public import HarmoniousTrees.Compact.DenseTreeLayers

@[expose] public section

/-! Elementary tree facts for the high-degree stars, the initial labelled set and the pending leaves. -/

open Finset Filter
open scoped BigOperators Classical ZMod

namespace HarmoniousTrees.CompactDense

noncomputable section

namespace TreeLayers

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]
  {r : V} {M : ℕ} (L : TreeLayers T r M)

def exceptional := univ.filter fun v => v ∉ L.core ∧ (markedChildren L.parent L.core v).Nonempty

theorem exceptional_card : L.exceptional.card ≤ L.core.card := marked_exceptional_card_le _ _

theorem clean {v} (hv : v ∉ L.core) (h : v ∉ L.exceptional) : markedChildren L.parent L.core v = ∅ :=
  not_nonempty_iff_eq_empty.mp (fun he => h (mem_filter.mpr ⟨mem_univ _,hv,he⟩))

theorem parent_of_outside {v} (hv : v ∉ L.core) : ∃ u, L.parent v = some u :=
  L.parent_exists v (fun he => hv (he.symm ▸ L.root_mem))

theorem levels_distinct {u v} (hu : u ∉ L.core) (hv : v ∉ L.core)
    (h : L.level u = L.level v) : ¬ T.Adj u v := by
  intro ha
  rcases L.edges u v ha with h'|h'
  · have := L.succ _ _ hu h'
    omega
  · have := L.succ _ _ hv h'
    omega

theorem single_earlier {v a} (hv : v ∉ L.core) (hp : L.parent v = some a)
    (h : v ∉ L.exceptional) (w) (had : T.Adj v w) (he : L.level w ≤ L.level v) : w = a :=
  dense_ordinary_level_only_parent T L.parent L.core L.level L.edges L.succ
    v a hv hp (L.clean hv h) w had (.inr he)

theorem two_earlier {v} (hv : v ∉ L.core) {S : Finset V}
    (h : ∀ w ∈ S, T.Adj v w → L.level w ≤ L.level v) : (S ∩ T.neighborFinset v).card ≤ 2 := by
  obtain ⟨u,hu⟩ := L.parent_of_outside hv
  apply le_trans _ (dense_level_at_most_two_earlier T L.parent L.core L.level L.edges L.succ
    L.closed v u hv hu)
  apply card_le_card
  intro w hw
  obtain ⟨hs,ha⟩ := mem_inter.mp hw
  exact mem_filter.mpr ⟨ha,.inr (h w hs ((T.mem_neighborFinset _ _).mp ha))⟩

theorem parent_not_leaf (hr : r ∈ skeletonVertices T)
    {v u} (hp : L.parent v = some u) : u ∈ skeletonVertices T := by
  by_cases he : u = r
  · exact he.symm ▸ hr
  obtain ⟨w,hw⟩ := L.parent_exists u he
  intro h
  have eq : v = w := h (L.adjacent _ _ hp).symm (L.adjacent _ _ hw)
  subst w
  have := L.distance _ _ hp
  have := L.distance _ _ hw
  omega

theorem child_of_nonleaf (v : skeletonVertices T) : ∃ w, L.parent w = some v.val := by
  by_contra h
  have hp {w} (hw : T.Adj v.val w) : L.parent v.val = some w :=
    (L.edges _ _ hw).resolve_right (fun he => h ⟨w,he⟩)
  exact v.property (fun _ ha _ hb => Option.some.inj ((hp ha).symm.trans (hp hb)))

theorem room [Fintype (skeletonVertices T)] (stars : Finset V)
    (hStars : ∀ x ∈ stars, ∃ a ∈ highDegree T M, L.parent x = some a) :
    stars.card + Fintype.card (skeletonVertices T) ≤ Fintype.card V + 2*(highDegree T M).card := by
  let nonleaves := (univ : Finset (skeletonVertices T)).image Subtype.val
  have hSub (v : nonleaves) : v.val ∈ skeletonVertices T := by
    obtain ⟨x,_,hx⟩ := mem_image.mp v.property
    exact hx ▸ x.property
  choose child hChild using fun v : nonleaves => L.child_of_nonleaf ⟨v.val,hSub v⟩
  have hr := dense_star_room L.parent nonleaves _ stars child hChild hStars
  rwa [show nonleaves.card = Fintype.card (skeletonVertices T) by
    unfold nonleaves
    rw [card_image_of_injective _ Subtype.val_injective,card_univ]] at hr

theorem label_start {n : ℕ} [NeZero n] (U : Finset V) (hr : r ∈ U) (hN : 2*L.core.card ≤ n) :
    ∃ f : V → ZMod n, DensePartial T (U ∩ L.core) f ∧ f r = 0 ∧
      ∀ v ∈ U ∩ L.core, (f v).val < 2*(U ∩ L.core).card :=
  label_dense_small_core T _ r (mem_inter.mpr ⟨hr,L.root_mem⟩) L.parent (fun v => T.dist v r)
    L.root (fun v w he => (L.distance v w he).le) (fun v w _ _ => L.edges v w)
    ((Nat.mul_le_mul_left _ (card_le_card inter_subset_right)).trans hN)

end TreeLayers

end

end HarmoniousTrees.CompactDense
