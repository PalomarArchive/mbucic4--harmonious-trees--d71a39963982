module

public import HarmoniousTrees.Compact.DensePathGeometry
public import HarmoniousTrees.Compact.DenseVertexStep

@[expose] public section

/-! The vertices and labels assigned together at a path stage. -/

open Finset
open scoped BigOperators Classical ZMod

namespace HarmoniousTrees.CompactDense

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]
  {S R A : Finset V} {n : ℕ} [NeZero n] {c : Bool}

def laneSteps (c : Bool) : Finset (ZMod n) := if c then densePathLabelSteps else {0}

def laneLabels (c : Bool) (x : ZMod n) := (laneSteps c).image (x+·)

def laneSupport (c : Bool) (X : Finset (ZMod n)) := X.biUnion (laneLabels c)

def laneIncoming (T : SimpleGraph V) [DecidableRel T.Adj] (S : Finset V) (f : V → ZMod n)
    (v : V) (x : ZMod n) := (S ∩ T.neighborFinset v).image (fun w => x + f w)

theorem laneSteps_sub (c : Bool) : laneSteps (n := n) c ⊆ densePathLabelSteps := by
  cases c
  · simpa [laneSteps] using (show (0:ZMod n) ∈ densePathLabelSteps from mem_insert_self _ _)
  · exact Subset.rfl

theorem laneLabels_mem (c : Bool) (x : ZMod n) : x ∈ laneLabels c x := by
  refine mem_image.mpr ⟨0,?_,add_zero _⟩
  cases c <;> simp [laneSteps,densePathLabelSteps]

theorem laneLabels_card (hn : 6 < n) (c : Bool) (x : ZMod n) : (laneLabels c x).card ≤ 4 :=
  card_image_le.trans ((card_le_card (laneSteps_sub c)).trans_eq (densePathStep_cards hn).1)

structure PathBatch (T : SimpleGraph V) [DecidableRel T.Adj] (S R A : Finset V) (c : Bool) (n : ℕ)
    [NeZero n] where
  group : V → Finset V
  offset : V → ZMod n
  member : ∀ v ∈ R, v ∈ group v
  origin : ∀ v ∈ R, offset v = 0
  steps : ∀ v ∈ R, (group v).image offset = laneSteps c
  injective : ∀ v ∈ R, Set.InjOn offset (group v)
  fresh : ∀ v ∈ R, Disjoint (group v) S
  separate : ∀ v ∈ R, ∀ u ∈ R, v ≠ u → Disjoint (group v) (group u)
  cover : A = S ∪ R.biUnion group
  edges : ∀ v ∈ R, ∀ x ∈ group v, ∀ y ∈ A, T.Adj x y → x = v ∧ y ∈ S

namespace PathBatch

variable (B : PathBatch T S R A c n)

def filled (J : Finset V) := S ∪ J.biUnion B.group

def aligned (J : Finset V) (f : V → ZMod n) : Prop :=
  ∀ v ∈ J, ∀ w ∈ B.group v, f w = f v + B.offset w

theorem mono {J K : Finset V} (h : J ⊆ K) : B.filled J ⊆ B.filled K :=
  union_subset_union (Subset.refl _) (by
    intro w hw
    obtain ⟨v,hv,hw⟩ := mem_biUnion.mp hw
    exact mem_biUnion.mpr ⟨v,h hv,hw⟩)

theorem finish : B.filled R = A := B.cover.symm

theorem initial : B.filled ∅ = S := by simp [filled]

theorem initial_sub (J) : S ⊆ B.filled J := subset_union_left

theorem within {J} (hJ : J ⊆ R) : B.filled J ⊆ A := (B.mono hJ).trans (by rw [B.finish])

theorem next (J : Finset V) (v : V) : B.filled (insert v J) = B.group v ∪ B.filled J := by
  rw [filled,biUnion_insert,filled,union_left_comm]

theorem available {J : Finset V} (hJ : J ⊆ R) {v : V} (hv : v ∈ R) (h : v ∉ J) :
    Disjoint (B.group v) (B.filled J) := by
  refine disjoint_union_right.mpr ⟨B.fresh v hv,disjoint_left.mpr ?_⟩
  intro x hx hy
  obtain ⟨u,hu,hx'⟩ := mem_biUnion.mp hy
  exact disjoint_left.mp (B.separate v hv u (hJ hu) (fun e => h (e.symm ▸ hu))) hx hx'

theorem part {J} {v : V} (hv : v ∈ J) : B.group v ⊆ B.filled J :=
  fun _ hw => mem_union_right _ (mem_biUnion.mpr ⟨v,hv,hw⟩)

theorem sub {J} (hJ : J ⊆ R) : J ⊆ B.filled J := fun v hv => B.part hv (B.member _ (hJ hv))

theorem labels {v : V} (hv : v ∈ R) (x : ZMod n) :
    (B.group v).image (fun w => x+B.offset w) = laneLabels c x := by
  rw [laneLabels,← B.steps _ hv,image_image]
  rfl

theorem aligned_next {J : Finset V} (hJ : J ⊆ R) {v} (hv : v ∈ R) {f g : V → ZMod n}
    {x} (hKeep : ∀ w ∈ B.filled J, g w=f w)
    (hNew : ∀ w ∈ B.group v, g w=x+B.offset w) (h : B.aligned J f) :
    B.aligned (insert v J) g := by
  intro u hu w hw
  rcases mem_insert.mp hu with rfl | hu
  · rw [hNew _ hw,hNew _ (B.member _ hv),B.origin _ hv,add_zero]
  rw [hKeep _ (B.part hu hw),hKeep _ (B.sub hJ hu),h _ hu _ hw]

end PathBatch

end

end HarmoniousTrees.CompactDense
