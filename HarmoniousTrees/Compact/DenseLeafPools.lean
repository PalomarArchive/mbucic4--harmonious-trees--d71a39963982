module

public import HarmoniousTrees.Compact.DenseBefore
public import HarmoniousTrees.Compact.DenseLeafJointSample
public import HarmoniousTrees.Compact.DenseLeafStagesFinish

@[expose] public section

/-! Separate star labels from the two kinds of label blocks and the available incoming colours. -/

open Finset
open scoped BigOperators Classical ZMod

namespace HarmoniousTrees.CompactDense

open DenseExact

noncomputable section

variable {n : ℕ} [NeZero n] {b : ℝ} {draw : ZMod n → Fin 3} {c : Bool}

def leafExtra (c : Bool) (draw : ZMod n → Fin 3) : Finset (ZMod n) :=
  if c then leafModel draw 0 else ∅

structure LeafPools (b : ℝ) (c : Bool) (draw : ZMod n → Fin 3) (R Z : Finset (ZMod n)) where
  pools : StagePools n b
  mark : ¬ c = true → pools.marked = leafModel draw 0
  rowSpace : n ≤ pools.ordinary.card + (leafReservedLabels draw).card + R.card
  colSpace : n ≤ pools.incoming.card + (leafReservedColours c draw).card + Z.card
  rows : ∀ a x, x ∈ pools.labels a → draw x ≠ 2
  cols : ∀ x ∈ pools.incoming, draw x ≠ 2
  hit : ∀ x ∈ pools.labels true, draw x = 1
  avoidRows : ∀ a, Disjoint (R ∪ leafExtra c draw) (pools.labels a)
  avoidCols : Disjoint (Z ∪ leafExtra c draw) pools.incoming
  oldRows : ∀ x ∈ R ∪ leafExtra c draw, draw x ≠ 2
  oldCols : ∀ x ∈ Z ∪ leafExtra c draw, draw x ≠ 2

theorem space_bound (A B : Finset (ZMod n)) :
    n ≤ (univ \ (A ∪ B)).card + A.card + B.card := by
  have h := card_le_card_sdiff_add_card (s := univ) (t := A ∪ B)
  rw [card_univ,ZMod.card] at h
  have := card_union_le A B
  omega

set_option maxHeartbeats 900000 in
theorem leaf_pools (R Z : Finset (ZMod n))
    (hR : Disjoint R (leafReservedLabels draw)) (hZ : Disjoint Z (leafReservedColours c draw))
    (hF : FourierBound (leafModel draw 0) (2*(n : ℝ)^(1/2+b)))
    (hV : FourierBound (univ \ (leafReservedLabels draw ∪ R)) (2*(n : ℝ)^(1/2+b)))
    (hU : FourierBound (univ \ (leafReservedColours c draw ∪ Z)) (2*(n : ℝ)^(1/2+b))) :
    Nonempty (LeafPools b c draw R Z) := by
  let V := univ \ (leafReservedLabels draw ∪ R)
  let U := univ \ (leafReservedColours c draw ∪ Z)
  let X := if c then ∅ else leafModel draw 0
  have hX : FourierBound X (2*(n : ℝ)^(1/2+b)) := by
    unfold X
    split
    · intro k _
      simp [setFourier,ZMod.dft_apply,indicator]
      <;> positivity
    · exact hF
  have hSub : X ⊆ leafModel draw 0 := by unfold X; split <;> simp
  have h1 {x} (hx : x ∈ leafModel draw 0) : draw x = 1 := by
    simpa [leafModel,sampledSet] using hx
  have ht {x} (hx : draw x = 2) : x ∈ leafReservedLabels draw :=
    mem_union_right _ (by simp [leafModel,sampledSet,hx])
  have hu {x} (hx : draw x = 2) : x ∈ leafReservedColours c draw := by
    cases c <;> simp [leafReservedColours,leafModel,sampledSet,hx]
  have hx {x} (h : x ∈ leafExtra c draw) : x ∈ leafModel draw 0 := by
    unfold leafExtra at h
    split at h <;> simp_all only [notMem_empty]
  have hXZ : leafExtra c draw ⊆ leafReservedColours c draw := by
    cases c <;> simp [leafExtra,leafReservedColours]
  have hn {x} (h : x ∈ leafExtra c draw) : draw x ≠ 2 :=
    fun he => (by decide : (1:Fin 3) ≠ 2) ((h1 (hx h)).symm.trans he)
  have hv {x} (h : x ∈ V) : x ∉ leafReservedLabels draw ∪ R := (mem_sdiff.mp h).2
  have hw {x} (h : x ∈ U) : x ∉ leafReservedColours c draw ∪ Z := (mem_sdiff.mp h).2
  have hDis : Disjoint X V := disjoint_left.mpr fun _ x y =>
    hv y (mem_union_left _ (mem_union_left _ (hSub x)))
  let P : StagePools n b := ⟨X,V,U,hDis,hX,hV,hU⟩
  refine ⟨⟨P,fun hc => ite_eq_right hc,space_bound _ _,space_bound _ _,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro a x h he
    cases a
    · exact hv h (mem_union_left _ (ht he))
    · exact (by decide : (1:Fin 3) ≠ 2) ((h1 (hSub h)).symm.trans he)
  · exact fun _ h he => hw h (mem_union_left _ (hu he))
  · exact fun _ h => h1 (hSub h)
  · intro a
    apply disjoint_left.mpr
    intro x h ha
    cases a
    · exact hv ha ((mem_union.mp h).elim (mem_union_right _)
        (fun h => mem_union_left _ (mem_union_left _ (hx h))))
    · rcases mem_union.mp h with h|h
      · exact disjoint_left.mp hR h (mem_union_left _ (hSub ha))
      · change x ∈ X at ha
        cases c <;> simp [X,leafExtra] at h ha
  · exact disjoint_left.mpr fun _ h ha => hw ha ((mem_union.mp h).elim (mem_union_right _)
      (fun h => mem_union_left _ (hXZ h)))
  · intro x h he
    exact (mem_union.mp h).elim (fun h => disjoint_left.mp hR h (ht he)) (fun h => hn h he)
  · intro x h he
    exact (mem_union.mp h).elim (fun h => disjoint_left.mp hZ h (hu he)) (fun h => hn h he)

end

end HarmoniousTrees.CompactDense
