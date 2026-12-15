module

public import HarmoniousTrees.Compact.DenseLaneStages
public import HarmoniousTrees.Compact.DenseLeafPools

@[expose] public section

/-! Keep all translates of a marked label apart from ordinary, repaired and previously allocated labels. -/

open Finset
open scoped BigOperators Classical ZMod

namespace HarmoniousTrees.CompactDense

open PathDraw DenseExact

noncomputable section

variable {n : ℕ} [NeZero n] {b : ℝ} {d : ZMod n → PathCoin} {U W X : Finset (ZMod n)}
  {P : StagePools n b}

structure PathPools (P : StagePools n b) (d : ZMod n → PathCoin) (U W : Finset (ZMod n)) : Prop where
  marked : P.marked = starts d
  ordinary : P.ordinary = univ \ (labels d ∪ U)
  incoming : P.incoming = univ \ (colours d ∪ W)
  rows : Disjoint U (labels d)
  cols : Disjoint W (colours d)

namespace PathPools

theorem start_support {x : ZMod n} (hx : x ∈ starts d) :
    laneLabels true x ⊆ labels d ∧ Disjoint (laneLabels true x) (Y d) := by
  have h (z) (hz : z ∈ laneLabels true x) :
      z ∈ translates (starts d) densePathLabelSteps := mem_biUnion.mpr ⟨x,hx,hz⟩
  exact ⟨fun z hz => mem_union_left _ (h z hz),
    disjoint_left.mpr fun z hz hy => (mem_filter.mp hy).2.2 (h z hz)⟩

theorem starts_disjoint {x y : ZMod n} (hx : x ∈ starts d) (hy : y ∈ starts d) (hne : x ≠ y) :
    Disjoint (laneLabels true x) (laneLabels true y) := by
  apply disjoint_left.mpr
  intro z hz hz'
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
  obtain ⟨b,hb,he⟩ := mem_image.mp hz'
  exact hne (retained_translate_injective (mem_filter.mp hx).2 (mem_filter.mp hy).2 ha hb he.symm).1

theorem make (hR : Disjoint U (labels d)) (hZ : Disjoint W (colours d))
    (hF : FourierBound (starts d) (2*(n:ℝ)^(1/2+b)))
    (hV : FourierBound (univ \ (labels d ∪ U)) (2*(n:ℝ)^(1/2+b)))
    (hC : FourierBound (univ \ (colours d ∪ W)) (2*(n:ℝ)^(1/2+b))) :
    ∃ P : StagePools n b, PathPools P d U W := by
  have h : Disjoint (starts d) (univ \ (labels d ∪ U)) := disjoint_left.mpr fun x hx hy =>
    (mem_sdiff.mp hy).2 (mem_union_left _ ((start_support hx).1 (laneLabels_mem true x)))
  exact ⟨⟨_,_,_,h,hF,hV,hC⟩,rfl,rfl,rfl,hR,hZ⟩

variable (D : PathPools P d U W)

include D

theorem ordinary_free {x} (hx : x ∈ P.labels false) : x ∉ labels d ∪ U := by
  change x ∈ P.ordinary at hx
  rw [D.ordinary] at hx
  exact (mem_sdiff.mp hx).2

theorem hit {x} (hx : x ∈ P.labels true) : x ∈ starts d := by
  change x ∈ P.marked at hx
  rwa [← D.marked]

theorem apart {c e} {x y} (hx : x ∈ P.labels c) (hy : y ∈ P.labels e) (hne : x ≠ y) :
    Disjoint (laneLabels c x) (laneLabels e y) := by
  have hFalse (u : ZMod n) : laneLabels false u = {u} := by simp [laneLabels,laneSteps]
  cases c <;> cases e
  · simp [hFalse,hne]
  · rw [hFalse,disjoint_singleton_left]
    exact fun h => D.ordinary_free hx (mem_union_left _ ((start_support (D.hit hy)).1 h))
  · rw [hFalse,disjoint_singleton_right]
    exact fun h => D.ordinary_free hy (mem_union_left _ ((start_support (D.hit hx)).1 h))
  · exact starts_disjoint (D.hit hx) (D.hit hy) hne

theorem reserve {c} (hX : X ⊆ P.labels c) :
    Disjoint (laneSupport c X) (Y d) ∧ Disjoint U (laneSupport c X) := by
  have h (z) (hz : z ∈ laneSupport c X) : z ∉ Y d ∧ z ∉ U := by
    obtain ⟨x,hx,hz⟩ := mem_biUnion.mp hz
    cases c
    · have he : z = x := by simpa [laneLabels,laneSteps] using hz
      subst z
      have hv := D.ordinary_free (hX hx)
      exact ⟨fun h => hv (mem_union_left _ (mem_union_right _ h)),fun h => hv (mem_union_right _ h)⟩
    · have hf := start_support (D.hit (hX hx))
      exact ⟨disjoint_left.mp hf.2 hz,disjoint_right.mp D.rows (hf.1 hz)⟩
  exact ⟨disjoint_left.mpr (fun z hz => (h _ hz).1),disjoint_right.mpr (fun z hz => (h _ hz).2)⟩

theorem incoming_free (hX : X ⊆ P.incoming) : Disjoint X (colours d) ∧ Disjoint W X := by
  rw [D.incoming] at hX
  exact ⟨disjoint_left.mpr fun _ h hh => (mem_sdiff.mp (hX h)).2 (mem_union_left _ hh),
    disjoint_right.mpr fun _ h hh => (mem_sdiff.mp (hX h)).2 (mem_union_right _ hh)⟩

theorem expanded_disjoint {c e} {X' : Finset (ZMod n)}
    (hX : X ⊆ P.labels c) (hX' : X' ⊆ P.labels e) (hh : Disjoint X X') :
    Disjoint (laneSupport c X) (laneSupport e X') := by
  apply disjoint_left.mpr
  intro z hz hz'
  obtain ⟨x,hx,hz⟩ := mem_biUnion.mp hz
  obtain ⟨y,hy,hz'⟩ := mem_biUnion.mp hz'
  exact disjoint_left.mp (D.apart (hX hx) (hX' hy)
    (fun he => disjoint_left.mp hh hx (he.symm ▸ hy))) hz hz'

end PathPools

end

end HarmoniousTrees.CompactDense
