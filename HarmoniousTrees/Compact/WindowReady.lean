module

public import HarmoniousTrees.Compact.WindowSelect
public import HarmoniousTrees.Compact.WindowAtlas

@[expose] public section

/-! Bridge from scheduled window repairs to the ordinary layer procedure.
The only exceptional region is the optional saved long path. -/

namespace HarmoniousTrees.Compact

variable {V J : Type*} [Fintype V] [DecidableEq V] [Fintype J]
  {D : ParentDepth V} {n s w K : ℕ}

structure WindowReady (J : Type*) (D : ParentDepth V) (P : PartialRows D.parent D.root)
    (target trunk : Finset V) (s K : ℕ) where
  saved : Finset V
  boundary : Finset V
  groups : HeldAllocation J D P target saved boundary (windowWidth K)
  cover : ∀ v ∈ trunk, v ∉ D.heldRegion P.used.toFinset groups.starts → v ∈ P.used
  empty : s = 0 → saved = ∅ ∧ boundary = ∅
  last : s = 1 → ∃ p : PathPlace D.parent, saved.card ≤ K ∧ boundary = {p.atPos 24} ∧
    p.bareInternal.toFinset ⊆ saved ∧ p.atPos 1 ∈ P.used ∧ p.atPos 24 ∈ P.used ∧
    0 < P.value (p.atPos 1) ∧ 0 < P.value (p.atPos 24)

namespace WindowIndex

set_option maxHeartbeats 800000 in
theorem ready {T : SimpleGraph V} (O : RootedOrientation T D.root)
    (hA : ∀ v : {v : V // v ≠ D.root}, D.parent v.val = O.parent v)
    (P : PartialRows D.parent D.root) (target trunk : Finset V)
    (m : WindowIndex n s (J × Fin 3) w → MarkedPath D.parent)
    (hLong : ∀ i, (m (.inl i)).slice = PathSlice.long)
    (B : ∀ j, WindowBundle D (fun a => m (.inr (j,a))) K)
    (hPos : ∀ a : Fin s, 0 < P.value (m (.inl (.inr a))).upper ∧ 0 < P.value (m (.inl (.inr a))).lower)
    (hPred : ∀ j, (B j).job.predicate P)
    (hDis : Pairwise (fun i j => Disjoint (m i).path.windowSites (m j).path.windowSites))
    (hull : WindowIndex n s (J × Fin 3) w → Finset V)
    (hPair : Pairwise (fun i j => Disjoint (hull i) (hull j)))
    (hSize : ∀ i, (hull i).card ≤ K) (hIn : ∀ i, hull i ⊆ target)
    (hLocal : ∀ i ∈ hold, LocalWindow D P (m i) (hull i))
    (hTmp : P.temporary = hold.image (fun i => (m i).lower))
    (hCover : ∀ v ∈ trunk, v ∈ P.used ∨ ∃ i ∈ hold, v ∈ (m i).inside) :
    Nonempty (WindowReady J D P target trunk s K) := by
  obtain ⟨G,hG⟩ := allocation O hA P target trunk m B hPred hDis hull hPair hSize hIn hLocal hTmp hCover
  refine ⟨⟨savedSet P m,boundary m,G,hG,?_,?_⟩⟩
  · rintro rfl
    simp [savedSet,boundary]
  rintro rfl
  let i : WindowIndex n 1 (J × Fin 3) w := .inl (.inr 0)
  have h := hLocal i (saved_mem _)
  have hl : (m i).slice = PathSlice.long := hLong _
  have hp : 0 < P.value (m i).upper ∧ 0 < P.value (m i).lower := hPos 0
  have hu := h.upper
  have hd := h.lower
  rw [(m i).upper_of_long hl] at hu hp
  rw [(m i).lower_of_long hl] at hd hp
  have hs : savedSet P m = D.heldSet P.used.toFinset (m i).inside := by
    unfold savedSet
    rw [show (Finset.univ : Finset (Fin 1)) = {0} by decide,Finset.singleton_biUnion]
  refine ⟨(m i).path,?_,?_,?_,hu,hd,hp⟩
  · rw [hs]
    exact (Finset.card_le_card h.held).trans (hSize i)
  · unfold boundary
    rw [show (Finset.univ : Finset (Fin 1)) = {0} by decide,Finset.image_singleton,
      ← (m i).lower_of_long hl]
  · rw [hs,← (m i).long_inside hl]
    intro v hv
    exact ParentDepth.mem_heldSet.mpr (D.held_not_fixed_start hv
      (fun he => h.fresh _ hv (List.mem_toFinset.mp he)))

end WindowIndex
end HarmoniousTrees.Compact
