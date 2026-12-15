module

public import HarmoniousTrees.Compact.WindowReady

@[expose] public section

/-! Run the preparation, fixed-edge repairs and all the intervening
gaps. On the light part of the tree these steps use only the trunk. -/

namespace HarmoniousTrees.Compact.HubProfile.InitialOrdinaryTable

open scoped Classical

variable {n : ℕ → ℕ} {G : ∀ i, SimpleGraph (Fin (n i))} {p : HubProfile n G}
  {i L : ℕ} {hT : (G i).IsTree} {j : Fin p.count} {fixed trunk : Finset (Fin (n i))}
  {shift : Fin p.count → ℤ} {C E : ℤ}
  (tab : p.InitialOrdinaryTable i L hT j fixed shift C E)
  {J U : Type*} [Fintype J] [Fintype U] {s K w : ℕ}

set_option maxHeartbeats 1400000 in
theorem execute_windows (hg : p.hubs i j ∈ skeletonVertices (G i))
    (hFixed : fixed ⊆ trunk) (hTrunk : trunk ⊆ p.coreVertices i)
    (hr : p.hubs i j ∈ trunk)
    (hClosed : ∀ v ∈ trunk, 0 < (ParentDepth.ofTree hT (p.hubs i j)).depth v →
      (ParentDepth.ofTree hT (p.hubs i j)).parent v ∈ trunk)
    (m : WindowIndex tab.requests.claims.length s (J × Fin 3) w →
      MarkedPath (ParentDepth.ofTree hT (p.hubs i j)).parent)
    (hLong : ∀ a, (m (.inl a)).slice = PathSlice.long)
    (B : ∀ b, WindowBundle (ParentDepth.ofTree hT (p.hubs i j)) (fun a => m (.inr (b,a))) K)
    (gap : U → TrunkGap (ParentDepth.ofTree hT (p.hubs i j)).parent)
    (T : TrunkPartition (ParentDepth.ofTree hT (p.hubs i j)) fixed trunk m gap)
    (hSite : ∀ a, WindowSite (ParentDepth.ofTree hT (p.hubs i j)) hr (m a).path)
    (hHull : ∀ a,
      let hull := (ParentDepth.ofTree hT (p.hubs i j)).sideHull
        (D := trunk) hr (m a).path.windowSites
      hull.card ≤ K ∧ hull ⊆ p.lightAmbient i L (g := p.hubs i j) hT) :
    let D := ParentDepth.ofTree hT (p.hubs i j)
    ∃ R : PartialRows D.parent D.root, RoundPiece.Keeps tab.rows R ∧ R.Balanced 0 ∧
      (∀ v ∈ R.used, v ∈ tab.active) ∧
      (∀ x ∈ R.rows.map Prod.snd, |x| ≤ windowCost K tab.active.card tab.requests.reserve.card C) ∧
      Nonempty (WindowReady J D R tab.active trunk s K) := by
  intro D
  have hc : 0 ≤ C := (abs_nonneg _).trans (tab.rowMagnitude _ (tab.rows.value_mem_rows tab.rows.root_used))
  obtain ⟨jobs,hPair,hKeys,hG,hInstall,hEnd⟩ := WindowIndex.jobs m B T.windows
    tab.rows tab.active tab.requests.reserve C hc
  obtain ⟨R,hKeep,hBal,hUse,hOld,hCover,hFresh,hTemp,hBound,hPred⟩ :=
    tab.repair_windows hg hFixed hTrunk T WindowIndex.repairs (fun a => hLong _)
      WindowIndex.hold WindowIndex.mem_hold K jobs hPair hKeys hG hInstall
  let hull := fun a => D.sideHull (D := trunk) hr (m a).path.windowSites
  have hLocal (a) (ha : a ∈ WindowIndex.hold) : LocalWindow D R (m a) (hull a) := by
    apply T.local_of_cover hr hClosed _ hCover hFresh a ha (hSite a)
    intro v hv hs
    rcases hOld v hv with h|h
    · exact h
    rcases (tab.use v).mp h with h|h
    · exact hFixed h
    · exact (tab.pairs_outside_light hg (List.mem_append_left _ h) ((hHull a).2 hs)).elim
  obtain ⟨hPos,hBundle⟩ := hEnd R hPred
  exact ⟨R,hKeep,hBal,hUse,hBound,WindowIndex.ready (RootedOrientation.ofTree hT (p.hubs i j))
    (fun v => ParentDepth.ofTree_parent_eq hT v.property) R tab.active trunk m hLong B hPos
    hBundle T.windows hull (fun {_ _} h => D.sideHull_disjoint hr (T.windows h))
    (fun a => (hHull a).1) (fun a => (hHull a).2.trans (tab.light_active hg)) hLocal hTemp hCover⟩

end HarmoniousTrees.Compact.HubProfile.InitialOrdinaryTable
