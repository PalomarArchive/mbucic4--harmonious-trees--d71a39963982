module

public import HarmoniousTrees.Compact.WindowBefore
public import HarmoniousTrees.Compact.OrdinaryDomain

@[expose] public section

/-! Trunk repair on the original tree, leaving exactly the marked
places assigned to the closing batches or to the saved minimum. -/

namespace HarmoniousTrees.Compact

def endpointCost (K h r : ℕ) (C : ℤ) :=
  C + ((6+2*K : ℕ) : ℤ)*((37+6*(h+r)+3*K : ℕ) : ℤ)

def windowCost (K h r : ℕ) (C : ℤ) :=
  let H := endpointCost K h r C
  TrunkGap.height h (max H (windowRepairCost h r H))

namespace HubProfile.InitialOrdinaryTable

open scoped Classical

variable {n : ℕ → ℕ} {G : ∀ i, SimpleGraph (Fin (n i))} {p : HubProfile n G}
  {i L : ℕ} {hT : (G i).IsTree} {j : Fin p.count} {fixed trunk : Finset (Fin (n i))}
  {shift : Fin p.count → ℤ} {C E : ℤ}
  (tab : p.InitialOrdinaryTable i L hT j fixed shift C E)
  {I J : Type*} [DecidableEq I] [Fintype J]

theorem flags (hFixed : fixed ⊆ p.coreVertices i) (v : Fin (n i)) :
    v ∈ tab.rows.temporary ∧ (¬ ∃ A ∈ tab.requests.claims, v ∈ A.edges) ↔
      v ∈ fixed ∧ v ≠ p.hubs i j ∧
        ((ParentDepth.ofTree hT (p.hubs i j)).parent v ∉ fixed ∨
         (ParentDepth.ofTree hT (p.hubs i j)).parent v = p.hubs i j) := by
  have hf (h : v ∈ fixed) : v ∉ tab.unmatched := by
    intro hv
    obtain ⟨_,_,hl⟩ := (tab.pairInventory v).mp (List.mem_append_left _ hv)
    exact leaf_outside_skeleton hl ((p.core_mem_iff i v).mp (hFixed h))
  rw [tab.temporary,Finset.mem_union,List.mem_toFinset,tab.restorations,
    Finset.mem_erase,FixedRepair.sites,Finset.mem_filter]
  tauto

set_option maxHeartbeats 1500000 in
theorem repair_windows (hg : p.hubs i j ∈ skeletonVertices (G i))
    (hFixed : fixed ⊆ trunk) (hTrunk : trunk ⊆ p.coreVertices i)
    {mark : I → MarkedPath (ParentDepth.ofTree hT (p.hubs i j)).parent}
    {gap : J → TrunkGap (ParentDepth.ofTree hT (p.hubs i j)).parent}
    (T : TrunkPartition (ParentDepth.ofTree hT (p.hubs i j)) fixed trunk mark gap)
    (pick : (Fin tab.requests.claims.length × Fin 2) ↪ I)
    (hLong : ∀ j, (mark (pick j)).slice = PathSlice.long)
    (hold : Finset I) (hh : ∀ i, i ∈ hold ↔ i ∉ Set.range pick)
    (K : ℕ) (jobs : List (SetupJob (ParentDepth.ofTree hT (p.hubs i j)).parent (p.hubs i j)))
    (hDis : jobs.Pairwise (fun A B => Disjoint A.keys B.guard))
    (hKeys : ∀ v, (∃ job ∈ jobs, v ∈ job.keys) ↔ ∃ a, v ∈ (mark a).endpoints)
    (hGuard : ∀ job ∈ jobs, job.guard = job.keys ∧ job.temporary = job.keys)
    (hInstall : ∀ job ∈ jobs, job.Installable tab.rows tab.active tab.requests.reserve
      (endpointCost K tab.active.card tab.requests.reserve.card C)) :
    let D := ParentDepth.ofTree hT (p.hubs i j)
    ∃ R : PartialRows D.parent D.root, RoundPiece.Keeps tab.rows R ∧ R.Balanced 0 ∧
      (∀ v ∈ R.used, v ∈ tab.active) ∧
      (∀ v ∈ R.used, v ∈ trunk ∨ v ∈ tab.rows.used) ∧
      (∀ v ∈ trunk, v ∈ R.used ∨ ∃ a ∈ hold, v ∈ (mark a).inside) ∧
      (∀ a ∈ hold, ∀ v ∈ (mark a).inside, v ∉ R.used) ∧
      R.temporary = hold.image (fun a => (mark a).lower) ∧
      (∀ a ∈ R.rows.map Prod.snd, |a| ≤ windowCost K tab.active.card tab.requests.reserve.card C) ∧
      ∀ job ∈ jobs, job.predicate R := by
  intro D
  have ho (v) (hv : v ∈ trunk) : v ∈ tab.rows.used ↔ v ∈ fixed := by
    rw [tab.use,or_iff_left]
    intro hu
    obtain ⟨_,_,hl⟩ := (tab.pairInventory _).mp (List.mem_append_left _ hu)
    exact leaf_outside_skeleton hl ((p.core_mem_iff i _).mp (hTrunk hv))
  have ha : trunk ⊆ tab.active := hTrunk.trans (Finset.subset_union_left.trans (tab.light_active hg))
  have hu := tab.rows_active hg (hFixed.trans hTrunk)
  have hc : 0 ≤ C := (abs_nonneg _).trans (tab.rowMagnitude _ (tab.rows.value_mem_rows tab.rows.root_used))
  let H := endpointCost K tab.active.card tab.requests.reserve.card C
  have he : C ≤ H := le_add_of_nonneg_right (by positivity)
  obtain ⟨P,hP,hJob⟩ := prepare_windows mark tab.requests jobs tab.active H tab.balanced
    (fun a h => (tab.rowMagnitude a h).trans he) hu (fun a => (T.spanTrunk a).trans ha) hDis hKeys
    (fun x hx => (hGuard x hx).2) (by
      intro x hx v hv
      rw [(hGuard x hx).1] at hv
      obtain ⟨a,he⟩ := (hKeys v).mp ⟨x,hx,hv⟩
      exact T.span_fresh ho a _ (Finset.mem_union_left _ he)) hInstall
  let small := trunk ∪ tab.rows.used.toFinset
  have hSmall : small ⊆ tab.active :=
    Finset.union_subset ha (fun v h => hu v (List.mem_toFinset.mp h))
  obtain ⟨Q,hQ,hB,hAct,hBefore,hBound⟩ := T.before hP ho hFixed (tab.flags (hFixed.trans hTrunk))
    pick hLong hold hh small (fun _ h => Finset.mem_union_right _ (List.mem_toFinset.mpr h))
      Finset.subset_union_left
    (fun A h => ⟨(tab.repairMagnitude A h).1.trans he,(tab.repairMagnitude A h).2.trans he⟩)
  obtain ⟨R,hR,hBal,hUse,hCover,hFresh,hTemp,hCost⟩ := T.restore hold Q hBefore hB small
    hAct Finset.subset_union_left _ (le_max_of_le_left (hc.trans he)) hBound
  refine ⟨R,hP.keeps.trans (hQ.trans hR),hBal,fun v hv => hSmall (hUse _ hv),?_,hCover,hFresh,hTemp,?_,
    fun x hx => x.stable (hQ.trans hR) (hJob x hx)⟩
  · intro v hv
    exact (Finset.mem_union.mp (hUse v hv)).imp id List.mem_toFinset.mp
  · intro a h
    have hs := Finset.card_le_card hSmall
    refine (hCost a h).trans ?_
    change TrunkGap.height small.card (max H (windowRepairCost small.card tab.requests.reserve.card H)) ≤
      TrunkGap.height tab.active.card (max H (windowRepairCost tab.active.card tab.requests.reserve.card H))
    unfold TrunkGap.height windowRepairCost
    dsimp only
    omega

end HubProfile.InitialOrdinaryTable
end HarmoniousTrees.Compact
