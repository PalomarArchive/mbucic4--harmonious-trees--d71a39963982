module

public import HarmoniousTrees.Compact.BranchPacketSchedule
public import HarmoniousTrees.Compact.BranchScheduleSetup

@[expose] public section

/-! Use the disjoint sibling blocks both for repairing fixed edges and
for obtaining the free packets of the remaining and saved places. -/

namespace HarmoniousTrees.Compact.RetainedBranch

variable {V J : Type*} [Fintype V] [DecidableEq V] [Fintype J]
  {D : ParentDepth V}

set_option maxHeartbeats 900000 in
theorem prepare_all (branch : J → RetainedBranch D)
    (hDis : Pairwise (fun a b => Disjoint (branch a).hull (branch b).hull))
    (base : PartialRows D.parent D.root) (hB : base.Balanced 0)
    (S : FixedRepair.Requests base) (repairs : (Fin S.claims.length × Fin 2) ↪ J)
    (ambient : Finset V) (K : ℕ) (E : ℤ) (hE : 0 ≤ E)
    (hUse : ∀ v ∈ base.used, v ∈ ambient) (hHull : ∀ j, (branch j).hull ⊆ ambient)
    (hFresh : ∀ j v, v ∈ (branch j).hull → v ∉ base.used)
    (hSite : ∀ j, (branch j).site ∈ base.used)
    (hSize : ∀ j, (branch j).hull.card ≤ K)
    (hOld : ∀ a ∈ base.rows.map Prod.snd, |a| ≤ E)
    (hA : ∀ A ∈ S.claims, |A.output| ≤ E ∧ |A.input| ≤ E)
    (hC : ∀ j, 2*((22*(11+ambient.card+S.reserve.card)+1 : ℕ):ℤ)+5*|base.value (branch j).site| ≤ E) :
    ∃ P : PartialRows D.parent D.root, RoundPiece.Keeps base P ∧ P.Balanced 0 ∧
      (∀ v ∈ P.used, v ∈ ambient) ∧
      (∀ v, v ∈ P.temporary ↔ v ∈ base.temporary ∧ ¬ ∃ A ∈ S.claims, v ∈ A.edges) ∧
      (∀ a ∈ P.rows.map Prod.snd, |a| ≤ max E (packetRepairCost K ambient.card S.reserve.card E)) ∧
      ∀ j, j ∉ Set.range repairs → ∃ F : FreePacket P,
        F.temporary = ∅ ∧ F.spare ∉ P.used ∧ F.taken ⊆ (branch j).hull ∧
        ∀ a ∈ F.rows.map Prod.snd, a ∈ P.rows.map Prod.snd := by
  classical
  obtain ⟨R,hKeep,hBal,hTmp,hRes,hKeys,hPackets⟩ :=
    exists_all_branch_setups branch hDis base hB ambient S.reserve E hUse hHull hFresh hSite hC
  choose F hF using hPackets
  have hSub (j : J) : (F j).taken ⊆ (branch j).hull := by
    intro v hv
    rcases ((F j).taken_iff v).mp hv with rfl|h
    · exact (hF j).2.2.2.2.1
    · exact (hF j).2.2.2.2.2.1 v h
  have hVal (j : J) := (hF j).2.2.2.2.2.2.1
  have hRB (a) (ha : a ∈ R.rows.map Prod.snd) : |a| ≤ E :=
    (hRes a ha).elim (hOld a) And.right
  have hRU (v) (hv : v ∈ R.used) : v ∈ ambient := by
    rcases (hKeys v).mp hv with h|⟨j,hj⟩
    · exact hUse v h
    · exact hHull j ((branch j).setup_keys_in_hull _ hj)
  have hPair : Pairwise (fun a b => Disjoint (F a).taken (F b).taken) :=
    fun {i j} h => Disjoint.mono (hSub i) (hSub j) (hDis h)
  obtain ⟨P,hKeep',hBal',hKeys',hTmp',hBounds⟩ := S.repair_branches R hKeep hTmp hBal
    (fun a ha => (hRes a ha).imp id And.left) ambient hRU (fun i => F (repairs i))
    (fun {_ _} h => hPair (repairs.injective.ne h)) (fun i => (hF _).1)
    (fun i => (hSub _).trans (hHull _)) (fun i => (hF _).2.2.2.1) (fun _ => hVal _)
    K (fun _ => (Finset.card_le_card (hSub _)).trans (hSize _)) E hE hRB hA
  refine ⟨P,hKeep.trans hKeep',hBal',?_,hTmp',?_,?_⟩
  · intro v hv
    rcases (hKeys' v).mp hv with h|⟨i,hi⟩
    · exact hRU _ h
    · exact hHull _ (hSub _ hi)
  · intro a ha
    exact (hBounds a ha).elim (fun h => le_max_of_le_left (hRB a h)) le_max_of_le_right
  · intro j hj
    have hFresh' (v) (hv : v ∈ (F j).taken) : v ∉ P.used := by
      intro hu
      rcases (hKeys' v).mp hu with h|⟨i,hi⟩
      · exact (F j).taken_fresh (hF j).2.2.2.1 v hv h
      · exact Finset.disjoint_left.mp (hPair (fun e => hj ⟨i,e⟩)) hi hv
    let G := (F j).rebase P hKeep' (fun v hv => hFresh' v (((F j).taken_iff v).mpr (.inr hv)))
    refine ⟨G,(hF j).1,hFresh' _ (Finset.mem_insert_self _ _),hSub j,?_⟩
    intro a ha
    have hR := hVal j a ha
    rw [← map_rowLabel R.keys_nodup] at hR
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hR
    change R.value v ∈ P.rows.map Prod.snd
    rw [← (hKeep' v hv).2]
    exact P.value_mem_rows (hKeep' v hv).1

end HarmoniousTrees.Compact.RetainedBranch
