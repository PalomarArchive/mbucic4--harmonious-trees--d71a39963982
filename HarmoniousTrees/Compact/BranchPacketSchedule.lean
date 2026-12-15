module

public import HarmoniousTrees.Compact.PacketClaims

@[expose] public section

/-! Run the repair on every pair of assigned branch packets. -/

namespace HarmoniousTrees.Compact.FixedRepair.Requests

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V}
  {base : PartialRows parent root} (S : Requests base)

set_option maxHeartbeats 800000 in
theorem repair_branches (ready : PartialRows parent root)
    (hKeep : RoundPiece.Keeps base ready) (hTemp : ready.temporary = base.temporary)
    (hOld : ready.Balanced 0)
    (hProtected : ∀ a ∈ ready.rows.map Prod.snd, a ∈ base.rows.map Prod.snd ∨ a ∉ S.reserve)
    (ambient : Finset V) (hUse : ∀ v ∈ ready.used, v ∈ ambient)
    (F : Fin S.claims.length × Fin 2 → FreePacket ready)
    (hDis : Pairwise (fun i j => Disjoint (F i).taken (F j).taken))
    (hFree : ∀ i, (F i).temporary = ∅)
    (hF : ∀ i, (F i).taken ⊆ ambient)
    (hSpare : ∀ i, (F i).spare ∉ ready.used)
    (hO : ∀ i a, a ∈ (F i).rows.map Prod.snd → a ∈ ready.rows.map Prod.snd)
    (K : ℕ) (hK : ∀ i, (F i).taken.card ≤ K)
    (E : ℤ) (hE : 0 ≤ E) (hB : ∀ a ∈ ready.rows.map Prod.snd, |a| ≤ E)
    (hA : ∀ A ∈ S.claims, |A.output| ≤ E ∧ |A.input| ≤ E) :
    ∃ P : PartialRows parent root, RoundPiece.Keeps ready P ∧ P.Balanced 0 ∧
      (∀ v, v ∈ P.used ↔ v ∈ ready.used ∨ ∃ i, v ∈ (F i).taken) ∧
      (∀ v, v ∈ P.temporary ↔ v ∈ base.temporary ∧ ¬ ∃ A ∈ S.claims, v ∈ A.edges) ∧
      ∀ a ∈ P.rows.map Prod.snd, a ∈ ready.rows.map Prod.snd ∨
        |a| ≤ packetRepairCost K ambient.card S.reserve.card E := by
  let claim (i : Fin S.claims.length) := liftClaim (S.claims.get i) hKeep hTemp.symm.subset
  let task (i : Fin S.claims.length) := (claim i).branchTask (F (i,0)) (F (i,1))
  have hFoot (i) : (task i).support.footprint = (F (i,0)).taken ∪ (F (i,1)).taken :=
    (claim i).branch_footprint _ _
  have hReady (i) : (task i).support.Ready ready := by
    refine ⟨?_,(claim i).virtual⟩
    rw [hFoot]
    intro v hv
    exact (Finset.mem_union.mp hv).elim ((F (i,0)).taken_fresh (hSpare _) v)
      ((F (i,1)).taken_fresh (hSpare _) v)
  have hInd ⦃i j⦄ (h : i < j) : (task i).support.Independent (task j).support := by
    refine ⟨?_,S.edges_disjoint h⟩
    rw [hFoot,hFoot,Finset.disjoint_union_left,Finset.disjoint_union_right,Finset.disjoint_union_right]
    have hD (a b : Fin 2) : Disjoint (F (i,a)).taken (F (j,b)).taken :=
      hDis (fun he => h.ne (congrArg Prod.fst he))
    exact ⟨⟨hD _ _,hD _ _⟩,hD _ _,hD _ _⟩
  have hInstall (i) : (task i).Installable ready ambient S.reserve
      (packetRepairCost K ambient.card S.reserve.card E) 0 := by
    have hf : (claim i).output ∉ ready.rows.map Prod.snd := by
      intro he
      exact (hProtected _ he).elim (S.fresh _ (List.get_mem S.claims i))
        (fun hn => hn (S.mem_reserve _ (List.get_mem S.claims i)))
    exact (claim i).install_packets (F (i,0)) (F (i,1)) (hFree _) (hFree _)
      (hDis (fun he => (by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.snd he))) hf
      ambient _ K (hK _) (hK _) (hO _) (hO _) E hE hB (hA _ (List.get_mem S.claims i))
  obtain ⟨P,hKept,hB',hUsed,hTmp,hBounds⟩ := S.perform ready ambient _ task hOld hUse
    (fun _ => rfl) hProtected (fun _ => rfl)
    (fun i => by rw [hFoot]; exact Finset.union_subset (hF _) (hF _)) hInd hReady hInstall
  refine ⟨P,hKept,hB',?_,?_,hBounds⟩
  · intro v
    rw [hUsed]
    apply or_congr_right
    constructor
    · rintro ⟨i,hi⟩
      rw [show (task i).support.required = _ from (claim i).branch_required (F (i,0)) (F (i,1))] at hi
      exact (Finset.mem_union.mp hi).elim (fun h => ⟨(i,0),h⟩) (fun h => ⟨(i,1),h⟩)
    · rintro ⟨⟨i,j⟩,hi⟩
      refine ⟨i,?_⟩
      rw [show (task i).support.required = _ from (claim i).branch_required (F (i,0)) (F (i,1))]
      fin_cases j
      · exact Finset.mem_union_left _ hi
      · exact Finset.mem_union_right _ hi
  · intro v
    rw [hTmp,hTemp]
    apply and_congr_right
    intro _
    apply not_congr
    constructor
    · rintro ⟨i,hi⟩
      exact ⟨_,List.get_mem S.claims i,hi⟩
    · rintro ⟨A,hA,hv⟩
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hA
      exact ⟨i,hv⟩

end HarmoniousTrees.Compact.FixedRepair.Requests
