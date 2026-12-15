module

public import HarmoniousTrees.Compact.IndexedRepairs

@[expose] public section

/-! Uniform estimates for the indexed repairs using two branch packets.
The cost of all repairs is governed by the same initial row bound. -/

namespace HarmoniousTrees.Compact

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V}
  {base : PartialRows parent root}

namespace FreePacket

def taken (F : FreePacket base) : Finset V := insert F.spare (F.rows.map Prod.fst).toFinset

theorem taken_iff (F : FreePacket base) (v : V) :
    v ∈ F.taken ↔ v = F.spare ∨ v ∈ F.rows.map Prod.fst := by simp [taken]

theorem taken_fresh (F : FreePacket base) (h : F.spare ∉ base.used) (v : V) (hv : v ∈ F.taken) :
    v ∉ base.used := by
  rcases (F.taken_iff v).mp hv with rfl|h'
  · exact h
  · exact F.fresh v h'

theorem taken_card (F : FreePacket base) : F.taken.card = F.rows.length+1 := by
  rw [taken,Finset.card_insert_of_notMem (by simpa using F.spare_unused),
    List.toFinset_card_of_nodup F.keys_nodup,List.length_map]

theorem join_nodup (F G : FreePacket base) (h : Disjoint F.taken G.taken) :
    (F.rows.map Prod.fst ++ G.rows.map Prod.fst ++ [F.spare,G.spare]).Nodup := by
  have hNe : F.spare ≠ G.spare := by
    intro he
    exact Finset.disjoint_left.mp h (Finset.mem_insert_self _ _) (by rw [he]; exact Finset.mem_insert_self _ _)
  have hf (v) (hv : v ∈ F.rows.map Prod.fst) : v ∉ G.taken :=
    Finset.disjoint_left.mp h ((F.taken_iff _).mpr (.inr hv))
  have hg (v) (hv : v ∈ G.rows.map Prod.fst) : v ∉ F.taken :=
    Finset.disjoint_left.mp h.symm ((G.taken_iff _).mpr (.inr hv))
  apply List.nodup_append.mpr
  refine ⟨List.nodup_append.mpr ⟨F.keys_nodup,G.keys_nodup,?_⟩,by simp [hNe],?_⟩
  · rintro v hv _ hw rfl
    exact hf v hv ((G.taken_iff _).mpr (.inr hw))
  · rintro v hv _ hw rfl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases List.mem_append.mp hv with hv|hv <;> rcases hw with rfl|rfl
    · exact F.spare_unused hv
    · exact hf _ hv (Finset.mem_insert_self _ _)
    · exact hg _ hv (Finset.mem_insert_self _ _)
    · exact G.spare_unused hv

theorem magnitude_sum (F : FreePacket base) (K : ℕ) (hK : F.taken.card ≤ K)
    (E : ℤ) (hE : 0 ≤ E) (h : ∀ a ∈ F.rows.map Prod.snd, |a| ≤ E) :
    ((F.rows.map Prod.snd).map fun a => |a|).sum ≤ (K:ℤ)*E := by
  have aux (l : List ℤ) (hl : ∀ a ∈ l, |a| ≤ E) :
      (l.map fun a => |a|).sum ≤ (l.length:ℤ)*E := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm _ E]
      exact add_le_add (hl a List.mem_cons_self) (ih (fun b hb => hl b (List.mem_cons_of_mem _ hb)))
  apply (aux _ h).trans
  rw [List.length_map]
  apply mul_le_mul_of_nonneg_right _ hE
  rw [taken_card] at hK
  exact_mod_cast (show F.rows.length ≤ K by omega)

end FreePacket

def packetRepairCost (K h r : ℕ) (E : ℤ) : ℤ :=
  let k := 1+2*K
  ((2*k*(k+h+r+1)+1 : ℕ):ℤ)+E+E+(K:ℤ)*E+(K:ℤ)*E

namespace RepairClaim

variable (A : RepairClaim base) (F G : FreePacket base)

theorem branch_required : (A.branchTask F G).support.required = F.taken ∪ G.taken := by
  ext
  simp [branchTask,FreePacket.taken]
  tauto

theorem branch_footprint : (A.branchTask F G).support.footprint = F.taken ∪ G.taken := by
  rw [StageBatch.footprint,branch_required]
  exact Finset.union_empty _

theorem install_packets (hF : F.temporary = ∅) (hG : G.temporary = ∅)
    (hDis : Disjoint F.taken G.taken) (hFresh : A.output ∉ base.rows.map Prod.snd)
    (ambient : Finset V) (reserve : Finset ℤ) (K : ℕ)
    (hKF : F.taken.card ≤ K) (hKG : G.taken.card ≤ K)
    (hOF : ∀ a ∈ F.rows.map Prod.snd, a ∈ base.rows.map Prod.snd)
    (hOG : ∀ a ∈ G.rows.map Prod.snd, a ∈ base.rows.map Prod.snd)
    (E : ℤ) (hE : 0 ≤ E) (hB : ∀ a ∈ base.rows.map Prod.snd, |a| ≤ E)
    (hA : |A.output| ≤ E ∧ |A.input| ≤ E) :
    (A.branchTask F G).Installable base ambient reserve
      (packetRepairCost K ambient.card reserve.card E) 0 := by
  apply A.branchTask_installable F G hF hG (F.join_nodup G hDis) (fun h => hFresh (hOF _ h))
  intro k
  have hk : k ≤ 1+2*K := by
    have h := Finset.card_insert_le A.output (F.rows.map Prod.snd).toFinset
    rw [FreePacket.taken_card] at hKF hKG
    dsimp only [k]
    rw [List.toFinset_card_of_nodup G.offsets_nodup,List.length_map]
    rw [List.toFinset_card_of_nodup F.offsets_nodup,List.length_map] at h
    omega
  unfold packetRepairCost
  refine add_le_add (add_le_add (add_le_add (add_le_add ?_ hA.1) hA.2)
    (F.magnitude_sum K hKF E hE (fun a ha => hB a (hOF a ha))))
    (G.magnitude_sum K hKG E hE (fun a ha => hB a (hOG a ha)))
  exact_mod_cast Nat.add_le_add_right (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hk)
    (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right hk ambient.card) reserve.card) 1)) 1

end RepairClaim

end HarmoniousTrees.Compact
