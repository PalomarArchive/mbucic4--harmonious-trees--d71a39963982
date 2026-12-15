module

public import HarmoniousTrees.Compact.PacketRepair
public import HarmoniousTrees.Compact.RepairSchedule

@[expose] public section

/-! Keep the fixed colour requests valid while unrelated repairs add
rows, then repair each request with two prepared branch packets. -/

namespace HarmoniousTrees.Compact

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V}

structure RepairClaim (base : PartialRows parent root) where
  edges : Finset V
  output : ℤ
  input : ℤ
  virtual : edges ⊆ base.temporary
  parents : ∀ v ∈ edges, parent v ∈ base.used
  replaces :
    let keys := base.children.filter (fun v => decide (v ∈ edges))
    (input :: keys.map (fun v => base.value v+base.value (parent v))).Perm
      (output :: keys.map base.colour)

namespace RepairClaim

variable {base : PartialRows parent root} (claim : RepairClaim base)

theorem replacement_kept (P : PartialRows parent root) (hKeep : RoundPiece.Keeps base P)
    (hTemp : claim.edges ⊆ P.temporary) :
    let keys := P.children.filter (fun v => decide (v ∈ claim.edges))
    (claim.input :: keys.map (fun v => P.value v+P.value (parent v))).Perm
      (claim.output :: keys.map P.colour) := by
  let baseKeys := base.children.filter (fun v => decide (v ∈ claim.edges))
  let keys := P.children.filter (fun v => decide (v ∈ claim.edges))
  have hChars (R : PartialRows parent root) (h : claim.edges ⊆ R.temporary) (v : V) :
      v ∈ R.children.filter (fun v => decide (v ∈ claim.edges)) ↔ v ∈ claim.edges := by
    constructor
    · intro hv
      exact of_decide_eq_true (List.mem_filter.mp hv).2
    · intro hv
      obtain ⟨hUse,hNoRoot⟩ := R.temporary_used _ (h hv)
      exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hUse,decide_eq_true hNoRoot⟩,decide_eq_true hv⟩
  have hPerm : keys.Perm baseKeys := by
    apply (List.perm_ext_iff_of_nodup ((P.keys_nodup.filter _).filter _)
      ((base.keys_nodup.filter _).filter _)).mpr
    exact fun v => (hChars P hTemp v).trans (hChars base claim.virtual v).symm
  have hActual : baseKeys.map (fun v => P.value v+P.value (parent v)) =
      baseKeys.map (fun v => base.value v+base.value (parent v)) := by
    apply List.map_congr_left
    intro v hv
    have he := (hChars base claim.virtual v).mp hv
    rw [(hKeep _ (base.temporary_used _ (claim.virtual he)).1).2,(hKeep _ (claim.parents _ he)).2]
  have hVirtual : baseKeys.map P.colour = baseKeys.map base.colour := by
    apply List.map_congr_left
    intro v hv
    have he := (hChars base claim.virtual v).mp hv
    rw [PartialRows.colour,PartialRows.colour,ite_eq_left (hTemp he),ite_eq_left (claim.virtual he),
      (hKeep _ (base.temporary_used _ (claim.virtual he)).1).2]
  have hp := hPerm.map (fun v => P.value v+P.value (parent v))
  have hv := hPerm.map P.colour
  rw [hActual] at hp
  rw [hVirtual] at hv
  exact (hp.cons _).trans (claim.replaces.trans (hv.symm.cons _))

def branchTask (F G : FreePacket base) : RepairTask V :=
  ⟨⟨(F.rows.map Prod.fst ++ G.rows.map Prod.fst ++ [F.spare,G.spare]).toFinset,∅,claim.edges⟩,claim.output⟩

theorem branchTask_installable (F G : FreePacket base)
    (hF : F.temporary = ∅) (hG : G.temporary = ∅)
    (hKeys : (F.rows.map Prod.fst ++ G.rows.map Prod.fst ++ [F.spare,G.spare]).Nodup)
    (hNoOffset : claim.output ∉ F.rows.map Prod.snd)
    (ambient : Finset V) (reserve : Finset ℤ) (C missing : ℤ)
    (hC :
      let k := (insert claim.output (F.rows.map Prod.snd).toFinset).card+(G.rows.map Prod.snd).toFinset.card
      ((2*k*(k+ambient.card+reserve.card+1)+1 : ℕ):ℤ)+|claim.output|+|claim.input|+
        ((F.rows.map Prod.snd).map fun a => |a|).sum+((G.rows.map Prod.snd).map fun a => |a|).sum ≤ C) :
    (claim.branchTask F G).Installable base ambient reserve C missing := by
  intro P hKeep hAmbient hReady hOld
  have hFresh (v : V) (hv : v ∈ F.rows.map Prod.fst ++ G.rows.map Prod.fst ++ [F.spare,G.spare]) :
      v ∉ P.used := hReady.1.1 _ (Finset.mem_union_left _ (List.mem_toFinset.mpr hv))
  let R := F.rebase P hKeep (fun v hv => hFresh v (List.mem_append_left _ (List.mem_append_left _ hv)))
  let T := G.rebase P hKeep (fun v hv => hFresh v (List.mem_append_left _ (List.mem_append_right _ hv)))
  have hSpares : R.spare ∉ P.used ∧ T.spare ∉ P.used :=
    ⟨hFresh _ (by simp [R,FreePacket.rebase]),hFresh _ (by simp [T,FreePacket.rebase])⟩
  obtain ⟨Q,hQKeys,hQR,hQT,hB,hProtected,hQBound⟩ :=
    FreePacket.exists_packet_repair_bundle P R T claim.edges hReady.1.2
      (fun v hv => (hKeep _ (claim.parents _ hv)).1) hSpares hKeys claim.output claim.input
      hReady.2 hNoOffset (claim.replacement_kept P hKeep hReady.1.2) reserve hOld
  have hOldCount : (P.rows.map Prod.snd).toFinset.card ≤ ambient.card := by
    have h : (P.rows.map Prod.fst).toFinset ⊆ ambient := fun _ h => hAmbient _ (List.mem_toFinset.mp h)
    rw [List.toFinset_card_of_nodup P.values_nodup,List.length_map]
    simpa only [List.toFinset_card_of_nodup P.keys_nodup,List.length_map] using Finset.card_le_card h
  have hTotal : (insert claim.output ((P.rows.map Prod.snd).toFinset ∪ reserve)).card ≤
      ambient.card+reserve.card+1 := by
    have a := Finset.card_insert_le claim.output ((P.rows.map Prod.snd).toFinset ∪ reserve)
    have b := Finset.card_union_le (P.rows.map Prod.snd).toFinset reserve
    omega
  have hCap : FreePacket.repairBound P R T reserve claim.output claim.input ≤ C := by
    refine le_trans ?_ hC
    let k := (insert claim.output (F.rows.map Prod.snd).toFinset).card+(G.rows.map Prod.snd).toFinset.card
    change ((2*k*(k+(insert claim.output ((P.rows.map Prod.snd).toFinset ∪ reserve)).card)+1 : ℕ):ℤ)+
      |claim.output|+|claim.input|+((F.rows.map Prod.snd).map fun a => |a|).sum+
        ((G.rows.map Prod.snd).map fun a => |a|).sum ≤ _
    have he : ((2*k*(k+(insert claim.output ((P.rows.map Prod.snd).toFinset ∪ reserve)).card)+1 : ℕ):ℤ) ≤
        ((2*k*(k+ambient.card+reserve.card+1)+1 : ℕ):ℤ) := by
      exact_mod_cast Nat.add_le_add_right (Nat.mul_le_mul_left (2*k)
        (show k+(insert claim.output ((P.rows.map Prod.snd).toFinset ∪ reserve)).card ≤
          k+ambient.card+reserve.card+1 by omega)) 1
    exact add_le_add (add_le_add (add_le_add (add_le_add he le_rfl) le_rfl) le_rfl) le_rfl
  refine ⟨Q,⟨?_,?_,hQR,?_,hB,fun y hy => (hQBound y hy).trans hCap⟩,?_⟩
  · change (F.rows.map Prod.fst ++ G.rows.map Prod.fst ++ [F.spare,G.spare]).toFinset ⊆ _
    rw [hQKeys]
    exact fun _ h => h
  · change _ ⊆ (F.rows.map Prod.fst ++ G.rows.map Prod.fst ++ [F.spare,G.spare]).toFinset ∪ ∅
    rw [hQKeys,Finset.union_empty]
    exact fun _ h => h
  · change Q.newTemporary = ∅
    rw [hQT]
    change F.temporary ∪ G.temporary = _
    rw [hF,hG,Finset.empty_union]
  · intro y hy
    by_cases h : y = claim.output
    · exact Or.inl h
    · exact Or.inr (hProtected y hy h)

end RepairClaim

end HarmoniousTrees.Compact
