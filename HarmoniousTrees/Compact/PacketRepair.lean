module

public import HarmoniousTrees.Compact.FreePacket
public import HarmoniousTrees.Compact.EdgeRepair

@[expose] public section

/-! Repair a fixed edge using any combination of real and simulated
zero-child packets. -/

namespace HarmoniousTrees.Compact

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V}

namespace FreePacket

variable {P : PartialRows parent root}

private theorem translated_fresh {F : FreePacket P} {S : Finset ℤ} {x : ℤ}
    (h : ∀ o ∈ F.rows.map Prod.snd, x+o ∉ S) :
    ∀ a ∈ (F.translated x).map Prod.snd, a ∉ S := by
  rw [F.translated_labels]
  intro a ha
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ha
  exact h v hv

private theorem translated_nodup (F : FreePacket P) (x : ℤ) :
    ((F.translated x).map Prod.snd).Nodup := by
  rw [F.translated_labels]
  exact F.offsets_nodup.map (fun _ _ h => add_left_cancel h)

def repairBound (P : PartialRows parent root) (F G : FreePacket P)
    (protect : Finset ℤ) (Y z : ℤ) : ℤ :=
  let A := (F.rows.map Prod.snd).toFinset
  let B := (G.rows.map Prod.snd).toFinset
  let n := (insert Y A).card+B.card
  let S := insert Y ((P.rows.map Prod.snd).toFinset ∪ protect)
  ((2*n*(n+S.card)+1 : ℕ) : ℤ) + |Y|+|z| +
    ((F.rows.map Prod.snd).map fun a => |a|).sum + ((G.rows.map Prod.snd).map fun a => |a|).sum

private theorem abs_le_sum_abs {a : ℤ} {l : List ℤ} (h : a ∈ l) :
    |a| ≤ (l.map fun b => |b|).sum := by
  have sum_nonneg : ∀ l : List ℤ, 0 ≤ (l.map fun b => |b|).sum := by
    intro l
    induction l with
    | nil => simp
    | cons b rest ih => exact add_nonneg (abs_nonneg b) ih
  induction l with
  | nil => simp at h
  | cons b rest ih =>
    rcases List.mem_cons.mp h with rfl|h
    · exact le_add_of_nonneg_right (sum_nonneg rest)
    · exact (ih h).trans (le_add_of_nonneg_left (abs_nonneg b))

set_option maxHeartbeats 800000 in
theorem exists_packet_repair_bundle (P : PartialRows parent root) (F G : FreePacket P)
    (restore : Finset V) (hReq : restore ⊆ P.temporary)
    (hReqParent : ∀ v ∈ restore, parent v ∈ P.used)
    (hSpares : F.spare ∉ P.used ∧ G.spare ∉ P.used)
    (hKeys : (F.rows.map Prod.fst ++ G.rows.map Prod.fst ++ [F.spare,G.spare]).Nodup)
    (Y z : ℤ) (hColourFresh : Y ∉ P.rows.map Prod.snd)
    (hNoOffset : Y ∉ F.rows.map Prod.snd)
    (hReplace :
      let keys := P.children.filter (fun v => decide (v ∈ restore))
      (z :: keys.map (fun v => P.value v+P.value (parent v))).Perm (Y :: keys.map P.colour))
    (protect : Finset ℤ) {missing : ℤ} (hP : P.Balanced missing) :
    ∃ Q : P.Patch, Q.newRows.map Prod.fst =
      F.rows.map Prod.fst ++ G.rows.map Prod.fst ++ [F.spare,G.spare] ∧
      Q.restore = restore ∧ Q.newTemporary = F.temporary ∪ G.temporary ∧
      Q.apply.Balanced missing ∧
      (∀ y ∈ Q.newRows.map Prod.snd, y ≠ Y → y ∉ protect) ∧
      ∀ y ∈ Q.newRows.map Prod.snd, |y| ≤ repairBound P F G protect Y z := by
  classical
  let S := insert Y ((P.rows.map Prod.snd).toFinset ∪ protect)
  let A := (F.rows.map Prod.snd).toFinset
  let B := (G.rows.map Prod.snd).toFinset
  obtain ⟨x,hX,hXBound,hInj,hSites⟩ := exists_edge_repair_sites S A B (Y := Y) (z := z)
  let u := z-Y-x
  let L := F.translated x
  let R := G.translated u
  let both := L ++ R ++ [(F.spare,Y),(G.spare,Y+x)]
  let k₁ (v : ℤ) (hv : v ∈ F.rows.map Prod.snd) : (insert Y A : Finset ℤ) ⊕ B :=
    Sum.inl ⟨v,Finset.mem_insert_of_mem (List.mem_toFinset.mpr hv)⟩
  let k₂ (v : ℤ) (hv : v ∈ G.rows.map Prod.snd) : (insert Y A : Finset ℤ) ⊕ B :=
    Sum.inr ⟨v,List.mem_toFinset.mpr hv⟩
  let kY : (insert Y A : Finset ℤ) ⊕ B := Sum.inl ⟨Y,Finset.mem_insert_self _ _⟩
  have ev₁ (v : ℤ) (hv : v ∈ F.rows.map Prod.snd) : repairSite A B Y z x (k₁ v hv) = x+v := rfl
  have ev₂ (v : ℤ) (hv : v ∈ G.rows.map Prod.snd) : repairSite A B Y z x (k₂ v hv) = u+v := rfl
  have evY : repairSite A B Y z x kY = Y+x := add_comm _ _
  have hL (a : ℤ) (ha : a ∈ L.map Prod.snd) : a ∉ S :=
    translated_fresh (fun v hv => ev₁ v hv ▸ hSites (k₁ v hv)) a ha
  have hR (a : ℤ) (ha : a ∈ R.map Prod.snd) : a ∉ S :=
    translated_fresh (fun v hv => ev₂ v hv ▸ hSites (k₂ v hv)) a ha
  have hShift : Y+x ∉ S := evY ▸ hSites kY
  have hCross : ∀ a ∈ L.map Prod.snd, ∀ b ∈ R.map Prod.snd, a ≠ b := by
    intro a ha b hb he
    rw [F.translated_labels] at ha
    rw [G.translated_labels] at hb
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp ha
    obtain ⟨e,he',rfl⟩ := List.mem_map.mp hb
    have hk := hInj ((ev₁ d hd).trans (he.trans (ev₂ e he').symm))
    simp [k₁,k₂] at hk
  have hBeforeShift (v : ℤ) (hv : v ∈ L.map Prod.snd ++ R.map Prod.snd) : v ≠ Y+x := by
    intro he
    rcases List.mem_append.mp hv with hv | hv
    · rw [F.translated_labels] at hv
      obtain ⟨e,he',rfl⟩ := List.mem_map.mp hv
      have hk := hInj ((ev₁ e he').trans (he.trans evY.symm))
      have heq : e = Y := congrArg Subtype.val (Sum.inl.inj hk)
      apply hNoOffset
      change Y ∈ F.rows.map Prod.snd
      exact heq ▸ he'
    · rw [G.translated_labels] at hv
      obtain ⟨e,he',rfl⟩ := List.mem_map.mp hv
      have hk := hInj ((ev₂ e he').trans (he.trans evY.symm))
      simp [k₂,kY] at hk
  have hBeforeY (v : ℤ) (hv : v ∈ L.map Prod.snd ++ R.map Prod.snd) : v ≠ Y := by
    intro he
    subst v
    have hm : Y ∈ S := Finset.mem_insert_self _ _
    exact (List.mem_append.mp hv).elim (fun hv => hL Y hv hm) (fun hv => hR Y hv hm)
  have hValues : (both.map Prod.snd).Nodup := by
    simp only [both,List.map_append,List.map_cons,List.map_nil]
    refine List.nodup_append.mpr ⟨List.nodup_append.mpr
      ⟨translated_nodup F x,translated_nodup G u,hCross⟩,?_,?_⟩
    · have h : Y+x ≠ Y := fun h => hShift (h.symm ▸ Finset.mem_insert_self _ _)
      simp [h.symm]
    · intro a ha b hb he
      subst b
      rcases List.mem_cons.mp hb with hb|hb
      · exact hBeforeY a ha hb
      · exact hBeforeShift a ha (List.mem_singleton.mp hb)
  have hValuesNew : ∀ a ∈ both.map Prod.snd, a ∉ P.rows.map Prod.snd := by
    intro a ha hp
    have hs : a ∈ S := Finset.mem_insert_of_mem (Finset.mem_union_left _ (List.mem_toFinset.mpr hp))
    simp only [both,List.map_append,List.map_cons,List.map_nil,List.mem_append,List.mem_cons,
      List.not_mem_nil,or_false] at ha
    rcases ha with (ha|ha)|ha|ha
    · exact hL a ha hs
    · exact hR a ha hs
    · apply hColourFresh
      change Y ∈ P.rows.map Prod.snd
      exact ha ▸ hp
    · exact hShift (ha ▸ hs)
  have hBothKeys : both.map Prod.fst =
      F.rows.map Prod.fst ++ G.rows.map Prod.fst ++ [F.spare,G.spare] := by
    simp [both,L,R]
  have hOld : ∀ v ∈ both.map Prod.fst, v ∉ P.used := by
    rw [hBothKeys]
    intro v hv
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with (hv|hv)|rfl|rfl
    · exact F.fresh v hv
    · exact G.fresh v hv
    · exact hSpares.1
    · exact hSpares.2
  have hAddLeft {v : V} (hv : v ∈ F.rows.map Prod.fst) : v ∈ both.map Prod.fst := by
    rw [hBothKeys]
    exact List.mem_append_left _ (List.mem_append_left _ hv)
  have hAddRight {v : V} (hv : v ∈ G.rows.map Prod.fst) : v ∈ both.map Prod.fst := by
    rw [hBothKeys]
    exact List.mem_append_left _ (List.mem_append_right _ hv)
  have hHeadF : F.head ∈ F.rows.map Prod.fst := List.mem_map.mpr ⟨_,F.head_row,rfl⟩
  have hHeadG : G.head ∈ G.rows.map Prod.fst := List.mem_map.mpr ⟨_,G.head_row,rfl⟩
  let Q : P.Patch := ⟨both,restore,F.temporary ∪ G.temporary,hBothKeys.symm ▸ hKeys,hValues,hOld,hValuesNew,
    hReq, fun v hv => List.mem_append_left _ (hReqParent v hv),
    fun v hv => (Finset.mem_union.mp hv).elim
      (fun h => hAddLeft (F.temporary_member v h)) (fun h => hAddRight (G.temporary_member v h)),
    fun v hv hn => by
      have hh := hv
      rw [hBothKeys] at hh
      simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hh
      rcases hh with (hh|hh)|rfl|rfl
      · exact List.mem_append_left _ (F.parent_ready v hh (fun e => hn (Finset.mem_union_left _ e)))
      · exact List.mem_append_left _ (G.parent_ready v hh (fun e => hn (Finset.mem_union_right _ e)))
      · exact List.mem_append_right _ (F.spare_parent.symm ▸ hAddLeft hHeadF)
      · exact List.mem_append_right _ (G.spare_parent.symm ▸ hAddRight hHeadG)⟩
  have hDis : ∀ v ∈ F.rows.map Prod.fst, v ∉ G.rows.map Prod.fst := fun v hv hg =>
    (List.nodup_append.mp (List.nodup_append.mp hKeys).1).2.2 v hv v hg rfl
  have hLQ : ∀ a ∈ F.translated x, a ∈ Q.newRows :=
    fun _ ha => List.mem_append_left _ (List.mem_append_left _ ha)
  have hRQ : ∀ a ∈ G.translated u, a ∈ Q.newRows :=
    fun _ ha => List.mem_append_left _ (List.mem_append_right _ ha)
  have hLF : (F.rows.map Prod.fst |>.map Q.apply.colour).Perm (L.map Prod.snd) :=
    F.neutral_in_patch x Q hLQ (fun v hv => by
      simp only [Q,Finset.mem_union,or_iff_left_iff_imp]
      intro hh
      exact (hDis v hv (G.temporary_member v hh)).elim)
  have hRF : (G.rows.map Prod.fst |>.map Q.apply.colour).Perm (R.map Prod.snd) :=
    G.neutral_in_patch u Q hRQ (fun v hv => by
      simp only [Q,Finset.mem_union,or_iff_right_iff_imp]
      intro hh
      exact (hDis v (F.temporary_member v hh) hv).elim)
  have hNotTemp (v : V) (hv : v ∈ [F.spare,G.spare]) : v ∉ Q.newTemporary := by
    intro h
    rcases Finset.mem_union.mp h with h|h
    · exact (List.nodup_append.mp hKeys).2.2 _ (List.mem_append_left _ (F.temporary_member v h)) _ hv rfl
    · exact (List.nodup_append.mp hKeys).2.2 _ (List.mem_append_right _ (G.temporary_member v h)) _ hv rfl
  have hC₁ : Q.apply.colour F.spare = x+Y := by
    rw [Q.new_actual_colour (by rw [hBothKeys]; simp) (hNotTemp _ (by simp)),F.spare_parent,
      Q.value_added _ _ (List.mem_append_right _ List.mem_cons_self),
      Q.value_added _ _ (hLQ _ (F.translated_head x)),add_comm]
  have hC₂ : Q.apply.colour G.spare = u+(Y+x) := by
    rw [Q.new_actual_colour (by rw [hBothKeys]; simp) (hNotTemp _ (by simp)),G.spare_parent,
      Q.value_added _ _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)),
      Q.value_added _ _ (hRQ _ (G.translated_head u)),add_comm]
  have hNewColours : Q.restoredChildren.map Q.apply.colour =
      Q.restoredChildren.map (fun v => P.value v+P.value (parent v)) := by
    apply List.map_congr_left
    intro v hv
    have h := Q.mem_restoredChildren.mp hv
    rw [Q.restored_colour h,Q.value_kept _ (hReqParent v h)]
  have hExisting : (z :: Q.restoredChildren.map Q.apply.colour).Perm
      (Y :: Q.restoredChildren.map P.colour) := by rwa [hNewColours]
  refine ⟨Q,hBothKeys,rfl,rfl,Q.balance hP ?_,?_,?_⟩
  · have hRepair := repair_replaces_label (Y := Y) (z := z) (x := x) (hLF.append hRF)
    apply List.perm_iff_count.mpr
    intro a
    have h₁ := List.perm_iff_count.mp hExisting a
    have h₂ := List.perm_iff_count.mp hRepair a
    rw [List.map_append,show Q.newRows.map Prod.fst = _ from hBothKeys]
    simp only [show Q.newRows = both from rfl,both,List.map_append,List.map_cons,
      List.map_nil,List.cons_append,List.singleton_append,List.nil_append,hC₁,hC₂,u,
      List.count_append,List.count_cons,List.count_nil] at h₁ h₂ ⊢
    omega
  · intro y hy hY hForbidden
    change y ∈ both.map Prod.snd at hy
    have hyS : y ∈ S := Finset.mem_insert_of_mem (Finset.mem_union_right _ hForbidden)
    simp only [both,List.map_append,List.map_cons,List.map_nil,List.mem_append,List.mem_cons,
      List.not_mem_nil,or_false] at hy
    rcases hy with (hy|hy)|hy|hy
    · exact hL y hy hyS
    · exact hR y hy hyS
    · exact hY hy
    · exact hShift (hy ▸ hyS)
  · intro y hy
    change y ∈ both.map Prod.snd at hy
    simp only [both,List.map_append,List.map_cons,List.map_nil,List.mem_append,List.mem_cons,
      List.not_mem_nil,or_false] at hy
    let cap : ℤ := ((2*((insert Y A).card+B.card)*((insert Y A).card+B.card+S.card)+1 : ℕ) : ℤ)
    have hx : |x| ≤ cap := (abs_of_pos hX).symm ▸ hXBound
    have hn : 0 ≤ cap := by dsimp only [cap]; positivity
    have hF : 0 ≤ ((F.rows.map Prod.snd).map fun a => |a|).sum :=
      List.sum_nonneg (fun a ha => by obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha; exact abs_nonneg _)
    have hG : 0 ≤ ((G.rows.map Prod.snd).map fun a => |a|).sum :=
      List.sum_nonneg (fun a ha => by obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha; exact abs_nonneg _)
    change |y| ≤ cap + |Y|+|z| + ((F.rows.map Prod.snd).map fun a => |a|).sum +
      ((G.rows.map Prod.snd).map fun a => |a|).sum
    rcases hy with (hy|hy)|rfl|rfl
    · rw [F.translated_labels] at hy
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hy
      have hb := abs_le_sum_abs ha
      have hh := abs_add_le x a
      linarith only [hh,hx,hb,hG,abs_nonneg Y,abs_nonneg z]
    · rw [G.translated_labels] at hy
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hy
      have hb := abs_le_sum_abs ha
      have hu : |u| ≤ |z|+|Y|+|x| := by
        rw [show u = z+(-Y)+(-x) by dsimp [u]; ring]
        have h₁ := abs_add_le (z+(-Y)) (-x)
        have h₂ := abs_add_le z (-Y)
        rw [abs_neg] at h₁ h₂
        linarith
      have hh := abs_add_le u a
      linarith only [hh,hu,hx,hb,hF]
    · linarith only [hn,hF,hG,abs_nonneg z]
    · have hh := abs_add_le Y x
      linarith only [hh,hx,hF,hG,abs_nonneg z]

theorem exists_packet_repair_protected (P : PartialRows parent root) (F G : FreePacket P)
    {request : V} (hReq : request ∈ P.temporary) (hReqParent : parent request ∈ P.used)
    (hSpares : F.spare ∉ P.used ∧ G.spare ∉ P.used)
    (hKeys : (F.rows.map Prod.fst ++ G.rows.map Prod.fst ++ [F.spare,G.spare]).Nodup)
    (hColourFresh : P.value request+P.value (parent request) ∉ P.rows.map Prod.snd)
    (hNoOffset : P.value request+P.value (parent request) ∉ F.rows.map Prod.snd)
    (protect : Finset ℤ) {missing : ℤ} (hP : P.Balanced missing) :
    ∃ Q : P.Patch, Q.newRows.map Prod.fst =
      F.rows.map Prod.fst ++ G.rows.map Prod.fst ++ [F.spare,G.spare] ∧
      Q.restore = {request} ∧ Q.newTemporary = F.temporary ∪ G.temporary ∧
      Q.apply.Balanced missing ∧
      ∀ y ∈ Q.newRows.map Prod.snd, y ≠ P.value request+P.value (parent request) → y ∉ protect := by
  let singleton : P.Patch :=
    ⟨[],{request},∅,.nil,.nil,fun _ h => (List.not_mem_nil h).elim,
      fun _ h => (List.not_mem_nil h).elim,Finset.singleton_subset_iff.mpr hReq,
      fun v hv => List.mem_append_left _ ((Finset.mem_singleton.mp hv).symm ▸ hReqParent),
      fun v hv => (Finset.notMem_empty v hv).elim,
      fun _ hv => (List.not_mem_nil hv).elim⟩
  have hSingle : P.children.filter (fun v => decide (v ∈ ({request} : Finset V))) = [request] :=
    singleton.restoredChildren_singleton rfl
  have hEq : (P.value request :: (P.children.filter (fun v => decide (v ∈ ({request} : Finset V)))).map
      (fun v => P.value v+P.value (parent v))).Perm
      ((P.value request+P.value (parent request)) ::
        (P.children.filter (fun v => decide (v ∈ ({request} : Finset V)))).map P.colour) := by
    rw [hSingle]
    simp only [List.map_cons,List.map_nil,PartialRows.colour,ite_eq_left hReq]
    exact List.Perm.swap _ _ _
  obtain ⟨Q,hKey,hRest,hTemp,hBal,hSafe,_⟩ :=
    exists_packet_repair_bundle P F G {request} (Finset.singleton_subset_iff.mpr hReq)
    (fun v hv => (Finset.mem_singleton.mp hv).symm ▸ hReqParent)
    hSpares hKeys _ _ hColourFresh hNoOffset hEq protect hP
  exact ⟨Q,hKey,hRest,hTemp,hBal,hSafe⟩

theorem exists_packet_repair (P : PartialRows parent root) (F G : FreePacket P)
    {request : V} (hReq : request ∈ P.temporary) (hReqParent : parent request ∈ P.used)
    (hSpares : F.spare ∉ P.used ∧ G.spare ∉ P.used)
    (hKeys : (F.rows.map Prod.fst ++ G.rows.map Prod.fst ++ [F.spare,G.spare]).Nodup)
    (hColourFresh : P.value request+P.value (parent request) ∉ P.rows.map Prod.snd)
    (hNoOffset : P.value request+P.value (parent request) ∉ F.rows.map Prod.snd)
    {missing : ℤ} (hP : P.Balanced missing) :
    ∃ Q : P.Patch, Q.newRows.map Prod.fst =
      F.rows.map Prod.fst ++ G.rows.map Prod.fst ++ [F.spare,G.spare] ∧
      Q.restore = {request} ∧ Q.newTemporary = F.temporary ∪ G.temporary ∧
      Q.apply.Balanced missing := by
  obtain ⟨Q,hKeys,hR,hT,hB,_⟩ :=
    exists_packet_repair_protected P F G hReq hReqParent hSpares hKeys hColourFresh hNoOffset ∅ hP
  exact ⟨Q,hKeys,hR,hT,hB⟩

end FreePacket

end HarmoniousTrees.Compact
