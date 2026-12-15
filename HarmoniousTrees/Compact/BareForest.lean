module

public import HarmoniousTrees.Compact.GraphClosingRound
public import HarmoniousTrees.Compact.ArrowPatch
public import HarmoniousTrees.Compact.FreePacket
public import HarmoniousTrees.Compact.RestoreGap

@[expose] public section

/-! Activate the middle edge of a bare interval and restore the two
adjacent paths. The bridges protect all preselected closing sites. -/

namespace HarmoniousTrees.Compact

open RootedChains TwoRootedChains

def bareSeed : RawRow := ⟨(0,1),0⟩

def bareClosingGroup : ClosingGroup where
  seeds := [bareSeed]
  shifts := [bareSeed]
  seeds_nodup := by simp
  seeds_coeff := by simp [bareSeed]
  nonempty := by simp
  earlier := ⟨List.mem_cons_self,trivial⟩

theorem bareClosing_terminal (w x : ℤ) :
    evalRaw w x bareClosingGroup.terminal = w+x := by
  simp [bareClosingGroup,ClosingGroup.terminal,rawStart,rawAdd,output,evalRaw,bareSeed,plus,start]

namespace PartialRows

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V}

theorem install_bare_closing_group (P : PartialRows parent root)
    {p q head spare : V} (left right : List V)
    (hKeys : ([head,spare] ++ left ++ right).Nodup)
    (hLeftLen : left.length = 10) (hRightLen : right.length = 10)
    (hNew : ∀ v ∈ [head,spare] ++ left ++ right, v ∉ P.used)
    (hp : p ∈ P.used) (hq : q ∈ P.temporary)
    (hp₀ : P.value p ≠ 0) (hq₀ : P.value q ≠ 0)
    (hEdge : parent spare = head)
    (hLeft : (p :: left ++ [head]).IsChain (fun a b => parent b = a))
    (hRight : (spare :: right ++ [q]).IsChain (fun a b => parent b = a))
    (w x : ℤ) (hXw : x ≠ w) (hw : w ∉ P.rows.map Prod.snd) (hx : x ∉ P.rows.map Prod.snd)
    (protect : Finset ℤ) :
    ∃ Q : P.Patch, Q.newRows.map Prod.fst = [head,spare] ++ left ++ right ∧
      Q.restore = {q} ∧ Q.newTemporary = ∅ ∧
      Q.Transfer [w] [evalRaw w x bareClosingGroup.terminal] ∧
      (∀ t ∈ Q.newRows.map Prod.snd, t = x ∨ t = w ∨
        (t ∉ protect ∧ |t| ≤
          5*((20*(10+(P.rows.map Prod.snd).toFinset.card+24+protect.card)+1 : ℕ) : ℤ) +
            6*(|P.value p|+|P.value q|+|x|+|w|))) := by
  classical
  have hqUsed := (P.temporary_used q hq).1
  have hHeadFresh : head ∉ P.used := hNew _ (by simp)
  have hSpareFresh : spare ∉ P.used := hNew _ (by simp)
  have hTwo := (List.nodup_append.mp (List.nodup_append.mp hKeys).1).1
  have hNe : spare ≠ head := by simpa [List.nodup_cons,ne_comm] using hTwo
  let F := FreePacket.real P head spare hHeadFresh hNe hEdge
  obtain ⟨Q,hQR,hQRest,hQTemp,hQT,hQValues⟩ :=
    F.install x (by simpa [F,FreePacket.real] using hx)
  have hQRows : Q.newRows = [(head,x)] := by simpa [F,FreePacket.real,FreePacket.translated] using hQR
  have hQUsed : Q.apply.used = P.used ++ [head] := by rw [Q.used_append,hQRows]; rfl
  have hQHead : Q.apply.value head = x :=
    Q.value_added _ _ (hQRows.symm ▸ List.mem_cons_self)
  have hQTemp' : Q.apply.temporary = P.temporary ∪ {head} := by
    change (P.temporary \ Q.restore) ∪ Q.newTemporary = _
    rw [hQRest,Finset.sdiff_empty,hQTemp]
    rfl
  have hWQ : w ∉ Q.apply.rows.map Prod.snd := by
    rw [Q.values_append,hQRows]
    simpa [hw,Ne.symm hXw]
  have hQSpare : spare ∉ Q.apply.used := by rw [hQUsed]; simpa [hSpareFresh,hNe]
  have hQHeadUsed : head ∈ Q.apply.used := by rw [hQUsed]; simp
  let edges := [(w,w+x)]
  obtain ⟨R,hRK,hRV,hRRest,hRTemp,hRC⟩ := Q.apply.exists_arrow_patch [spare] (by simp)
    (by simpa using hQSpare) (by simpa [hEdge] using hQHeadUsed) edges
    (by simp [edges,hEdge,hQHead]) (by simp [edges]) (by simpa [edges] using hWQ)
  have hRKeys : R.newRows.map Prod.fst = [spare] := List.perm_singleton.mp hRK
  have hRValues : R.newRows.map Prod.snd = [w] := hRV
  have hRTransfer : R.Transfer [w] [w+x] :=
    R.arrow_transfer edges hRRest hRV hRC (by simp [edges])
  have hRUsed : R.apply.used = (P.used ++ [head]) ++ [spare] := by
    rw [R.used_append,hQUsed,hRKeys]
  have hRTemp' : R.apply.temporary = P.temporary ∪ {head} := by
    change (Q.apply.temporary \ R.restore) ∪ R.newTemporary = _
    rw [hRRest,Finset.sdiff_empty,hRTemp,Finset.union_empty,hQTemp']
  have hRHead : R.apply.value head = x := (R.value_kept _ hQHeadUsed).trans hQHead
  have hRSpare : R.apply.value spare = w := by
    have he : spare ∈ R.newRows.map Prod.fst := hRKeys.symm ▸ List.mem_cons_self
    obtain ⟨⟨v,z⟩,hz,rfl⟩ := List.mem_map.mp he
    have hwz : z ∈ R.newRows.map Prod.snd := List.mem_map_of_mem hz
    rw [hRValues] at hwz
    rcases List.mem_singleton.mp hwz with rfl
    exact R.value_added _ _ hz
  have hRLeftFresh (v : V) (hv : v ∈ left) : v ∉ R.apply.used := by
    rw [hRUsed,List.append_assoc]
    intro h
    rcases List.mem_append.mp h with h|h
    · exact hNew v (List.mem_append_left _ (List.mem_append_right _ hv)) h
    · exact (List.nodup_append.mp (List.nodup_append.mp hKeys).1).2.2 v h v hv rfl
  have hRp : p ∈ R.apply.used := by rw [hRUsed]; exact List.mem_append_left _ (List.mem_append_left _ hp)
  have hRh : head ∈ R.apply.temporary := by rw [hRTemp']; simp
  have hRp₀ : R.apply.value p ≠ 0 := by
    rw [R.value_kept p (by rw [hQUsed]; exact List.mem_append_left _ hp),Q.value_kept _ hp]
    exact hp₀
  have hRh₀ : R.apply.value head ≠ 0 := by
    rw [hRHead]
    exact fun h => hx (h ▸ by simpa only [P.root_value] using P.value_mem_rows P.root_used)
  obtain ⟨L,hLK,hLR,hLT,hLTransfer,hLBound⟩ := R.apply.exists_restore_short_gap_transfer left
    (List.nodup_append.mp (List.nodup_append.mp hKeys).1).2.1 hRLeftFresh hRp hRh
    hRp₀ hRh₀ hLeft hLeftLen protect
  have hLUsed : L.apply.used = (P.used ++ [head] ++ [spare]) ++ left := by
    rw [L.used_append,hRUsed,hLK]
  have hLTemp : L.apply.temporary = P.temporary := by
    change ((R.apply.temporary \ L.restore) ∪ L.newTemporary) = _
    rw [hRTemp',hLR,hLT,Finset.union_empty]
    ext v
    have hh : head ∉ P.temporary := fun h => hHeadFresh (P.temporary_used _ h).1
    simp only [Finset.mem_sdiff,Finset.mem_union,Finset.mem_singleton]
    constructor
    · intro h
      exact h.1.resolve_right h.2
    · intro h
      exact ⟨Or.inl h,fun e => hh (e ▸ h)⟩
  have hFreshRight (v : V) (hv : v ∈ right) : v ∉ L.apply.used := by
    rw [hLUsed,List.append_assoc P.used,List.append_assoc P.used]
    intro h
    rcases List.mem_append.mp h with h|h
    · exact hNew v (List.mem_append_right _ hv) h
    · exact (List.nodup_append.mp hKeys).2.2 _ (by
        simpa only [List.singleton_append,List.cons_append,List.nil_append] using h) v hv rfl
  have hRspare : spare ∈ R.apply.used := by rw [hRUsed]; simp
  have hLspare : spare ∈ L.apply.used := by rw [L.used_append]; exact List.mem_append_left _ hRspare
  have hLspare₀ : L.apply.value spare ≠ 0 := by
    rw [L.value_kept _ hRspare,hRSpare]
    exact fun h => hw (h ▸ by simpa only [P.root_value] using P.value_mem_rows P.root_used)
  have hQq : q ∈ Q.apply.used := by rw [hQUsed]; exact List.mem_append_left _ hqUsed
  have hRq : q ∈ R.apply.used := by rw [R.used_append]; exact List.mem_append_left _ hQq
  have hLq₀ : L.apply.value q ≠ 0 := by
    rw [L.value_kept _ hRq,R.value_kept _ hQq,Q.value_kept _ hqUsed]
    exact hq₀
  obtain ⟨U,hUK,hUR,hUT,hUTransfer,hUBound⟩ := L.apply.exists_restore_short_gap_transfer right
    (List.nodup_append.mp hKeys).2.1 hFreshRight hLspare (hLTemp.symm ▸ hq)
    hLspare₀ hLq₀ hRight hRightLen protect
  have hValueCard (W : PartialRows parent root) :
      (W.rows.map Prod.snd).toFinset.card = W.used.length := by
    rw [List.toFinset_card_of_nodup W.values_nodup]
    simp [PartialRows.used]
  have hRCard : (R.apply.rows.map Prod.snd).toFinset.card =
      (P.rows.map Prod.snd).toFinset.card+2 := by
    rw [hValueCard,hValueCard,hRUsed]
    simp
  have hLCard : (L.apply.rows.map Prod.snd).toFinset.card =
      (P.rows.map Prod.snd).toFinset.card+12 := by
    rw [hValueCard,hValueCard,hLUsed]
    simp [hLeftLen]
  have hRpValue : R.apply.value p = P.value p := by
    rw [R.value_kept p (by rw [hQUsed]; exact List.mem_append_left _ hp),Q.value_kept _ hp]
  have hLqValue : L.apply.value q = P.value q := by
    rw [L.value_kept _ hRq,R.value_kept _ hQq,Q.value_kept _ hqUsed]
  have hLspareValue : L.apply.value spare = w := by rw [L.value_kept _ hRspare,hRSpare]
  let Z := Q.compose (R.compose (L.compose U))
  have hLRestore : (L.compose U).restore = {head} ∪ {q} := by
    change L.restore ∪ (U.restore ∩ R.apply.temporary) = _
    rw [hLR,hUR,Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr
      (by rw [hRTemp']; exact Finset.mem_union_left _ hq))]
  have hRRestore : (R.compose (L.compose U)).restore = {head} ∪ {q} := by
    change R.restore ∪ ((L.compose U).restore ∩ Q.apply.temporary) = _
    rw [hRRest,Finset.empty_union,hLRestore,Finset.inter_eq_left.mpr]
    rw [hQTemp']
    simp only [Finset.union_subset_iff,Finset.singleton_subset_iff,Finset.mem_union]
    exact ⟨Or.inr (Finset.mem_singleton_self _),Or.inl hq⟩
  refine ⟨Z,?_,?_,?_,?_,?_⟩
  · change (Q.newRows ++ (R.newRows ++ (L.newRows ++ U.newRows))).map Prod.fst = _
    rw [List.map_append,List.map_append,List.map_append,hQRows,hRKeys,hLK,hUK,List.append_assoc]
    rfl
  · change Q.restore ∪ ((R.compose (L.compose U)).restore ∩ P.temporary) = _
    rw [hQRest,Finset.empty_union,hRRestore]
    ext v
    simp only [Finset.mem_inter,Finset.mem_union,Finset.mem_singleton]
    constructor
    · rintro ⟨he|he,hp⟩
      · subst v
        exact (hHeadFresh (P.temporary_used _ hp).1).elim
      · exact he
    · rintro rfl
      exact ⟨Or.inr rfl,hq⟩
  · change (Q.newTemporary \ (R.compose (L.compose U)).restore) ∪
      ((R.newTemporary \ (L.compose U).restore) ∪
        ((L.newTemporary \ U.restore) ∪ U.newTemporary)) = _
    rw [hQTemp,hRRestore,hRTemp,hLT,hUT]
    rw [show F.temporary = {head} from rfl]
    simp
  · rw [bareClosing_terminal]
    have hBoth := PartialRows.Patch.transfer_compose hLTransfer hUTransfer
    have hRBoth := PartialRows.Patch.transfer_compose hRTransfer hBoth
    simpa only [List.append_nil,List.nil_append] using PartialRows.Patch.transfer_compose hQT hRBoth
  · intro v hv
    change v ∈ (Q.newRows ++ (R.newRows ++ (L.newRows ++ U.newRows))).map Prod.snd at hv
    simp only [List.map_append,hQRows,List.map_cons,List.map_nil,hRValues,List.mem_append,
      List.mem_singleton] at hv
    rcases hv with rfl|(rfl|hl|hu)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · obtain ⟨hFresh,hBound⟩ := hLBound _ hl
      rw [hRCard,hRpValue,hRHead] at hBound
      exact Or.inr (Or.inr ⟨hFresh,hBound.trans (by
        push_cast
        linarith [abs_nonneg (P.value q),abs_nonneg w])⟩)
    · obtain ⟨hFresh,hBound⟩ := hUBound _ hu
      rw [hLCard,hLspareValue,hLqValue] at hBound
      exact Or.inr (Or.inr ⟨hFresh,hBound.trans (by
        push_cast
        linarith [abs_nonneg (P.value p),abs_nonneg x])⟩)

end PartialRows

end HarmoniousTrees.Compact
