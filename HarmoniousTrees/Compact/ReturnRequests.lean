module

public import HarmoniousTrees.Compact.MatchedChildren

@[expose] public section

/-! A digit request owns either two matched core arrows or one core arrow and
an auxiliary partner. Its core endpoints, together with immediate leaf
returns, account for the original core arrows exactly. -/

namespace HarmoniousTrees.Compact

structure CoreReturnRequest (Core : Type*) where
  first : Core
  second : Option Core

namespace CoreReturnRequest

variable {Core Leaf : Type*}

def coreChildren (r : CoreReturnRequest Core) : List Core := r.first :: r.second.toList

def childAt (r : CoreReturnRequest Core) (first : Bool) : Option Core :=
  if first then some r.first else r.second

theorem childAt_mem {r : CoreReturnRequest Core} {first : Bool} {v : Core}
    (h : r.childAt first = some v) : v ∈ r.coreChildren := by
  cases first <;> simp_all [childAt, coreChildren]

theorem childAt_injective (rs : List (CoreReturnRequest Core))
    (hNodup : (rs.flatMap coreChildren).Nodup) (a b : Fin rs.length × Bool) {v : Core}
    (ha : rs[a.1.val].childAt a.2 = some v) (hb : rs[b.1.val].childAt b.2 = some v) : a = b := by
  obtain ⟨hWithin, hAcross⟩ := List.nodup_flatMap.mp hNodup
  have hA := childAt_mem ha
  have hB := childAt_mem hb
  have hIndex : a.1 = b.1 := by
    apply Fin.ext
    rcases lt_trichotomy a.1.val b.1.val with h | h | h
    · exact (List.pairwise_iff_getElem.mp hAcross a.1.val b.1.val a.1.isLt b.1.isLt h hA hB).elim
    · exact h
    · exact (List.pairwise_iff_getElem.mp hAcross b.1.val a.1.val b.1.isLt a.1.isLt h hB hA).elim
  refine Prod.ext hIndex ?_
  let r := rs[a.1.val]
  have hOne : r.coreChildren.Nodup := hWithin r (List.getElem_mem _)
  have ha' : r.childAt a.2 = some v := ha
  have hb' : r.childAt b.2 = some v := by simpa only [r, hIndex] using hb
  cases hSideA : a.2 <;> cases hSideB : b.2 <;> simp [childAt, hSideA, hSideB] at ha' hb' ⊢
  · subst v
    simp [coreChildren, ha'] at hOne
  · subst v
    simp [coreChildren, hb'] at hOne

theorem childAt_covers (rs : List (CoreReturnRequest Core)) {v : Core} (hv : v ∈ rs.flatMap coreChildren) :
    ∃ slot : Fin rs.length × Bool, rs[slot.1.val].childAt slot.2 = some v := by
  obtain ⟨r, hr, hm⟩ := List.mem_flatMap.mp hv
  obtain ⟨i, hi, hGet⟩ := List.mem_iff_getElem.mp hr
  change v ∈ r.first :: r.second.toList at hm
  rcases List.mem_cons.mp hm with he | hm
  · exact ⟨(⟨i, hi⟩, true), by simpa [childAt, hGet] using he.symm⟩
  · exact ⟨(⟨i, hi⟩, false), by simpa [childAt, hGet] using hm⟩

theorem coreChildren_length_le (r : CoreReturnRequest Core) : r.coreChildren.length ≤ 2 := by
  rcases r with ⟨_, _ | _⟩ <;> simp [coreChildren]

def startVertices {V : Type*} [DecidableEq V] (r : CoreReturnRequest Core) (vertex : Core → V)
    (exceptional : Finset V) : Finset V :=
  (r.coreChildren.map vertex).toFinset \ exceptional

theorem startVertices_card {V : Type*} [DecidableEq V] (r : CoreReturnRequest Core) (vertex : Core → V)
    (exceptional : Finset V) : (r.startVertices vertex exceptional).card ≤ 2 :=
  Finset.card_le_card Finset.sdiff_subset |>.trans
    ((List.toFinset_card_le _).trans (by simpa only [List.length_map] using r.coreChildren_length_le))

theorem startVertices_mem {V : Type*} [DecidableEq V] (r : CoreReturnRequest Core) (vertex : Core → V)
    (exceptional : Finset V) {c : Core} (h : c ∈ r.coreChildren) (hc : vertex c ∉ exceptional) :
    vertex c ∈ r.startVertices vertex exceptional :=
  Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr (List.mem_map_of_mem h), hc⟩

theorem startVertices_ordinary {V : Type*} [DecidableEq V] (r : CoreReturnRequest Core) (vertex : Core → V)
    (exceptional : Finset V) {v : V} (h : v ∈ r.startVertices vertex exceptional) : v ∉ exceptional :=
  (Finset.mem_sdiff.mp h).2

def paired : MatchedChildren Core Leaf → Option (CoreReturnRequest Core)
  | .coreCore l r => some ⟨l, some r⟩
  | _ => none

def immediate : MatchedChildren Core Leaf → List Core
  | .coreLeaf l _ => [l]
  | .leafCore _ r => [r]
  | _ => []

def gather (matched : List (MatchedChildren Core Leaf)) (unmatched : List Core) : List (CoreReturnRequest Core) :=
  matched.filterMap paired ++ unmatched.map (fun c => ⟨c, none⟩)

theorem paired_of_second (matched : List (MatchedChildren Core Leaf)) (unmatched : List Core)
    {r : CoreReturnRequest Core} (hr : r ∈ gather matched unmatched) {v : Core} (hv : r.second = some v) :
    MatchedChildren.coreCore r.first v ∈ matched := by
  rcases List.mem_append.mp hr with h | h
  · obtain ⟨p, hp, hEq⟩ := List.mem_filterMap.mp h
    cases p with
    | coreCore x y =>
      have he : (⟨x, some y⟩ : CoreReturnRequest Core) = r := Option.some.inj hEq
      subst r
      cases Option.some.inj hv
      exact hp
    | coreLeaf _ _ => cases hEq
    | leafCore _ _ => cases hEq
    | leafLeaf _ _ => cases hEq
  · obtain ⟨x, _, rfl⟩ := List.mem_map.mp h
    cases hv

theorem auxiliary_index (matched : List (MatchedChildren Core Leaf)) (unmatched : List Core)
    (i : Fin (gather matched unmatched).length) (hNone : (gather matched unmatched)[i.val].second = none) :
    (matched.filterMap paired).length ≤ i.val ∧ ∃ h : i.val - (matched.filterMap paired).length < unmatched.length,
      (gather matched unmatched)[i.val].first = unmatched[i.val - (matched.filterMap paired).length]'h := by
  let pairs := matched.filterMap paired
  let unpaired := unmatched.map (fun c => (⟨c, none⟩ : CoreReturnRequest Core))
  have hGe : pairs.length ≤ i.val := by
    by_contra h
    have hLt : i.val < pairs.length := by omega
    have hGet : (gather matched unmatched)[i.val] = pairs[i.val] :=
      List.getElem_append_left (as := pairs) (bs := unpaired) hLt
    rw [hGet] at hNone
    have hMem : pairs[i.val] ∈ pairs := List.getElem_mem hLt
    obtain ⟨p, _, hPair⟩ := List.mem_filterMap.mp hMem
    cases p <;> simp [paired] at hPair
    exact (Option.some_ne_none _ ((congrArg CoreReturnRequest.second hPair).trans hNone))
  have hLt : i.val - pairs.length < unmatched.length := by
    have h := i.isLt
    change i.val < (pairs ++ unpaired).length at h
    simp only [List.length_append, unpaired, List.length_map] at h
    omega
  refine ⟨hGe, hLt, ?_⟩
  change ((pairs ++ unpaired)[i.val]).first = unmatched[i.val - pairs.length]
  rw [List.getElem_append_right hGe]
  simp only [unpaired, List.getElem_map]

def auxiliaryRequestEquiv (matched : List (MatchedChildren Core Leaf)) (unmatched : List Core) :
    Fin unmatched.length ≃ {i : Fin (gather matched unmatched).length // (gather matched unmatched)[i.val].second = none} where
  toFun j :=
    let n := (matched.filterMap paired).length
    let i : Fin (gather matched unmatched).length := ⟨n + j.val, by
      simp only [gather, List.length_append, List.length_map, n]
      exact Nat.add_lt_add_left j.isLt _⟩
    ⟨i, by
      change ((gather matched unmatched)[n + j.val]'(i.isLt)).second = none
      simp only [gather, List.getElem_append_right (show (matched.filterMap paired).length ≤ n + j.val by omega),
        List.getElem_map]⟩
  invFun i := ⟨i.val.val - (matched.filterMap paired).length, by
    obtain ⟨h, _⟩ := (auxiliary_index matched unmatched i.val i.property).2
    exact h⟩
  left_inv j := by
    apply Fin.ext
    change (matched.filterMap paired).length + j.val - (matched.filterMap paired).length = j.val
    omega
  right_inv i := by
    apply Subtype.ext
    apply Fin.ext
    change (matched.filterMap paired).length + (i.val.val - (matched.filterMap paired).length) = i.val.val
    have h := (auxiliary_index matched unmatched i.val i.property).1
    omega

theorem auxiliaryRequestEquiv_child (matched : List (MatchedChildren Core Leaf)) (unmatched : List Core)
    (i : Fin unmatched.length) :
    (gather matched unmatched)[(auxiliaryRequestEquiv matched unmatched i).val.val].first = unmatched[i.val] := by
  let n := (matched.filterMap paired).length
  have hFull : n + i.val < (gather matched unmatched).length := by
    simp only [gather, List.length_append, List.length_map, n]
    omega
  change ((gather matched unmatched)[n + i.val]'hFull).first = unmatched[i.val]
  simp only [gather, List.getElem_append_right (show (matched.filterMap paired).length ≤ n + i.val by omega),
    List.getElem_map, show n + i.val - (matched.filterMap paired).length = i.val by omega]

private theorem matched_inventory (matched : List (MatchedChildren Core Leaf)) :
    ((matched.filterMap paired).flatMap coreChildren ++ matched.flatMap immediate).Perm
      (matched.flatMap MatchedChildren.coreVertices) := by
  induction matched with
  | nil => exact .nil
  | cons p ps ih =>
    cases p with
    | coreCore l r => exact ih.cons r |>.cons l
    | coreLeaf l r => exact List.perm_middle.trans (ih.cons l)
    | leafCore l r => exact List.perm_middle.trans (ih.cons r)
    | leafLeaf l r => exact ih

theorem gather_inventory (matched : List (MatchedChildren Core Leaf)) (unmatched : List Core) :
    ((gather matched unmatched).flatMap coreChildren ++ matched.flatMap immediate).Perm
      (matched.flatMap MatchedChildren.coreVertices ++ unmatched) := by
  have hUnmatched : (unmatched.map (fun c => (⟨c, none⟩ : CoreReturnRequest Core))).flatMap coreChildren = unmatched := by
    simp [List.flatMap_map, coreChildren, Function.comp_def]
  simp only [gather, List.flatMap_append, hUnmatched, List.append_assoc]
  have hMove := (List.perm_append_comm_assoc unmatched (matched.flatMap immediate) []).append_left
    ((matched.filterMap paired).flatMap coreChildren)
  simp only [List.append_nil, ← List.append_assoc] at hMove
  have hClose := (matched_inventory matched).append_right unmatched
  simp only [List.append_assoc] at hMove hClose
  exact hMove.trans hClose

theorem count_le_coreChildren (requests : List (CoreReturnRequest Core)) :
    requests.length ≤ (requests.flatMap coreChildren).length := by
  induction requests with
  | nil => simp
  | cons x xs ih => simp [coreChildren]; omega

theorem gather_count (matched : List (MatchedChildren Core Leaf)) (unmatched : List Core) :
    (gather matched unmatched).length ≤ (matched.flatMap MatchedChildren.coreVertices).length + unmatched.length := by
  have h := (gather_inventory matched unmatched).length_eq
  simp only [List.length_append] at h
  have hLength := count_le_coreChildren (gather matched unmatched)
  omega

theorem gather_covers (matched : List (MatchedChildren Core Leaf)) (unmatched away : List Core)
    (hAway : (matched.flatMap MatchedChildren.coreVertices ++ unmatched).Perm away) (hNo : away.Nodup) :
    ((gather matched unmatched).flatMap coreChildren ++ matched.flatMap immediate).Nodup ∧
      ((gather matched unmatched).flatMap coreChildren ++ matched.flatMap immediate).Perm away ∧
      (gather matched unmatched).length ≤ away.length := by
  have hInventory := (gather_inventory matched unmatched).trans hAway
  have hCount := gather_count matched unmatched
  have hLength := hAway.length_eq
  rw [List.length_append] at hLength
  exact ⟨hInventory.nodup_iff.mpr hNo, hInventory, hCount.trans_eq hLength⟩

end CoreReturnRequest

end HarmoniousTrees.Compact
