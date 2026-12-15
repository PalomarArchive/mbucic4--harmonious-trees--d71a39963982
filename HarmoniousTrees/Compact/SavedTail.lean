module

public import HarmoniousTrees.Compact.SavedExtension
public import HarmoniousTrees.Compact.RoundPieces

@[expose] public section

/-! Complete the bounded forest left at the saved place without losing
the missing minimum. -/

namespace HarmoniousTrees.Compact.PartialRows

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V}

def ParentsReady (parent : V → V) (assigned : List V) : List V → Prop
  | [] => True
  | v :: rest => parent v ∈ assigned ∧ ParentsReady parent (v :: assigned) rest

theorem ParentsReady.mono {assigned later order : List V}
    (h : ParentsReady parent assigned order) (hSup : ∀ v ∈ assigned, v ∈ later) :
    ParentsReady parent later order := by
  induction order generalizing assigned later with
  | nil => trivial
  | cons v rest ih =>
    exact ⟨hSup _ h.1,ih h.2 (fun u hu =>
      (List.mem_cons.mp hu).elim (fun he => List.mem_cons.mpr (Or.inl he))
        (fun hm => List.mem_cons_of_mem _ (hSup _ hm)))⟩

def savedTailCap (a : ℤ) (K : ℤ) : ℕ → ℤ
  | 0 => K
  | n+1 => savedTailCap a (2*K+a+1) n

def savedTailQuota (a : ℤ) (K : ℤ) : ℕ → ℕ
  | 0 => 0
  | n+1 => (K+a).toNat+savedTailQuota a (2*K+a+1) n

theorem exists_saved_tail (P : PartialRows parent root) (order : List V)
    (hOrder : order.Nodup) (hFresh : ∀ v ∈ order, v ∉ P.used)
    (hParents : ParentsReady parent P.used order)
    (positive negative : Finset V) (hDis : Disjoint positive negative)
    (hOrdLeaf : ∀ v ∈ order, v ∉ positive ∧ v ∉ negative)
    (hLeaves : ∀ v ∈ positive ∪ negative, v ∉ P.used ∧ parent v ∈ P.used)
    {A B : ℤ} (hAB : 0 ≤ A*B) (hDistinct : B ≠ -A)
    (hPath : ∀ r d : ℤ, 0 ≤ d → Nonempty (IntervalPath A B r d))
    (hPos : ∀ v ∈ positive, P.value (parent v) = B)
    (hNeg : ∀ v ∈ negative, P.value (parent v) = -A)
    {least upper K : ℤ} (hK : 0 ≤ K) (hLeast : -K ≤ least)
    (hUpper : upper ≤ K) (hRange : least ≤ upper)
    (hP : P.Balanced least) (hBounds : ∀ x ∈ P.rows.map Prod.snd, least ≤ x ∧ x ≤ upper)
    (hPosQuota : savedTailQuota (A*B) K order.length ≤ positive.card)
    (hNegQuota : A = 0 ∨ savedTailQuota (A*B) K order.length ≤ negative.card) :
    ∃ (R : PartialRows parent root) (z : ℤ),
      R.Balanced z ∧ R.temporary = P.temporary ∧ RoundPiece.Keeps P R ∧
      (∀ v ∈ order, v ∈ R.used) ∧
      (∀ v ∈ R.used, v ∈ P.used ∨ v ∈ order ∨ v ∈ positive ∪ negative) ∧
      (∀ x ∈ R.rows.map Prod.snd, z ≤ x ∧ x ≤ savedTailCap (A*B) K order.length) ∧
      -savedTailCap (A*B) K order.length ≤ z := by
  classical
  induction order generalizing P positive negative least upper K with
  | nil =>
    exact ⟨P,least,hP,rfl,RoundPiece.Keeps.refl _,by simp,fun _ h => Or.inl h,
      fun _ h => ⟨(hBounds _ h).1,(hBounds _ h).2.trans hUpper⟩,hLeast⟩
  | cons v rest ih =>
    let p := P.value (parent v)
    let M := 2*K+A*B+1
    let need := (K+A*B).toNat
    let leftover := savedTailQuota (A*B) M rest.length
    have hPoolN : (v :: (positive.toList ++ negative.toList)).Nodup := by
      refine List.nodup_cons.mpr ⟨?_,List.nodup_append.mpr ⟨positive.nodup_toList,negative.nodup_toList,?_⟩⟩
      · intro h
        exact (List.mem_append.mp h).elim
          (fun ha => (hOrdLeaf v List.mem_cons_self).1 (Finset.mem_toList.mp ha))
          (fun ha => (hOrdLeaf v List.mem_cons_self).2 (Finset.mem_toList.mp ha))
      · intro a ha b hb he
        subst b
        exact Finset.disjoint_left.mp hDis (Finset.mem_toList.mp ha) (Finset.mem_toList.mp hb)
    have hAbs : |p| ≤ K := by
      obtain ⟨hL,hU⟩ := hBounds _ (P.value_mem_rows hParents.1)
      exact abs_le.mpr ⟨hLeast.trans hL,hU.trans hUpper⟩
    have hNeed : (|p|+A*B).toNat ≤ need := Int.toNat_le_toNat (add_le_add hAbs le_rfl)
    have hPool (a : V) (ha : a ∈ positive.toList ++ negative.toList) :
        a ∈ positive ∪ negative := by
      exact (List.mem_append.mp ha).elim
        (fun h => Finset.mem_union_left _ (Finset.mem_toList.mp h))
        (fun h => Finset.mem_union_right _ (Finset.mem_toList.mp h))
    have hSize : need+leftover ≤ positive.card := hPosQuota
    have hSizeNeg : A = 0 ∨ need+leftover ≤ negative.card := hNegQuota
    obtain ⟨leaves,Q,z,hLen,hTaken,hKeys,hRestore,hTemp,hB,hLow,hLe,hValueBounds⟩ :=
      P.install_saved_descendant (hFresh v List.mem_cons_self) hParents.1 positive.toList negative.toList hPoolN
        (fun a ha => (hLeaves _ (hPool _ ha)).1) (fun a ha => (hLeaves _ (hPool _ ha)).2)
        hAB hDistinct hPath (fun a ha => hPos _ (Finset.mem_toList.mp ha))
        (fun a ha => hNeg _ (Finset.mem_toList.mp ha))
        (by simpa using hNeed.trans (show need ≤ positive.card by omega))
        (hSizeNeg.imp id (fun h => by simpa using hNeed.trans (show need ≤ negative.card by omega)))
        hRange hP hBounds
    let taken := leaves.toFinset
    let pos := positive \ taken
    let neg := negative \ taken
    have hCount : taken.card ≤ need := ((List.toFinset_card_le _).trans hLen).trans hNeed
    have hRemain (s : Finset V) (hs : need+leftover ≤ s.card) : leftover ≤ (s \ taken).card := by
      have hInter := Finset.card_le_card (Finset.inter_subset_right (s₁ := s) (s₂ := taken))
      have hSum := Finset.card_sdiff_add_card_inter s taken
      omega
    have hIds (u : V) : u ∈ Q.apply.used ↔ u ∈ P.used ∨ u ∈ v :: leaves := by
      rw [Q.used_append,List.mem_append]
      exact or_congr_right (hKeys.mem_iff (a := u))
    have hKeeps : RoundPiece.Keeps P Q.apply := (RoundPiece.Keeps.refl P).extend Q
    change least-|p| ≤ z at hLow
    have hPabs := abs_nonneg p
    have hZ : -M ≤ z := by dsimp [M]; omega
    let upper' := upper+|p|+A*B+1
    have hUpper' : upper' ≤ M := by dsimp [upper',M]; omega
    have hRange' : z ≤ upper' := by dsimp [upper']; omega
    have hM : 0 ≤ M := by dsimp [M]; omega
    have hNewTm : Q.apply.temporary = P.temporary := by
      change (P.temporary \ Q.restore) ∪ Q.newTemporary = _
      rw [hRestore,hTemp,Finset.sdiff_empty,Finset.union_empty]
    have hPosSub : pos ⊆ positive := Finset.sdiff_subset
    have hNegSub : neg ⊆ negative := Finset.sdiff_subset
    have hFresh' (u : V) (hu : u ∈ rest) : u ∉ Q.apply.used := by
      rw [hIds]
      refine not_or_intro (hFresh _ (List.mem_cons_of_mem _ hu)) ?_
      rintro hz
      rcases List.mem_cons.mp hz with rfl|hz
      · exact (List.nodup_cons.mp hOrder).1 hu
      · rcases Finset.mem_union.mp (hPool u (hTaken u hz)) with h|h
        · exact (hOrdLeaf u (List.mem_cons_of_mem _ hu)).1 h
        · exact (hOrdLeaf u (List.mem_cons_of_mem _ hu)).2 h
    have hParents' : ParentsReady parent Q.apply.used rest :=
      hParents.2.mono (fun u hu => (hIds u).mpr ((List.mem_cons.mp hu).elim
        (fun he => Or.inr (List.mem_cons.mpr (Or.inl he))) Or.inl))
    have hLeaves' (u : V) (hu : u ∈ pos ∪ neg) : u ∉ Q.apply.used ∧ parent u ∈ Q.apply.used := by
      have hu' := Finset.mem_union.mp hu
      have hOld := hLeaves u (hu'.imp (fun h => hPosSub h) (fun h => hNegSub h) |> Finset.mem_union.mpr)
      refine ⟨?_,(hKeeps _ hOld.2).1⟩
      rw [hIds]
      refine not_or_intro hOld.1 ?_
      rintro he
      rcases List.mem_cons.mp he with rfl|he
      · exact hu'.elim (fun h => (hOrdLeaf u List.mem_cons_self).1 (hPosSub h))
          (fun h => (hOrdLeaf u List.mem_cons_self).2 (hNegSub h))
      · have hNt := hu'.elim (fun h => (Finset.mem_sdiff.mp h).2) (fun h => (Finset.mem_sdiff.mp h).2)
        exact hNt (List.mem_toFinset.mpr he)
    obtain ⟨R,gap,hBal,hRT,hRK,hCovered,hDomain,hFinal,hMin⟩ :=
      ih Q.apply (List.nodup_cons.mp hOrder).2 hFresh' hParents' pos neg
        (Disjoint.mono hPosSub hNegSub hDis)
        (fun u hu => ⟨fun hh => (hOrdLeaf u (List.mem_cons_of_mem _ hu)).1 (hPosSub hh),
          fun hh => (hOrdLeaf u (List.mem_cons_of_mem _ hu)).2 (hNegSub hh)⟩) hLeaves'
        (fun u hu => (hKeeps _ (hLeaves _ (Finset.mem_union_left _ (hPosSub hu))).2).2.trans (hPos _ (hPosSub hu)))
        (fun u hu => (hKeeps _ (hLeaves _ (Finset.mem_union_right _ (hNegSub hu))).2).2.trans (hNeg _ (hNegSub hu)))
        hM hZ hUpper' hRange' hB hValueBounds (hRemain positive hSize) (hSizeNeg.imp id (hRemain negative))
    refine ⟨R,gap,hBal,hRT.trans hNewTm,RoundPiece.Keeps.trans hKeeps hRK,?_,?_,hFinal,hMin⟩
    · intro u hu
      rcases List.mem_cons.mp hu with rfl|hu
      · exact (hRK _ ((hIds _).mpr (Or.inr List.mem_cons_self))).1
      · exact hCovered u hu
    · intro u hu
      rcases hDomain u hu with hu|hu|hu
      · rcases (hIds u).mp hu with hu|hu
        · exact Or.inl hu
        · rcases List.mem_cons.mp hu with rfl|hu
          · exact Or.inr (Or.inl List.mem_cons_self)
          · exact Or.inr (Or.inr (hPool u (hTaken u hu)))
      · exact Or.inr (Or.inl (List.mem_cons_of_mem _ hu))
      · exact Or.inr (Or.inr (Finset.mem_union.mpr
          ((Finset.mem_union.mp hu).imp (fun h => hPosSub h) (fun h => hNegSub h))))

end HarmoniousTrees.Compact.PartialRows
