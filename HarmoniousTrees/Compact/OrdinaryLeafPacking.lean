module

public import HarmoniousTrees.Compact.LightSurplus

@[expose] public section

/-! Pack the actual leaves of each heavy opposite pair and retain their
graph shifts and complete vertex inventory. -/

namespace HarmoniousTrees.Compact.ReservedChildPacking

variable {V : Type*} {weight : ℕ → ℕ} {pair : ℕ × ℕ}
  (P : ReservedChildPacking V weight pair)

def matched : List V := P.packing.pairs.flatMap (fun (u,v) => [u,v])

def unmatched : List V := P.packing.leftRest ++ P.packing.rightRest

theorem complete_inventory : (P.unmatched ++ P.matched).Perm (P.left ++ P.right) := by
  classical
  have hCount (a : V) (pairs : List (V × V)) :
      (pairs.flatMap (fun (u,v) => [u,v])).count a =
        (pairs.map Prod.fst).count a+(pairs.map Prod.snd).count a := by
    induction pairs with
    | nil => simp
    | cons q rest ih =>
      rcases q with ⟨u,v⟩
      simp only [List.flatMap_cons,List.map_cons,List.count_append,List.count_cons,List.count_nil,ih]
      omega
  apply List.perm_iff_count.mpr
  intro a
  have hL := List.perm_iff_count.mp P.packing.left_perm a
  have hR := List.perm_iff_count.mp P.packing.right_perm a
  simp only [unmatched,matched,List.count_append,hCount] at hL hR ⊢
  omega

theorem unmatched_actual_shifts (shift : V → ℤ) (magnitude : ℤ)
    (hLeft : ∀ v ∈ P.left, shift v = magnitude)
    (hRight : ∀ v ∈ P.right, shift v = -magnitude) :
    P.unmatched.map shift = P.unmatchedShifts magnitude := by
  unfold unmatched unmatchedShifts
  rw [List.map_append]
  congr 1
  · exact List.map_congr_left (fun v hv =>
      hLeft v (P.packing.left_perm.mem_iff.mp (List.mem_append_right _ hv)))
  · exact List.map_congr_left (fun v hv =>
      hRight v (P.packing.right_perm.mem_iff.mp (List.mem_append_right _ hv)))

theorem matched_actual_shifts (shift : V → ℤ) (magnitude : ℤ)
    (hLeft : ∀ v ∈ P.left, shift v = magnitude)
    (hRight : ∀ v ∈ P.right, shift v = -magnitude) :
    P.matched.map shift = (List.replicate P.packing.pairs.length [magnitude,-magnitude]).flatten := by
  have hPair (r : V × V) (hr : r ∈ P.packing.pairs) : [shift r.1,shift r.2] = [magnitude,-magnitude] := by
    rw [hLeft r.1 (P.packing.left_perm.mem_iff.mp (List.mem_append_left _ (List.mem_map_of_mem hr))),
      hRight r.2 (P.packing.right_perm.mem_iff.mp (List.mem_append_left _ (List.mem_map_of_mem hr)))]
  rw [matched,List.map_flatMap]
  have hEq : P.packing.pairs.map (fun r => [shift r.1,shift r.2]) =
      List.replicate P.packing.pairs.length [magnitude,-magnitude] := by
    rw [← List.map_const]
    exact List.map_congr_left hPair
  rw [List.flatMap_def,← hEq]
  congr 1

end HarmoniousTrees.Compact.ReservedChildPacking

namespace HarmoniousTrees.Compact.GroupedRankPairs

variable {Index V : Type*} [Fintype Index] [DecidableEq V] {classes : Index → Finset ℕ}
  {exceptions : Finset ℕ} {L : ℕ} (P : GroupedRankPairs classes exceptions L)

noncomputable def leafPack (pool : ℕ → Finset V) (p : P.pairs) :
    ReservedChildPacking V (fun r => (pool r).card) p.val where
  reserve := 0
  left := (pool p.val.1).toList
  right := (pool p.val.2).toList
  leftWeight := by simp
  rightWeight := by simp
  packing := maximalChildPacking _ _

noncomputable def unmatchedLeaves (pool : ℕ → Finset V) : List V :=
  P.pairs.attach.toList.flatMap (fun p => (P.leafPack pool p).unmatched)

noncomputable def matchedLeaves (pool : ℕ → Finset V) : List V :=
  P.pairs.attach.toList.flatMap (fun p => (P.leafPack pool p).matched)

noncomputable def matchedMagnitudes (pool : ℕ → Finset V) (magnitude : ℕ → ℤ) : List ℤ :=
  P.pairs.attach.toList.flatMap (fun p =>
    List.replicate (P.leafPack pool p).packing.pairs.length (magnitude p.val.1))

theorem packed_leaf_graph_shifts (pool : ℕ → Finset V) (magnitude : ℕ → ℤ) (shift : V → ℤ)
    (hLeft : ∀ p : P.pairs, ∀ v ∈ pool p.val.1, shift v = magnitude p.val.1)
    (hRight : ∀ p : P.pairs, ∀ v ∈ pool p.val.2, shift v = -magnitude p.val.1) :
    (P.unmatchedLeaves pool).map shift =
      P.unmatchedChildrenShifts (fun r => (pool r).card) (P.leafPack pool) magnitude ∧
      (P.matchedLeaves pool).map shift =
        ((P.matchedMagnitudes pool magnitude).map (fun a => [a,-a])).flatten := by
  constructor
  · rw [unmatchedLeaves,List.map_flatMap,unmatchedChildrenShifts]
    apply List.flatMap_congr
    intro p hp
    exact (P.leafPack pool p).unmatched_actual_shifts shift _ (fun v h => hLeft _ v (Finset.mem_toList.mp h))
      (fun v h => hRight _ v (Finset.mem_toList.mp h))
  · simp only [matchedLeaves,matchedMagnitudes,List.map_flatMap,List.flatten_eq_flatMap]
    rw [List.flatMap_assoc]
    apply List.flatMap_congr
    intro p hp
    rw [(P.leafPack pool p).matched_actual_shifts shift _ (fun v h => hLeft _ v (Finset.mem_toList.mp h))
      (fun v h => hRight _ v (Finset.mem_toList.mp h)),List.map_replicate,List.flatMap_id]

theorem packed_leaf_inventory (pool : ℕ → Finset V)
    (hEmpty : ∀ r, r ∉ Finset.Icc 1 L → pool r = ∅)
    (hDisjoint : ∀ r s, r ≠ s → Disjoint (pool r) (pool s)) :
    ((P.unmatchedLeaves pool) ++ (P.matchedLeaves pool)).Perm
      ((Finset.Icc 1 L).toList.flatMap (fun r => (pool r).toList)) ∧
    ((P.unmatchedLeaves pool) ++ (P.matchedLeaves pool)).Nodup := by
  classical
  let rankPools (p : P.pairs) := (pool p.val.1).toList ++ (pool p.val.2).toList
  let all := P.pairs.attach.toList
  let target := (Finset.Icc 1 L).toList.flatMap (fun r => (pool r).toList)
  have hPair : (P.unmatchedLeaves pool ++ P.matchedLeaves pool).Perm (all.flatMap rankPools) := by
    have h := List.flatMap_append_perm all
      (fun p => (P.leafPack pool p).unmatched) (fun p => (P.leafPack pool p).matched)
    exact h.trans (List.Perm.flatMap_left _ (fun p _ => (P.leafPack pool p).complete_inventory))
  have hNodup : (all.flatMap rankPools).Nodup := by
    apply List.nodup_flatMap.mpr
    refine ⟨fun p _ => ?_,P.pairs.attach.nodup_toList.imp (fun {a b} h => ?_)⟩
    · have hNe := (P.rankBounds p.val p.property).2.1.ne
      apply List.nodup_append.mpr
      exact ⟨(pool p.val.1).nodup_toList,(pool p.val.2).nodup_toList,
        fun x hx y hy he => Finset.disjoint_left.mp (hDisjoint _ _ hNe)
          (Finset.mem_toList.mp hx) (he ▸ Finset.mem_toList.mp hy)⟩
    · intro x hx hy
      change x ∈ (pool a.val.1).toList ++ (pool a.val.2).toList at hx
      change x ∈ (pool b.val.1).toList ++ (pool b.val.2).toList at hy
      have getRank (p : P.pairs) (hx : x ∈ rankPools p) :
          ∃ r ∈ Finset.Icc 1 L, x ∈ pool r ∧ (p.val.1 = r ∨ p.val.2 = r) := by
        rcases List.mem_append.mp hx with ha|hb
        · have ha' := Finset.mem_toList.mp ha
          have hR : p.val.1 ∈ Finset.Icc 1 L := by
            by_contra hn
            simpa [hEmpty _ hn] using ha'
          exact ⟨p.val.1,hR,ha',Or.inl rfl⟩
        · have hb' := Finset.mem_toList.mp hb
          have hR : p.val.2 ∈ Finset.Icc 1 L := by
            by_contra hn
            simpa [hEmpty _ hn] using hb'
          exact ⟨p.val.2,hR,hb',Or.inr rfl⟩
      obtain ⟨r,hr,hxr,hA⟩ := getRank a hx
      obtain ⟨s,_,hxs,hB⟩ := getRank b hy
      have he : r = s := by
        by_contra hn
        exact Finset.disjoint_left.mp (hDisjoint r s hn) hxr hxs
      subst s
      obtain ⟨p,_,hUnique⟩ := P.cover r hr
      exact h (Subtype.ext ((hUnique _ ⟨a.property,hA⟩).trans (hUnique _ ⟨b.property,hB⟩).symm))
  have hTarget : target.Nodup := by
    apply List.nodup_flatMap.mpr
    exact ⟨fun r _ => (pool r).nodup_toList, (Finset.Icc 1 L).nodup_toList.imp
      (fun {a b} h x hx hy => Finset.disjoint_left.mp (hDisjoint a b h)
        (Finset.mem_toList.mp hx) (Finset.mem_toList.mp hy))⟩
  refine ⟨hPair.trans ((List.perm_ext_iff_of_nodup hNodup hTarget).mpr ?_),hPair.nodup_iff.mpr hNodup⟩
  intro x
  simp only [target,List.mem_flatMap,Finset.mem_toList]
  constructor
  · rintro ⟨p,_,hp⟩
    change x ∈ (pool p.val.1).toList ++ (pool p.val.2).toList at hp
    rcases List.mem_append.mp hp with ha|hb
    · have ha' := Finset.mem_toList.mp ha
      exact ⟨p.val.1,by by_contra hn; simpa [hEmpty _ hn] using ha',ha'⟩
    · have hb' := Finset.mem_toList.mp hb
      exact ⟨p.val.2,by by_contra hn; simpa [hEmpty _ hn] using hb',hb'⟩
  · rintro ⟨r,hr,hx⟩
    obtain ⟨p,⟨hp,hContains⟩,_⟩ := P.cover r hr
    refine ⟨⟨p,hp⟩,by simp [all],?_⟩
    change x ∈ (pool p.1).toList ++ (pool p.2).toList
    rw [List.mem_append]
    exact hContains.elim (fun h => Or.inl (Finset.mem_toList.mpr (h.symm ▸ hx)))
      (fun h => Or.inr (Finset.mem_toList.mpr (h.symm ▸ hx)))

end HarmoniousTrees.Compact.GroupedRankPairs
