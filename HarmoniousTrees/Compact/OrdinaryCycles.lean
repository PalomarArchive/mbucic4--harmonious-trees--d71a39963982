module

public import HarmoniousTrees.Compact.ChainTranslations

@[expose] public section

/-! Place all loop-erased cycles of the exposed list on disjoint fresh
integer sites, keeping every original shift occurrence. -/

namespace HarmoniousTrees.Compact

open RootedChains

theorem shiftEdges_targets (w : ℤ) (steps : List ℤ) :
    (shiftEdges w steps).map Prod.snd = colours Int.add w steps := by
  induction steps generalizing w with
  | nil => rfl
  | cons d rest ih =>
    change (w+d) :: (shiftEdges (w+d) rest).map Prod.snd = (w+d) :: colours Int.add (w+d) rest
    rw [ih]

theorem shiftEdges_sources (w : ℤ) (steps : List ℤ) :
    (shiftEdges w steps).map Prod.fst = labels Int.add w steps := by
  induction steps generalizing w with
  | nil => rfl
  | cons d rest ih =>
    change w :: (shiftEdges (w+d) rest).map Prod.fst = w :: labels Int.add (w+d) rest
    rw [ih]

theorem exists_ordinary_cycle_arrows (cycles : List (List ℤ)) (S : Finset ℤ) {C : ℤ}
    (hC : 0 ≤ C) (hShifts : ∀ ds ∈ cycles, ∀ d ∈ ds, |d| ≤ C)
    (hCycles : ∀ cycle ∈ cycles,
        ∃ w : ℤ, output Int.add w cycle = w ∧ (labels Int.add w cycle).Nodup) :
    ∃ arrows : List (ℤ × ℤ), stepShifts arrows = cycles.flatten ∧
      (arrows.map Prod.fst).Nodup ∧ (arrows.map Prod.snd).Perm (arrows.map Prod.fst) ∧
      ∀ a ∈ arrows.map Prod.fst, a ∉ S ∧
        |a| ≤ (((cycles.flatten.length * (S.card+cycles.flatten.length) + 1 : ℕ) : ℤ)) +
          (cycles.flatten.length : ℤ)*C := by
  induction cycles generalizing S with
  | nil => exact ⟨[],rfl,.nil,.nil,by simp⟩
  | cons ds rest ih =>
    obtain ⟨w,hClosed,hN⟩ := hCycles ds List.mem_cons_self
    obtain ⟨x,_,hXN,hXNeutral,hFresh⟩ :=
      exists_fresh_closed_chain S hClosed hN hC (hShifts ds List.mem_cons_self)
    let front := shiftEdges x ds
    let rows := labels Int.add x ds
    let protect := S ∪ rows.toFinset
    obtain ⟨back,hShift,hBackN,hBackNeutral,hBackFresh⟩ :=
      ih protect (fun ts ht => hShifts ts (List.mem_cons_of_mem _ ht))
        (fun ts ht => hCycles ts (List.mem_cons_of_mem _ ht))
    have hfront : front.map Prod.fst = rows := shiftEdges_sources x ds
    have hcols : front.map Prod.snd = colours Int.add x ds := shiftEdges_targets x ds
    have hP : protect.card ≤ S.card+ds.length :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_left
        ((List.toFinset_card_le _).trans_eq (chain_labels_length _ _ _)) _)
    have hSum : (ds::rest).flatten.length = ds.length+rest.flatten.length := by simp
    refine ⟨front ++ back,?_,?_,?_,?_⟩
    · rw [stepShifts,List.map_append]
      change stepShifts front ++ stepShifts back = _
      rw [hShift,stepShifts_shiftEdges,List.flatten_cons]
    · rw [List.map_append,hfront]
      refine List.nodup_append.mpr ⟨hXN,hBackN,?_⟩
      intro a ha b hb he
      subst b
      exact (hBackFresh a hb).1 (Finset.mem_union_right _ (List.mem_toFinset.mpr ha))
    · simp only [List.map_append,hfront,hcols]
      exact hXNeutral.append hBackNeutral
    · rw [List.map_append,hfront]
      intro a ha
      rcases List.mem_append.mp ha with ha|ha
      · refine ⟨(hFresh a ha).1,(hFresh a ha).2.trans ?_⟩
        rw [hSum]
        gcongr
        all_goals omega
      · refine ⟨fun h => (hBackFresh a ha).1 (Finset.mem_union_left _ h),
          (hBackFresh a ha).2.trans ?_⟩
        let k := rest.flatten.length
        let n := (ds::rest).flatten.length
        have hLen : k ≤ n := by dsimp [k,n]; simp
        have hOcc : protect.card+k ≤ S.card+n := by
          change (ds::rest).flatten.length = ds.length+k at hSum
          change n = ds.length+k at hSum
          omega
        have hMul := Nat.add_le_add_right (Nat.mul_le_mul hLen hOcc) 1
        exact add_le_add (by exact_mod_cast hMul)
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hLen) hC)

end HarmoniousTrees.Compact
