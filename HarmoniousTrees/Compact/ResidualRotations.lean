module

public import HarmoniousTrees.Compact.RotationBlocks

@[expose] public section

/-! Exact residual-shift packing with no extra hole cost for a repeated site. -/

namespace HarmoniousTrees.Compact

open IntegerRoutes

/-- A packing of the nonzero quota shifts coupled to the old missing colour. -/
structure ResidualRotation (X : Finset ℤ) (z lo hi : ℤ) (shifts : List ℤ) where
  arrows : List (ℤ × ℤ)
  below : ℤ
  above : ℤ
  below_nonnegative : 0 ≤ below
  above_nonnegative : 0 ≤ above
  shifts_perm : (arrows.map (fun e => e.2 - e.1)).Perm shifts
  rows_nodup : (arrows.map Prod.fst).Nodup
  columns_nodup : (arrows.map Prod.snd).Nodup
  rows_fresh : ∀ e ∈ arrows, e.1 ∉ X
  columns_fresh : ∀ e ∈ arrows, e.2 ∉ X.erase z
  balanced : ((z - shifts.sum) :: arrows.map Prod.snd).Perm (z :: arrows.map Prod.fst)
  inside : ∀ e ∈ arrows, e.1 ∈ Set.Icc (lo - below) (hi + above) ∧
    e.2 ∈ Set.Icc (lo - below) (hi + above)

private theorem flatten_parts (parts : List (Multiset ℤ)) :
    ((((parts.map Multiset.toList).flatten : List ℤ) : Multiset ℤ)) = parts.sum := by
  induction parts with
  | nil => rfl
  | cons p ps ih =>
    change (p.toList : Multiset ℤ) + (((ps.map Multiset.toList).flatten : List ℤ) : Multiset ℤ) = p + ps.sum
    rw [Multiset.coe_toList,ih]

private theorem sum_eq_mul_count (xs : List ℤ) (B : ℤ) (h : ∀ x ∈ xs, x = B) :
    xs.sum = (xs.length : ℤ) * B := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.sum_cons,h x List.mem_cons_self,
      ih (fun y hy => h y (List.mem_cons_of_mem _ hy)),List.length_cons,Nat.cast_succ]
    ring

private theorem list_sum_nonpos (xs : List ℤ) (h : ∀ x ∈ xs, x ≤ 0) : xs.sum ≤ 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    exact add_nonpos (h _ List.mem_cons_self) (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

private theorem prefix_position_fresh {X : Finset ℤ} {z lo B : ℤ} {xs : List ℤ}
    (hShifts : ∀ x ∈ xs, x = B ∨ x < 0)
    (hGap : z - xs.sum < lo) (hX : ∀ x ∈ X, lo ≤ x)
    (hFall : ∀ j : ℕ, 0 < j → z - (j : ℤ) * B ∉ X)
    {i : ℕ} (hi : 0 < i) : z - prefixSum (positiveFirst xs) i ∉ X := by
  let pos := xs.filter (fun x => decide (0 < x))
  let neg := xs.filter (fun x => !(decide (0 < x)))
  change z - prefixSum (pos ++ neg) i ∉ X
  by_cases h : i ≤ pos.length
  · rw [prefixSum,List.take_append_of_le_length h,sum_eq_mul_count _ B (fun x hx => ?_),
      List.length_take,Nat.min_eq_left h]
    · exact hFall i hi
    · obtain ⟨hMem,hp⟩ := List.mem_filter.mp (List.mem_of_mem_take hx : x ∈ pos)
      exact (hShifts x hMem).resolve_right (not_lt_of_ge (of_decide_eq_true hp).le)
  · have hDrop : ((pos ++ neg).drop i).sum ≤ 0 := by
      rw [List.drop_append,List.drop_eq_nil_of_le (Nat.le_of_not_ge h),List.nil_append]
      apply list_sum_nonpos
      intro x hx
      have hn := (List.mem_filter.mp (List.mem_of_mem_drop hx : x ∈ neg)).2
      change (!decide (0 < x)) = true at hn
      by_contra! h'
      simp [h'] at hn
    have hSum : (pos ++ neg).sum = xs.sum := (positiveFirst_perm xs).sum_eq
    have hSplit := congrArg List.sum (List.take_append_drop i (pos ++ neg))
    rw [List.sum_append,hSum] at hSplit
    intro hx
    have hlo := hX _ hx
    unfold prefixSum at hlo
    omega

/-- The residual walk may return to a new site. Split those cycles off,
place them above the old labels, and charge the same (B-1) per fall. -/
theorem residual_rotations {X : Finset ℤ} {z lo hi B : ℤ} (hB : 0 < B) (hz : z ∈ X)
    (hBounds : ∀ x ∈ X, x ∈ Set.Icc lo hi)
    (hFall : ∀ j : ℕ, 0 < j → z - (j : ℤ) * B ∉ X)
    (xs : List ℤ) (hShifts : ∀ x ∈ xs, x = B ∨ x < 0)
    (hGap : z - xs.sum < lo) :
    ∃ P : ResidualRotation X z lo hi xs,
      P.below + P.above ≤ (xs.length : ℤ) + (B - 1) * (xs.count B : ℤ) := by
  classical
  obtain ⟨parts,rest,hPart,hParts,hRest⟩ := factor_into_cycles (xs : Multiset ℤ)
  let cycles := parts.map Multiset.toList
  let path := positiveFirst rest.toList
  have hRestPath : (path : Multiset ℤ) = rest :=
    (Multiset.coe_eq_coe.mpr (positiveFirst_perm _)).trans (Multiset.coe_toList _)
  have hAll : (cycles.flatten ++ path).Perm xs := by
    apply Multiset.coe_eq_coe.mp
    change (cycles.flatten : Multiset ℤ) + (path : Multiset ℤ) = _
    rw [show (cycles.flatten : Multiset ℤ) = parts.sum from flatten_parts parts,hRestPath,hPart]
  have hPathSum : path.sum = xs.sum := by
    have h := cycle_factor_preserves_sum parts rest (xs : Multiset ℤ) hPart hParts
    rw [← hRestPath] at h
    exact h
  have hPathFree : HasNoZeroSubmultiset (path : Multiset ℤ) := hRestPath ▸ hRest
  have hRestAllowed : ∀ x ∈ rest.toList, x = B ∨ x < 0 := by
    intro x hx
    have hx' := (positiveFirst_perm rest.toList).mem_iff.mpr hx
    exact hShifts x (hAll.mem_iff.mp (List.mem_append.mpr (Or.inr hx')))
  have hPathAllowed : ∀ x ∈ path, x = B ∨ x < 0 := by
    intro x hx
    exact hShifts x (hAll.mem_iff.mp (List.mem_append.mpr (Or.inr hx)))
  have hCycleAllowed : ∀ x ∈ cycles.flatten, x = B ∨ x < 0 := by
    intro x hx
    exact hShifts x (hAll.mem_iff.mp (List.mem_append.mpr (Or.inl hx)))
  have hCycles : ∀ ys ∈ cycles, IsMinimalZeroSum (ys : Multiset ℤ) := by
    intro ys hy
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hy
    rw [Multiset.coe_toList]
    exact hParts s hs
  let loops := tight_cycles (hi + 1) cycles hCycles
  let chain := arrows z path
  let below := positiveMass path
  let above := cycleSiteCount cycles
  have hBelow : 0 ≤ below := positiveMass_nonnegative _
  have hAbove : 0 ≤ above := cycleSiteCount_nonnegative _
  have hzBounds := hBounds z hz
  have hTotal : 0 < xs.sum := by
    have h := hzBounds.1
    change lo ≤ z at h
    omega
  have hRestSum : rest.toList.sum = xs.sum := (positiveFirst_perm _).sum_eq.symm.trans hPathSum
  have hPrefix (i : ℕ) : 0 ≤ prefixSum path i ∧ prefixSum path i ≤ below :=
    ⟨prefix_positiveFirst_nonnegative _ (hRestSum.symm ▸ hTotal.le) i, prefix_le_positiveMass _ _⟩
  have hFresh (i : ℕ) (hi' : 0 < i) : z - prefixSum path i ∉ X :=
    prefix_position_fresh hRestAllowed (hRestSum.symm ▸ hGap)
      (fun x hx => (hBounds x hx).1) hFall hi'
  have hChain (e : ℤ × ℤ) (he : e ∈ chain) :
      e.1 ∉ X ∧ e.2 ∉ X.erase z ∧ e.1 ∈ Set.Icc (lo-below) hi ∧ e.2 ∈ Set.Icc (lo-below) hi := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp he
    have hRow := hPrefix (i.val+1)
    have hCol := hPrefix i.val
    have hLo := hzBounds.1
    have hHi := hzBounds.2
    change lo ≤ z at hLo
    change z ≤ hi at hHi
    refine ⟨hFresh _ (Nat.succ_pos _),?_,?_,?_⟩
    · intro h
      have hErase := Finset.mem_erase.mp h
      by_cases hzero : i.val = 0
      · exact hErase.1 (by change z - prefixSum path i.val = z; simp [hzero,prefixSum])
      · exact hFresh _ (Nat.pos_of_ne_zero hzero) hErase.2
    · change lo-below ≤ z - prefixSum path (i.val+1) ∧ z - prefixSum path (i.val+1) ≤ hi
      omega
    · change lo-below ≤ z - prefixSum path i.val ∧ z - prefixSum path i.val ≤ hi
      omega
  have hLoopOutside (e : ℤ × ℤ) (he : e ∈ loops.arrows) :
      hi < e.1 ∧ hi < e.2 := by
    have hh := loops.inside e he
    exact ⟨(Int.lt_add_one_iff.mpr le_rfl).trans_le hh.1.1,
      (Int.lt_add_one_iff.mpr le_rfl).trans_le hh.2.1⟩
  have nodup {pick : ℤ × ℤ → ℤ} (hL : (loops.arrows.map pick).Nodup)
      (hC : (chain.map pick).Nodup) (hP : ∀ e, pick e = e.1 ∨ pick e = e.2) :
      ((loops.arrows ++ chain).map pick).Nodup := by
    rw [List.map_append]
    refine List.nodup_append.mpr ⟨hL,hC,?_⟩
    intro a ha b hb
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp ha
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hb
    have he' := hLoopOutside e he
    have hf' := (hChain f hf).2.2
    have hBig : hi < pick e := (hP e).elim (fun h => h.symm ▸ he'.1) (fun h => h.symm ▸ he'.2)
    have hSmall : pick f ≤ hi := (hP f).elim (fun h => h.symm ▸ hf'.1.2) (fun h => h.symm ▸ hf'.2.2)
    exact ne_of_gt (hSmall.trans_lt hBig)
  let P : ResidualRotation X z lo hi xs :=
    { arrows := loops.arrows ++ chain
      below := below
      above := above
      below_nonnegative := hBelow
      above_nonnegative := hAbove
      shifts_perm := by
        rw [List.map_append,show chain.map (fun e => e.2 - e.1) = path from arrowShifts _ _]
        exact (loops.shifts_perm.append_right path).trans hAll
      rows_nodup := nodup loops.rows_nodup (pathRows_nodup _ _ hPathFree) (fun _ => Or.inl rfl)
      columns_nodup := nodup loops.columns_nodup (pathColumns_nodup _ _ hPathFree) (fun _ => Or.inr rfl)
      rows_fresh := by
        intro e he
        rcases List.mem_append.mp he with h | h
        · exact fun hm => (not_lt_of_ge ((hBounds _ hm).2)) (hLoopOutside e h).1
        · exact (hChain e h).1
      columns_fresh := by
        intro e he
        rcases List.mem_append.mp he with h | h
        · exact fun hm => (not_lt_of_ge ((hBounds _ (Finset.mem_erase.mp hm).2).2)) (hLoopOutside e h).2
        · exact (hChain e h).2.1
      balanced := by
        have h := (loops.balanced.symm.append (path_endpoints z path))
        simp only [List.map_append,← hPathSum,chain,arrowRows,arrowColumns]
        exact List.perm_middle.symm.trans (h.trans List.perm_middle)
      inside := by
        intro e he
        rcases List.mem_append.mp he with h | h
        · obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ := loops.inside e h
          have hL := hzBounds.1
          have hR := hzBounds.2
          change lo ≤ z at hL
          change z ≤ hi at hR
          change (lo-below ≤ e.1 ∧ e.1 ≤ hi+above) ∧ (lo-below ≤ e.2 ∧ e.2 ≤ hi+above)
          change hi+1 ≤ e.1 at h₁
          change e.1 < hi+1+above at h₂
          change hi+1 ≤ e.2 at h₃
          change e.2 < hi+1+above at h₄
          omega
        · obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ := (hChain e h).2.2
          exact ⟨⟨h₁,h₂.trans (by omega)⟩,⟨h₃,h₄.trans (by omega)⟩⟩ }
  refine ⟨P,?_⟩
  have hLoopBudget := cycleSiteCount_le hB cycles hCycles hCycleAllowed
  have hPathBudget : below ≤ (path.length : ℤ) + (B-1) * (path.count B : ℤ) := by
    rw [show below = positiveMass path from rfl,positiveMass_eq_count hB path hPathAllowed]
    have hc : (path.count B : ℤ) ≤ path.length := by exact_mod_cast List.count_le_length
    nlinarith
  have hCombinedL := hAll.length_eq
  have hCombinedC := hAll.count_eq B
  simp only [List.length_append,List.count_append] at hCombinedL hCombinedC
  have hCL : (cycles.flatten.length : ℤ) + (path.length : ℤ) = xs.length := by
    exact_mod_cast hCombinedL
  have hCC : (cycles.flatten.count B : ℤ) + (path.count B : ℤ) = xs.count B := by
    exact_mod_cast hCombinedC
  change below + cycleSiteCount cycles ≤ _
  nlinarith

end HarmoniousTrees.Compact
