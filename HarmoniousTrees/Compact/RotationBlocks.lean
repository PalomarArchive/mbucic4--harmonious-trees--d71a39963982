module

public import HarmoniousTrees.IntegerRoutePlacement
public import Mathlib.Data.Int.Interval

@[expose] public section

/-! Exact interval rotations and tightly placed integral zero-sum cycles. -/

namespace HarmoniousTrees.Compact

open IntegerRoutes

structure BalancedBlock (origin width : ℤ) (shifts : List ℤ) where
  arrows : List (ℤ × ℤ)
  shifts_perm : (arrows.map (fun e => e.2 - e.1)).Perm shifts
  rows_nodup : (arrows.map Prod.fst).Nodup
  columns_nodup : (arrows.map Prod.snd).Nodup
  balanced : (arrows.map Prod.fst).Perm (arrows.map Prod.snd)
  inside : ∀ e ∈ arrows, e.1 ∈ Set.Ico origin (origin + width) ∧
    e.2 ∈ Set.Ico origin (origin + width)

namespace BalancedBlock

def empty (origin : ℤ) : BalancedBlock origin 0 [] :=
  ⟨[], .nil, .nil, .nil, .nil, fun _ h => (List.not_mem_nil h).elim⟩

def append {origin first second : ℤ} {xs ys : List ℤ}
    (X : BalancedBlock origin first xs) (Y : BalancedBlock (origin + first) second ys)
    (hFirst : 0 ≤ first) (hSecond : 0 ≤ second) :
    BalancedBlock origin (first + second) (xs ++ ys) := by
  have disjoint {pick : ℤ × ℤ → ℤ}
      (h₁ : (X.arrows.map pick).Nodup) (h₂ : (Y.arrows.map pick).Nodup)
      (hp : ∀ (a : ℤ × ℤ), pick a = a.1 ∨ pick a = a.2) :
      ((X.arrows ++ Y.arrows).map pick).Nodup := by
    rw [List.map_append]
    refine List.nodup_append.mpr ⟨h₁,h₂,?_⟩
    rintro _ hu _ hv
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hu
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hv
    have ha' := X.inside a ha
    have hb' := Y.inside b hb
    have ha'' : pick a < origin + first :=
      (hp a).elim (fun h => h.symm ▸ ha'.1.2) (fun h => h.symm ▸ ha'.2.2)
    have hb'' : origin + first ≤ pick b :=
      (hp b).elim (fun h => h.symm ▸ hb'.1.1) (fun h => h.symm ▸ hb'.2.1)
    exact ne_of_lt (ha''.trans_le hb'')
  refine ⟨X.arrows ++ Y.arrows, ?_, disjoint X.rows_nodup Y.rows_nodup (fun _ => Or.inl rfl),
    disjoint X.columns_nodup Y.columns_nodup (fun _ => Or.inr rfl), ?_, ?_⟩
  · rw [List.map_append]
    exact X.shifts_perm.append Y.shifts_perm
  · rw [List.map_append, List.map_append]
    exact X.balanced.append Y.balanced
  · intro e he
    rcases List.mem_append.mp he with h | h
    · obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ := X.inside e h
      change (_ ≤ _ ∧ _ < _) ∧ (_ ≤ _ ∧ _ < _)
      omega
    · obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ := Y.inside e h
      change (_ ≤ _ ∧ _ < _) ∧ (_ ≤ _ ∧ _ < _)
      omega

end BalancedBlock

def rotationShifts (a B : ℕ) : List ℤ :=
  List.replicate a (B : ℤ) ++ List.replicate B (-(a : ℤ))

def run (origin : ℤ) (n : ℕ) : List ℤ :=
  (List.range n).map (fun i : ℕ => origin + (i : ℤ))

private theorem mem_run {origin x : ℤ} {n : ℕ} :
    x ∈ run origin n ↔ x ∈ Set.Ico origin (origin + (n : ℤ)) := by
  constructor
  · intro hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    have hi' := (List.mem_range.mp hi)
    change origin ≤ origin + (i : ℤ) ∧ origin + (i : ℤ) < origin + n
    omega
  · rintro ⟨hx₁,hx₂⟩
    refine List.mem_map.mpr ⟨(x - origin).toNat,List.mem_range.mpr ?_,?_⟩
    · omega
    · omega

private theorem run_nodup (origin : ℤ) (n : ℕ) : (run origin n).Nodup :=
  List.nodup_range.map (fun i j h => by
    have he : (i : ℤ) = j := add_left_cancel h
    exact_mod_cast he)

theorem run_append_nodup (origin : ℤ) (a b : ℕ) :
    (run origin a ++ run (origin + a) b).Nodup := by
  refine List.nodup_append.mpr ⟨run_nodup _ _,run_nodup _ _,?_⟩
  intro x hx y hy
  exact ne_of_lt ((mem_run.mp hx).2.trans_le (mem_run.mp hy).1)

theorem run_append_mem {origin x : ℤ} {a b : ℕ} :
    x ∈ run origin a ++ run (origin + a) b ↔ x ∈ Set.Ico origin (origin + a + b) := by
  simp only [List.mem_append, mem_run]
  change (origin ≤ x ∧ x < origin + a) ∨ (origin + a ≤ x ∧ x < origin + a + b) ↔
    origin ≤ x ∧ x < origin + a + b
  omega

/-- An entire block of B copies of -a and a copies of B rotates a full interval. -/
def exact_rotation (origin : ℤ) (a B : ℕ) :
    BalancedBlock origin ((a : ℤ) + B) (rotationShifts a B) := by
  let first := (List.range a).map (fun i : ℕ => (origin+(i : ℤ), origin+B+(i : ℤ)))
  let second := (List.range B).map (fun i : ℕ => (origin+a+(i : ℤ), origin+(i : ℤ)))
  have hRows : ((first ++ second).map Prod.fst) = run origin a ++ run (origin + a) B := by
    simp [first, second, run, Function.comp_def]
  have hCols : ((first ++ second).map Prod.snd) = run (origin + B) a ++ run origin B := by
    simp [first, second, run, Function.comp_def]
  refine ⟨first ++ second, ?_, hRows ▸ run_append_nodup _ _ _, ?_, ?_, ?_⟩
  · have h₁ : first.map (fun e => e.2 - e.1) = List.replicate a (B : ℤ) := by
      simp only [first, List.map_map, Function.comp_def, show ∀ i : ℕ, origin + B + (i : ℤ) -
        (origin + i) = B by intro i; ring, List.map_const', List.length_range]
    have h₂ : second.map (fun e => e.2 - e.1) = List.replicate B (-(a : ℤ)) := by
      simp only [second, List.map_map, Function.comp_def, show ∀ i : ℕ, origin + (i : ℤ) -
        (origin + a + i) = -(a : ℤ) by intro i; ring, List.map_const', List.length_range]
    rw [List.map_append,h₁,h₂,rotationShifts]
  · rw [hCols]
    exact List.nodup_append_comm.mp (run_append_nodup origin B a)
  · rw [hRows,hCols]
    refine ((List.perm_ext_iff_of_nodup (run_append_nodup origin a B)
      (run_append_nodup origin B a)).mpr ?_).trans (List.perm_append_comm)
    intro x
    simp only [run_append_mem]
    have he : origin + (a : ℤ) + B = origin + (B : ℤ) + a := by ring
    rw [he]
  · intro e he
    have hR : e.1 ∈ (first ++ second).map Prod.fst := List.mem_map.mpr ⟨e,he,rfl⟩
    have hC : e.2 ∈ (first ++ second).map Prod.snd := List.mem_map.mpr ⟨e,he,rfl⟩
    rw [hRows] at hR
    rw [hCols] at hC
    have hC' : e.2 ∈ run origin B ++ run (origin + B) a :=
      List.mem_append.mpr (List.mem_append.mp hC).symm
    refine ⟨?_, ?_⟩
    · simpa only [← add_assoc] using (run_append_mem.mp hR)
    · simpa only [← add_assoc, show origin + (B : ℤ) + a = origin + (a : ℤ) + B by ring]
        using (run_append_mem.mp hC')

def positiveMass (xs : List ℤ) : ℤ := (xs.map (fun v => max v 0)).sum

theorem positiveMass_nonnegative (xs : List ℤ) : 0 ≤ positiveMass xs := by
  apply List.sum_nonneg
  intro z hz
  obtain ⟨v,-,rfl⟩ := List.mem_map.mp hz
  exact le_max_right _ _

theorem positiveMass_append (xs ys : List ℤ) :
    positiveMass (xs ++ ys) = positiveMass xs + positiveMass ys := by simp [positiveMass]

theorem positiveMass_perm {xs ys : List ℤ} (h : xs.Perm ys) :
    positiveMass xs = positiveMass ys := (h.map _).sum_eq

theorem prefix_le_positiveMass (xs : List ℤ) (i : ℕ) : prefixSum xs i ≤ positiveMass xs := by
  induction xs generalizing i with
  | nil => simp [prefixSum,positiveMass]
  | cons x xs ih =>
    cases i with
    | zero => simpa [prefixSum] using positiveMass_nonnegative (x :: xs)
    | succ i =>
      change x + prefixSum xs i ≤ max x 0 + positiveMass xs
      exact add_le_add (le_max_left _ _) (ih i)

theorem positiveMass_eq_count {B : ℤ} (hB : 0 < B) (xs : List ℤ)
    (hShifts : ∀ x ∈ xs, x = B ∨ x < 0) :
    positiveMass xs = (xs.count B : ℤ) * B := by
  induction xs with
  | nil => simp [positiveMass]
  | cons x xs ih =>
    rw [show positiveMass (x :: xs) = max x 0 + positiveMass xs from rfl,
      ih (fun x hx => hShifts x (List.mem_cons_of_mem _ hx))]
    rcases hShifts x List.mem_cons_self with rfl | hx
    · simp [max_eq_left hB.le, Nat.cast_add, add_mul]
      ring
    · have hne : x ≠ B := by omega
      simp [max_eq_right hx.le,hne]

def positiveFirst (xs : List ℤ) : List ℤ :=
  xs.filter (fun x => decide (0 < x)) ++ xs.filter (fun x => !(decide (0 < x)))

theorem positiveFirst_perm (xs : List ℤ) : (positiveFirst xs).Perm xs := List.filter_append_perm _ _

theorem prefix_nonnegative_of_ordered (pos neg : List ℤ)
    (hPos : ∀ x ∈ pos, 0 ≤ x) (hNeg : ∀ x ∈ neg, x ≤ 0)
    (hTotal : 0 ≤ (pos ++ neg).sum) (i : ℕ) : 0 ≤ prefixSum (pos ++ neg) i := by
  by_cases h : i ≤ pos.length
  · rw [prefixSum,List.take_append_of_le_length h]
    exact List.sum_nonneg (fun x hx => hPos x (List.mem_of_mem_take hx))
  · have hDrop : ((pos ++ neg).drop i).sum ≤ 0 := by
      have sum_nonpos (xs : List ℤ) (h : ∀ x ∈ xs, x ≤ 0) : xs.sum ≤ 0 := by
        induction xs with
        | nil => simp
        | cons x xs ih =>
          exact add_nonpos (h _ List.mem_cons_self) (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))
      apply sum_nonpos
      rw [List.drop_append,List.drop_eq_nil_of_le (le_of_not_ge h),List.nil_append]
      exact fun x hx => hNeg x (List.mem_of_mem_drop hx)
    have hSplit := congrArg List.sum (List.take_append_drop i (pos ++ neg))
    rw [List.sum_append] at hSplit
    unfold prefixSum
    omega

theorem prefix_positiveFirst_nonnegative (xs : List ℤ) (h : 0 ≤ xs.sum) (i : ℕ) :
    0 ≤ prefixSum (positiveFirst xs) i := by
  apply prefix_nonnegative_of_ordered _ _ _ _ ((positiveFirst_perm xs).sum_eq.symm ▸ h)
  · intro x hx
    exact (of_decide_eq_true (List.mem_filter.mp hx).2).le
  · intro x hx
    have hn := (List.mem_filter.mp hx).2
    change (!decide (0 < x)) = true at hn
    by_contra! h
    simp [h] at hn

theorem positive_count_strict {B : ℤ} (hB : 0 < B) (xs : List ℤ)
    (hxNonempty : xs ≠ []) (hxSum : xs.sum = 0) (hShifts : ∀ x ∈ xs, x = B ∨ x < 0) :
    xs.count B < xs.length := by
  have hb : ∃ a ∈ xs, a ≠ B := by
    by_contra h
    have hs : ∀ x ∈ xs, x = B := fun x hx => Classical.byContradiction fun hn => h ⟨x,hx,hn⟩
    obtain ⟨x,ys,rfl⟩ := List.exists_cons_of_ne_nil hxNonempty
    have hp : 0 < x := hs x List.mem_cons_self ▸ hB
    have hy : 0 ≤ ys.sum :=
      List.sum_nonneg (fun y hy => hs y (List.mem_cons_of_mem _ hy) ▸ hB.le)
    rw [List.sum_cons] at hxSum
    omega
  exact List.count_lt_length_iff.mpr hb

/-- Move a minimal zero-sum block into exactly its positive displacement plus
one consecutive sites, which is the tight span estimate needed for rotations. -/
def tight_cycle (origin : ℤ) (xs : List ℤ) (hMin : IsMinimalZeroSum (xs : Multiset ℤ)) :
    BalancedBlock origin (positiveMass xs + 1) xs := by
  let path := positiveFirst xs
  let endpoint := origin + positiveMass xs
  have hPerm := positiveFirst_perm xs
  have hSum : xs.sum = 0 := hMin.2.1
  have hMin' : IsMinimalZeroSum (path : Multiset ℤ) :=
    (Multiset.coe_eq_coe.mpr hPerm).symm ▸ hMin
  obtain ⟨hr,hc,hp⟩ := cycle endpoint path hMin'
  refine ⟨arrows endpoint path, ?_, ?_, ?_, ?_, ?_⟩
  · rw [arrowShifts]
    exact hPerm
  · simpa only [arrowRows] using hr
  · simpa only [arrowColumns] using hc
  · simpa only [arrowRows,arrowColumns] using hp
  · intro e he
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp he
    have hpos (j : ℕ) : 0 ≤ prefixSum path j :=
      prefix_positiveFirst_nonnegative xs (by omega : 0 ≤ xs.sum) j
    have htop (j : ℕ) : prefixSum path j ≤ positiveMass xs :=
      (prefix_le_positiveMass path j).trans_eq (positiveMass_perm hPerm)
    change (origin ≤ endpoint - prefixSum path (i.val+1) ∧ endpoint - prefixSum path (i.val+1) < _) ∧
      (origin ≤ endpoint - prefixSum path i.val ∧ endpoint - prefixSum path i.val < _)
    dsimp [endpoint]
    exact ⟨⟨by have h := htop (i.val+1); omega, by have h := hpos (i.val+1); omega⟩,
      ⟨by have h := htop i.val; omega, by have h := hpos i.val; omega⟩⟩

def cycleSiteCount (cycles : List (List ℤ)) : ℤ :=
  (cycles.map (fun xs => positiveMass xs + 1)).sum

theorem cycleSiteCount_nonnegative (cycles : List (List ℤ)) : 0 ≤ cycleSiteCount cycles := by
  apply List.sum_nonneg
  intro x hx
  obtain ⟨ys,-,rfl⟩ := List.mem_map.mp hx
  have h := positiveMass_nonnegative ys
  omega

def tight_cycles (origin : ℤ) (cycles : List (List ℤ))
    (hMin : ∀ xs ∈ cycles, IsMinimalZeroSum (xs : Multiset ℤ)) :
    BalancedBlock origin (cycleSiteCount cycles) cycles.flatten := by
  induction cycles generalizing origin with
  | nil => exact BalancedBlock.empty origin
  | cons xs cycles ih =>
    have hx : 0 ≤ positiveMass xs + 1 := by have h := positiveMass_nonnegative xs; omega
    exact (tight_cycle origin xs (hMin xs List.mem_cons_self)).append
      (ih (origin + (positiveMass xs + 1)) (fun ys hy => hMin ys (List.mem_cons_of_mem _ hy)))
      hx (cycleSiteCount_nonnegative cycles)

theorem cycleSiteCount_le {B : ℤ} (hB : 0 < B) (cycles : List (List ℤ))
    (hMin : ∀ xs ∈ cycles, IsMinimalZeroSum (xs : Multiset ℤ))
    (hShifts : ∀ x ∈ cycles.flatten, x = B ∨ x < 0) :
    cycleSiteCount cycles ≤ (cycles.flatten.length : ℤ) +
      (B - 1) * (cycles.flatten.count B : ℤ) := by
  induction cycles with
  | nil => simp [cycleSiteCount]
  | cons xs cycles ih =>
    have hxs := fun x hx => hShifts x (List.mem_flatten.mpr ⟨xs,List.mem_cons_self,hx⟩)
    have hMinXs := hMin xs List.mem_cons_self
    have hCount := positive_count_strict hB xs (fun h => hMinXs.1 (by simp [h]))
      (show xs.sum = 0 from hMinXs.2.1) hxs
    have hc : (xs.count B : ℤ) + 1 ≤ xs.length := by omega
    have hTail := ih (fun y hy => hMin y (List.mem_cons_of_mem _ hy))
      (fun x hx => hShifts x (by simp only [List.flatten_cons,List.mem_append]; exact Or.inr hx))
    simp only [cycleSiteCount,List.map_cons,List.sum_cons,List.flatten_cons,List.length_append,
      List.count_append,Nat.cast_add] at hTail ⊢
    rw [positiveMass_eq_count hB xs hxs]
    nlinarith

end HarmoniousTrees.Compact
