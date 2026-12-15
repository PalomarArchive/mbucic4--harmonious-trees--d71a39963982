module

public import HarmoniousTrees.Compact.BridgeChain
public import HarmoniousTrees.Compact.BridgeLengths

@[expose] public section

/-! The paired length adjustment in the compact neutral gap construction. -/

namespace HarmoniousTrees.Compact

theorem pathSums_append_block {A : Type*} [Add A] (left block right : List A) {a b : A}
    (hStart : block.head? = some a) (hEnd : block.getLast? = some b) :
    pathSums (left ++ block ++ right) =
      pathSums (left ++ [a]) ++ pathSums block ++ pathSums (b :: right) := by
  have h₁ : pathSums (left ++ block ++ right) =
      pathSums (left ++ [a]) ++ pathSums (block ++ right) := by
    cases block with
    | nil => simp at hStart
    | cons x tail =>
      have hx : x = a := by simpa using hStart
      subst x
      simpa only [List.append_assoc, List.cons_append] using
        pathSums_append_overlap left a (tail ++ right)
  have hLast : block.dropLast ++ [b] = block := List.dropLast_append_getLast? _ hEnd
  have h₂ : pathSums (block ++ right) =
      pathSums block ++ pathSums (b :: right) := by
    conv_lhs => rw [← hLast, List.append_assoc, List.singleton_append]
    rw [pathSums_append_overlap, hLast]
  rw [h₁, h₂, List.append_assoc]

/-- The two opposite halving paths exchange their noninitial labels as colours. -/
theorem neutral_gap_with_opposite_halves (p q x : ℤ) (j : ℕ) (left middle right : List ℤ)
    (hLeft : NeutralGap p ((-2 : ℤ)^j*x) left)
    (hMiddle : NeutralGap x ((-2 : ℤ)^j*(-x)) middle)
    (hRight : NeutralGap (-x) q right) :
    NeutralGap p q (left ++ halvingPath x j ++ middle ++ halvingPath (-x) j ++ right) := by
  classical
  let U := halvingPath x j
  let W := halvingPath (-x) j
  let u := (-2 : ℤ)^j*x
  let w := (-2 : ℤ)^j*(-x)
  have hU := pathSums_append_block (p :: left) U (middle ++ W ++ right ++ [q])
    (halvingPath_head x j) (halvingPath_last x j)
  have hW := pathSums_append_block (x :: middle) W (right ++ [q])
    (halvingPath_head (-x) j) (halvingPath_last (-x) j)
  have hColours : pathSums (p :: (left ++ U ++ middle ++ W ++ right) ++ [q]) =
      pathSums (p :: left ++ [u]) ++ pathSums U ++
        pathSums (x :: middle ++ [w]) ++ pathSums W ++ pathSums (-x :: right ++ [q]) := by
    have h₁ : pathSums (p :: (left ++ U ++ middle ++ W ++ right) ++ [q]) =
        pathSums (p :: left ++ [u]) ++ pathSums U ++
          pathSums (x :: (middle ++ W ++ right ++ [q])) := by
      simpa only [List.append_assoc, List.cons_append] using hU
    have h₂ : pathSums (x :: (middle ++ W ++ right ++ [q])) =
        pathSums (x :: middle ++ [w]) ++ pathSums W ++ pathSums (-x :: right ++ [q]) := by
      simpa only [List.append_assoc, List.cons_append] using hW
    rw [h₁,h₂]
    simp only [List.append_assoc]
  unfold NeutralGap at hLeft hMiddle hRight ⊢
  change (pathSums (p :: left ++ [u])).Perm (u :: left) at hLeft
  change (pathSums (x :: middle ++ [w])).Perm (w :: middle) at hMiddle
  have huC : pathSums U = W.tail := halvingPath_colours x j
  have hwC : pathSums W = U.tail := by
    simpa [U,W] using halvingPath_colours (-x) j
  change (pathSums (p :: (left ++ U ++ middle ++ W ++ right) ++ [q])).Perm
    (q :: (left ++ U ++ middle ++ W ++ right))
  rw [hColours, huC, hwC]
  apply (((hLeft.append (List.Perm.refl W.tail)).append hMiddle).append (List.Perm.refl U.tail)).append hRight |>.trans
  have hu : u :: U.tail = U := halvingPath_cons_tail x j
  have hw : w :: W.tail = W := halvingPath_cons_tail (-x) j
  apply List.perm_iff_count.mpr
  intro a
  have hCntU := congrArg (List.count a) hu
  have hCntW := congrArg (List.count a) hw
  simp only [List.count_append, List.count_cons] at hCntU hCntW ⊢
  omega

private theorem extend_protected_sites (S : Finset ℤ) (used new : List ℤ)
    (hu : used.Nodup) (hn : new.Nodup)
    (hUsed : ∀ v ∈ used, v ∉ S)
    (hNew : ∀ v ∈ new, v ∉ S ∪ used.toFinset) :
    (used ++ new).Nodup ∧ ∀ v ∈ used ++ new, v ∉ S := by
  refine ⟨List.nodup_append.mpr ⟨hu,hn,?_⟩,?_⟩
  · intro a ha b hb e
    subst b
    exact hNew a hb (Finset.mem_union_right _ (List.mem_toFinset.mpr ha))
  · intro a ha
    rcases List.mem_append.mp ha with h | h
    · exact hUsed a h
    · exact fun haS => hNew a h (Finset.mem_union_left _ haS)

private theorem enlarge_protected_card (S : Finset ℤ) (used : List ℤ) :
    (S ∪ used.toFinset).card ≤ S.card + used.length :=
  (Finset.card_union_le _ _).trans (Nat.add_le_add_left (List.toFinset_card_le _) _)

private theorem halvingPath_abs_le {x y : ℤ} {j : ℕ} (hj : j ≤ 10)
    (hy : y ∈ halvingPath x j) : |y| ≤ 1024*|x| := by
  obtain ⟨k,hk,rfl⟩ := halvingPath_vals x j _ hy
  rw [abs_mul,abs_pow,abs_neg,abs_of_nonneg (by norm_num : (0:ℤ) ≤ 2)]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg x)
  calc
    (2 : ℤ)^k ≤ 2^10 := pow_le_pow_right₀ (by norm_num) (hk.trans hj)
    _ = _ := by norm_num

/-- An arbitrary gap of at least 53 edges can be filled while protecting all
previously used sites. The bound is linear in the protected count, number of
edges, and endpoint magnitudes. -/
theorem exists_long_neutral_gap {r : ℕ} {p q : ℤ} (S : Finset ℤ)
    (hr : 53 ≤ r) (hZero : 0 ∈ S) (hpS : p ∈ S) (hqS : q ∈ S)
    (hp : p ≠ 0) (hq : q ≠ 0) :
    ∃ inside : List ℤ, inside.length + 1 = r ∧ inside.Nodup ∧
      (∀ v ∈ inside, v ∉ S ∧
        |v| ≤ 140000 * ((S.card+r+1 : ℕ) : ℤ) + 6*(|p|+|q|)) ∧ NeutralGap p q inside := by
  let cap := S.card + r
  let Q := 23000 * ((cap+1 : ℕ) : ℤ) + |p| + |q|
  let WBound := 5 * ((20*(10+cap)+1 : ℕ) : ℤ) + 6*Q
  have hQ : ((cap+1 : ℕ) : ℤ) ≤ Q := by
    dsimp [Q]
    have h₁ := abs_nonneg p
    have h₂ := abs_nonneg q
    have h₃ : (0:ℤ) ≤ (↑(cap+1) : ℤ) := by positivity
    linarith
  have hpQ : |p| ≤ Q := by
    dsimp [Q]
    have h₁ := abs_nonneg q
    have h₂ : (0:ℤ) ≤ (↑(cap+1) : ℤ) := by positivity
    linarith
  have hqQ : |q| ≤ Q := by
    dsimp [Q]
    have h₁ := abs_nonneg p
    have h₂ : (0:ℤ) ≤ (↑(cap+1) : ℤ) := by positivity
    linarith
  have hBig : Q ≤ WBound := by
    dsimp [WBound]
    have h₁ : (0:ℤ) ≤ Q := (by positivity : (0:ℤ) ≤ (↑(cap+1) : ℤ)).trans hQ
    have h₂ : (0:ℤ) ≤ ((20*(10+cap)+1 : ℕ) : ℤ) := by positivity
    linarith
  have hFinal : WBound ≤ 140000 * ((S.card+r+1 : ℕ) : ℤ) + 6*(|p|+|q|) := by
    dsimp [WBound, Q, cap]
    have h₁ : 0 ≤ (S.card : ℤ) := by positivity
    have h₂ : 0 ≤ (r : ℤ) := by positivity
    linarith
  obtain ⟨m,j,hm,hj,hLen⟩ := bridge_length_decomposition hr
  obtain ⟨x,hx,hxBound,hPaths,hFresh,_⟩ := exists_opposite_halving_paths j S
  let U := halvingPath x j
  let V := halvingPath (-x) j
  let u := (-2 : ℤ)^j*x
  let v := (-2 : ℤ)^j*(-x)
  have hUm : u ∈ U := mem_halvingPath_iff.mpr ⟨j,le_rfl,rfl⟩
  have hVm : v ∈ V := mem_halvingPath_iff.mpr ⟨j,le_rfl,rfl⟩
  have hxU : x ∈ U := mem_halvingPath_iff.mpr ⟨0,Nat.zero_le _,by simp⟩
  have hxV : -x ∈ V := mem_halvingPath_iff.mpr ⟨0,Nat.zero_le _,by simp⟩
  have hu0 : u ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) hx.ne'
  have hv0 : v ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) (neg_ne_zero.mpr hx.ne')
  have hCoeff : 2*(j+1)*S.card+1 ≤ 22*S.card+1 := by
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _
  have hSizeX : 1024*|x| ≤ Q := by
    rw [abs_of_pos hx]
    have hh : x ≤ (22*(S.card : ℤ)+1) := hxBound.trans (by exact_mod_cast hCoeff)
    dsimp [Q, cap]
    linarith only [hh, abs_nonneg p, abs_nonneg q, show (0:ℤ) ≤ r by positivity,
      show (0:ℤ) ≤ S.card by positivity]
  have hPathSize : ∀ y ∈ U ++ V, |y| ≤ Q := by
    intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · exact (halvingPath_abs_le hj hy).trans hSizeX
    · exact (halvingPath_abs_le hj hy).trans (by simpa only [abs_neg] using hSizeX)
  let S₀ := S ∪ (U ++ V).toFinset
  have hS₀ : S ⊆ S₀ := Finset.subset_union_left
  have hAdd₀ : ∀ y ∈ U ++ V, y ∈ S₀ := fun y hy =>
    Finset.mem_union_right _ (List.mem_toFinset.mpr hy)
  have hC₀ : S₀.card ≤ S.card + 2*j+2 := by
    have h := enlarge_protected_card S (U ++ V)
    simp only [U,V,List.length_append,halvingPath_length] at h
    change S₀.card ≤ _ at h
    omega
  obtain ⟨left,hLeftLen,hLeftN,hLeftF,hLeftGap⟩ := exists_neutral_bridge_chain (m := 1)
    (cap := cap) (Q := Q) S₀ (by decide) (by dsimp [cap]; omega) (hS₀ hZero)
      (hS₀ hpS) (hAdd₀ u (List.mem_append_left _ hUm)) hp hu0 hpQ
      (hPathSize u (List.mem_append_left _ hUm)) hQ
  let S₁ := S ∪ ((U ++ V) ++ left).toFinset
  have hS₁ : S ⊆ S₁ := Finset.subset_union_left
  have hAdd₁ : ∀ y ∈ U ++ V, y ∈ S₁ := fun y hy =>
    Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_append_left _ hy))
  have hC₁ : S₁.card ≤ S.card + 2*j+12 := by
    have h : S₁.card ≤ S.card + ((U ++ V) ++ left).length := enlarge_protected_card _ _
    simp only [U,V,List.length_append,halvingPath_length] at h
    omega
  obtain ⟨middle,hMiddleLen,hMiddleN,hMiddleF,hMiddleGap⟩ := exists_neutral_bridge_chain (m := 1)
    (cap := cap) (Q := Q) S₁ (by decide) (by dsimp [cap]; omega) (hS₁ hZero)
      (hAdd₁ x (List.mem_append_left _ hxU)) (hAdd₁ v (List.mem_append_right _ hVm))
      hx.ne' hv0 (hPathSize x (List.mem_append_left _ hxU))
      (hPathSize v (List.mem_append_right _ hVm)) hQ
  let S₂ := S ∪ (((U ++ V) ++ left) ++ middle).toFinset
  have hS₂ : S ⊆ S₂ := Finset.subset_union_left
  have hAdd₂ : ∀ y ∈ U ++ V, y ∈ S₂ := fun y hy =>
    Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_append_left _ hy)))
  have hC₂ : S₂.card ≤ S.card + 2*j+22 := by
    have h : S₂.card ≤ S.card + (((U ++ V) ++ left) ++ middle).length :=
      enlarge_protected_card _ _
    simp only [U,V,List.length_append,halvingPath_length] at h
    omega
  obtain ⟨right,hRightLen,hRightN,hRightF,hRightGap⟩ := exists_neutral_bridge_chain (m := m-2)
    (cap := cap) (Q := Q) S₂ (by omega) (by dsimp [cap]; omega) (hS₂ hZero)
      (hAdd₂ (-x) (List.mem_append_right _ hxV)) (hS₂ hqS)
      (neg_ne_zero.mpr hx.ne') hq (hPathSize (-x) (List.mem_append_right _ hxV)) hqQ hQ
  have hFirst := extend_protected_sites S (U ++ V) left hPaths hLeftN hFresh
    (fun y hy => (hLeftF y hy).1)
  have hSecond := extend_protected_sites S ((U ++ V) ++ left) middle hFirst.1 hMiddleN hFirst.2
    (fun y hy => (hMiddleF y hy).1)
  have hThird := extend_protected_sites S (((U ++ V) ++ left) ++ middle) right
    hSecond.1 hRightN hSecond.2 (fun y hy => (hRightF y hy).1)
  have hPerm : (left ++ U ++ middle ++ V ++ right).Perm ((((U ++ V) ++ left) ++ middle) ++ right) := by
    classical
    apply List.perm_iff_count.mpr
    intro a
    simp only [List.count_append]
    omega
  refine ⟨left ++ U ++ middle ++ V ++ right, ?_, hPerm.nodup_iff.mpr hThird.1, ?_, ?_⟩
  · simp only [U,V,List.length_append,halvingPath_length]
    omega
  · intro y hy
    refine ⟨hThird.2 y (hPerm.mem_iff.mp hy), le_trans ?_ hFinal⟩
    simp only [List.mem_append] at hy
    rcases hy with (((hl|hu)|hmiddle)|hv)|hright
    · exact (hLeftF y hl).2
    · exact (hPathSize y (List.mem_append_left _ hu)).trans hBig
    · exact (hMiddleF y hmiddle).2
    · exact (hPathSize y (List.mem_append_right _ hv)).trans hBig
    · exact (hRightF y hright).2
  · exact neutral_gap_with_opposite_halves p q x j left middle right hLeftGap hMiddleGap hRightGap

end HarmoniousTrees.Compact
