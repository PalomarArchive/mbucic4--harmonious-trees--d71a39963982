module

public import HarmoniousTrees.Compact.RotationLabelling
public import HarmoniousTrees.BoundedResidualInput

@[expose] public section

/-! Finish a reservoir labelling at the hubs once only its least row lacks a colour. -/

namespace HarmoniousTrees.Compact

variable {V : Type*} {G : SimpleGraph V}

theorem missing_mem_of_tree [Finite V] (hTree : G.IsTree) (label : V → ℤ)
    (hInj : Function.Injective label) (hDistinct : HasDistinctEdgeSums G label) (z : ℤ)
    (hBalance : Set.range (fun e : G.edgeSet => edgeSum label e.val) = Set.range label \ {z}) :
    z ∈ Set.range label := by
  by_contra hn
  have hBalance' : Set.range (fun e : G.edgeSet => edgeSum label e.val) = Set.range label := by
    rw [hBalance]
    ext x
    simp only [Set.mem_sdiff, Set.mem_singleton_iff]
    exact ⟨And.left, fun hx => ⟨hx, fun he => hn (he ▸ hx)⟩⟩
  have hEdgeInj : Function.Injective (fun e : G.edgeSet => edgeSum label e.val) := fun a b he =>
    Subtype.ext (hDistinct a.property b.property he)
  have hC : Nat.card G.edgeSet = Nat.card V := by
    rw [Nat.card_congr (Equiv.ofInjective _ hEdgeInj), hBalance', ← Nat.card_congr (Equiv.ofInjective label hInj)]
  have hCount := hTree.ncard_edgeSet_add_one
  change Nat.card G.edgeSet + 1 = Nat.card V at hCount
  omega

theorem rainbow_of_reservoir_quota_finish [Finite V] {n : ℕ} [NeZero n]
    (hCard : Nat.card V = n) (zeroLeaves : Set V) (hub : (zeroLeavesᶜ : Set V))
    (hZeroLeaves : ∀ v : zeroLeaves, IsLeafAt G v.val hub.val)
    (pending : Set (zeroLeavesᶜ : Set V))
    (parent : pending → (pendingᶜ : Set (zeroLeavesᶜ : Set V)))
    (hLeaf : ∀ v : pending, IsLeafAt (G.induce zeroLeavesᶜ) v.val (parent v).val)
    (hTree : ((G.induce zeroLeavesᶜ).induce pendingᶜ).IsTree) (hHubNotPending : hub ∉ pending)
    (old : (pendingᶜ : Set (zeroLeavesᶜ : Set V)) → ℤ)
    (hOldZero : old ⟨hub, hHubNotPending⟩ = 0) (hInj : Function.Injective old)
    (hOld : HasDistinctEdgeSums ((G.induce zeroLeavesᶜ).induce pendingᶜ) old)
    (keys : List pending) (hKeys : keys.Nodup) (hCover : ∀ v, v ∈ keys)
    {z hi : ℤ} (hBounds : ∀ v, old v ∈ Set.Icc z hi)
    (hBalance : Set.range (fun e : ((G.induce zeroLeavesᶜ).induce pendingᶜ).edgeSet => edgeSum old e.val) =
      Set.range old \ {z})
    {B qPos : ℕ} (hB : 0 < B) (quotas : NegativeQuotas) (hQuotas : ∀ p ∈ quotas, 0 < p.1)
    (hPerm : (quotaShifts B qPos quotas).Perm (keys.map (old ∘ parent)))
    (hSum : 0 < (quotaShifts B qPos quotas).sum)
    (hHoles : hi - z + 1 - ((Set.range old).ncard : ℤ) + ((B : ℤ) - 1) *
      ((qPos - reservedPos B quotas : ℕ) : ℤ) ≤ (zeroLeaves.ncard : ℤ)) :
    ∃ label : V → ZMod n, IsRainbowBijection G label := by
  classical
  let X := (Set.finite_range old).toFinset
  have hX : Set.range old = (X : Set ℤ) := ((Set.finite_range old).coe_toFinset).symm
  have hZ : z ∈ X := by
    change z ∈ (X : Set ℤ)
    exact hX ▸ missing_mem_of_tree hTree old hInj hOld z hBalance
  have hColours : Set.range (fun e : ((G.induce zeroLeavesᶜ).induce pendingᶜ).edgeSet => edgeSum old e.val) =
      (X.erase z : Set ℤ) := by
    rw [hBalance, hX]
    ext x
    simp [and_comm]
  have hRange (x : ℤ) (hx : x ∈ X) : x ∈ Set.Icc z hi := by
    have hx' := hX.symm ▸ (show x ∈ (X : Set ℤ) from hx)
    obtain ⟨v, rfl⟩ := hx'
    exact hBounds v
  have hFall (j : ℕ) (hj : 0 < j) : z - (j : ℤ) * (B : ℤ) ∉ X := by
    intro h
    have hp : 0 < (j : ℤ) * (B : ℤ) := mul_pos (by exact_mod_cast hj) (by exact_mod_cast hB)
    exact (not_le_of_gt (sub_lt_self z hp)) (hRange _ h).1
  have hCount : X.card = (Set.range old).ncard := (Set.ncard_eq_toFinset_card _).symm
  exact rainbow_of_quota_rotations hCard zeroLeaves hub hZeroLeaves pending parent hLeaf hHubNotPending old hOldZero
    hInj hOld keys hKeys hCover hZ hX hColours hRange hB quotas hQuotas hFall hPerm (sub_lt_self _ hSum)
    (by simpa only [hCount] using hHoles)

theorem rainbow_of_reservoir_single_hub [Finite V] {n : ℕ} [NeZero n] (hCard : Nat.card V = n)
    (zeroLeaves : Set V) (hub : (zeroLeavesᶜ : Set V))
    (hZeroLeaves : ∀ v : zeroLeaves, IsLeafAt G v.val hub.val)
    (label : (zeroLeavesᶜ : Set V) → ℤ) (hZero : label hub = 0) (hInj : Function.Injective label)
    (hDistinct : HasDistinctEdgeSums (G.induce zeroLeavesᶜ) label) {lo hi : ℤ}
    (hBounds : ∀ v, label v ∈ Set.Icc lo hi) (hSpan : hi - lo < (n : ℤ))
    (hBalance : Set.range (fun e : (G.induce zeroLeavesᶜ).edgeSet => edgeSum label e.val) = Set.range label \ {lo}) :
    ∃ full : V → ZMod n, IsRainbowBijection G full := by
  have hCovered : Set.MapsTo (edgeSum label) (G.induce zeroLeavesᶜ).edgeSet (Set.range label) := by
    intro e he
    have h : edgeSum label e ∈ Set.range (fun e : (G.induce zeroLeavesᶜ).edgeSet => edgeSum label e.val) :=
      ⟨⟨e, he⟩, rfl⟩
    rw [hBalance] at h
    exact h.1
  have hWidth : hi + 1 - lo ≤ (n : ℤ) := by omega
  have hWidth' (u v : (zeroLeavesᶜ : Set V)) : (label u - label v).natAbs < n :=
    int_span_of_Ico ⟨(hBounds u).1, Int.lt_add_one_iff.mpr (hBounds u).2⟩
      ⟨(hBounds v).1, Int.lt_add_one_iff.mpr (hBounds v).2⟩ hWidth
  obtain ⟨full, hFull, _⟩ := rainbow_of_one_hub_integer_partial G hCard zeroLeaves hub hZeroLeaves
    label hZero hInj hDistinct hCovered hWidth'
  exact ⟨full, hFull⟩

theorem rainbow_of_reservoir_exclusions [Finite V] {n : ℕ} [NeZero n] (hCard : Nat.card V = n)
    {zeroLeaves excluded : Set V} (hZeroSubset : zeroLeaves ⊆ excluded) (hub : (excludedᶜ : Set V))
    (hZeroLeaves : ∀ v : zeroLeaves, IsLeafAt G v.val hub.val)
    (hTree : (G.induce excludedᶜ).IsTree) (old : (excludedᶜ : Set V) → ℤ) (hZero : old hub = 0)
    (hInj : Function.Injective old) (hOld : HasDistinctEdgeSums (G.induce excludedᶜ) old) {z hi : ℤ}
    (hBounds : ∀ v, old v ∈ Set.Icc z hi)
    (hBalance : Set.range (fun e : (G.induce excludedᶜ).edgeSet => edgeSum old e.val) = Set.range old \ {z})
    (parent : residualLeaves zeroLeaves excludedᶜ → (excludedᶜ : Set V))
    (hLeaf : ∀ d, IsLeafAt G d.val.val (parent d).val)
    (keys : List (residualLeaves zeroLeaves excludedᶜ)) (hKeys : keys.Nodup) (hCover : ∀ d, d ∈ keys)
    {B qPos : ℕ} (hB : 0 < B) (quotas : NegativeQuotas) (hQuotas : ∀ p ∈ quotas, 0 < p.1)
    (hPerm : (quotaShifts B qPos quotas).Perm (keys.map (old ∘ parent)))
    (hSum : 0 < (quotaShifts B qPos quotas).sum)
    (hHoles : hi - z + 1 - ((Set.range old).ncard : ℤ) + ((B : ℤ) - 1) *
      ((qPos - reservedPos B quotas : ℕ) : ℤ) ≤ (zeroLeaves.ncard : ℤ)) :
    ∃ label : V → ZMod n, IsRainbowBijection G label := by
  classical
  have hUsed : (excludedᶜ : Set V) ⊆ zeroLeavesᶜ := fun _ hw hz => hw (hZeroSubset hz)
  let pending := residualLeaves zeroLeaves excludedᶜ
  let e := residualComplementIso G hUsed
  let before := old ∘ e
  let zHub : (zeroLeavesᶜ : Set V) := ⟨hub.val, hUsed hub.property⟩
  have hAtHub : zHub ∉ pending := not_not.mpr hub.property
  let newParent := e.symm ∘ parent
  have hLeaf' (d : pending) : IsLeafAt (G.induce zeroLeavesᶜ) d.val (newParent d).val :=
    ⟨(hLeaf d).1, fun v hv => Subtype.ext ((hLeaf d).2 v.val hv)⟩
  have hRange : Set.range before = Set.range old := e.surjective.range_comp _
  have hColours : Set.range (fun a : ((G.induce zeroLeavesᶜ).induce pendingᶜ).edgeSet => edgeSum before a.val) =
      Set.range (fun a : (G.induce excludedᶜ).edgeSet => edgeSum old a.val) := by
    have hCom (a : ((G.induce zeroLeavesᶜ).induce pendingᶜ).edgeSet) : edgeSum before a.val = edgeSum old (e.mapEdgeSet a).val :=
      edgeSum_comp e old a.val
    rw [show (fun a : ((G.induce zeroLeavesᶜ).induce pendingᶜ).edgeSet => edgeSum before a.val) =
      (fun a : (G.induce excludedᶜ).edgeSet => edgeSum old a.val) ∘ e.mapEdgeSet from funext hCom]
    exact e.mapEdgeSet.surjective.range_comp _
  have hDraw : (quotaShifts B qPos quotas).Perm (keys.map (before ∘ newParent)) := by
    simpa only [before, newParent, Function.comp_def, e.apply_symm_apply] using hPerm
  have hTree' : ((G.induce zeroLeavesᶜ).induce pendingᶜ).IsTree := e.isTree_iff.mpr hTree
  exact rainbow_of_reservoir_quota_finish hCard zeroLeaves zHub hZeroLeaves pending newParent hLeaf' hTree' hAtHub before
    hZero (hInj.comp e.injective) (hOld.comp_iso e) keys hKeys hCover (fun v => hBounds (e v))
    (by rw [hColours, hRange]; exact hBalance) hB quotas hQuotas hDraw hSum (by rw [hRange]; exact hHoles)

theorem reservoir_quota_holes_of_remainder_bound {B qPos : ℕ} (hB : 0 < B) (quotas : NegativeQuotas)
    (hQuotas : ∀ p ∈ quotas, 0 < p.1) {width zeroQuota cap : ℤ}
    (hSum : 0 < (quotaShifts B qPos quotas).sum) (hCap : -cap ≤ (remainderNeg B quotas).sum)
    (hSize : (B : ℤ) * width + ((B : ℤ) - 1) * ((quotaShifts B qPos quotas).sum + cap) ≤ (B : ℤ) * zeroQuota) :
    width + ((B : ℤ) - 1) * ((qPos - reservedPos B quotas : ℕ) : ℤ) ≤ zeroQuota := by
  have hBi : 0 < (B : ℤ) := by exact_mod_cast hB
  have hB₁ : 0 ≤ (B : ℤ) - 1 := by omega
  have hRem := remainderNeg_sum_nonpos B quotas hQuotas
  have hExact := quota_remainder_sum B qPos quotas
  have hEnough : reservedPos B quotas ≤ qPos := by
    by_contra! hn
    have hi : (qPos : ℤ) - (reservedPos B quotas : ℤ) ≤ 0 := by exact sub_nonpos.mpr (by exact_mod_cast hn.le)
    have hNonpos := mul_nonpos_of_nonpos_of_nonneg hi hBi.le
    omega
  have hBound : (B : ℤ) * ((qPos - reservedPos B quotas : ℕ) : ℤ) ≤ (quotaShifts B qPos quotas).sum + cap := by
    rw [Nat.cast_sub hEnough, mul_comm]
    omega
  apply le_of_mul_le_mul_left _ hBi
  calc
    (B : ℤ) * (width + ((B : ℤ) - 1) * ((qPos - reservedPos B quotas : ℕ) : ℤ)) =
        (B : ℤ) * width + ((B : ℤ) - 1) * ((B : ℤ) * ((qPos - reservedPos B quotas : ℕ) : ℤ)) := by ring
    _ ≤ (B : ℤ) * width + ((B : ℤ) - 1) * ((quotaShifts B qPos quotas).sum + cap) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hBound hB₁)
    _ ≤ _ := hSize

theorem reservoir_quota_remainder_lower {B cap : ℕ} (hB : 0 < B) (quotas : NegativeQuotas)
    (hCap : ∀ p ∈ quotas, p.1 ≤ cap) :
    -(B * cap * quotas.length : ℤ) ≤ (remainderNeg B quotas).sum := by
  induction quotas with
  | nil => simp [remainderNeg]
  | cons first rest ih =>
    rcases first with ⟨a, q⟩
    have hSmall : q % B ≤ B := (Nat.mod_lt q hB).le
    have ha : a ≤ cap := hCap _ (List.mem_cons_self ..)
    have hMass : ((q % B : ℕ) : ℤ) * (a : ℤ) ≤ (B : ℤ) * (cap : ℤ) := by
      exact_mod_cast Nat.mul_le_mul hSmall ha
    have hRest := ih (fun p hp => hCap p (List.mem_cons_of_mem _ hp))
    change -(B * cap * (rest.length + 1) : ℤ) ≤
      (List.replicate (q % B) (-(a : ℤ)) ++ remainderNeg B rest).sum
    rw [List.sum_append, List.sum_replicate]
    simp only [nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_add, mul_one, mul_neg]
    omega

theorem reservoir_quota_holes_of_margin {B qPos : ℕ} (hB : 0 < B) (quotas : NegativeQuotas)
    (hQuotas : ∀ p ∈ quotas, 0 < p.1) (hCap : ∀ p ∈ quotas, p.1 ≤ B) (hLen : quotas.length ≤ B)
    {width zeroQuota : ℤ} (hSum : 0 < (quotaShifts B qPos quotas).sum)
    (hSize : (B : ℤ) * width + ((B : ℤ) - 1) * ((quotaShifts B qPos quotas).sum + (B : ℤ)^3) ≤ (B : ℤ) * zeroQuota) :
    width + ((B : ℤ) - 1) * ((qPos - reservedPos B quotas : ℕ) : ℤ) ≤ zeroQuota := by
  have hBound : (B : ℤ) * B * quotas.length ≤ (B : ℤ)^3 := by
    rw [pow_succ, pow_two]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hLen) (by positivity)
  exact reservoir_quota_holes_of_remainder_bound hB quotas hQuotas hSum
    ((neg_le_neg hBound).trans (reservoir_quota_remainder_lower hB quotas hCap)) hSize

end HarmoniousTrees.Compact
