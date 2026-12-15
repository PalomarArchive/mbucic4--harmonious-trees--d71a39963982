module

public import HarmoniousTrees.Compact.InducedRows
public import HarmoniousTrees.Compact.ReservoirFinish

@[expose] public section

/-! Convert the finished ordinary row table into the graph labelling
consumed by the one-hub and quota-rotation conclusions. -/

namespace HarmoniousTrees.Compact.PartialRows

variable {V : Type*} [Finite V] [DecidableEq V] {G : SimpleGraph V} {root : V} {parent : V → V}

private theorem range_iso_label {W U : Type*} {G₀ : SimpleGraph W} {G₁ : SimpleGraph U}
    (f : G₀ ≃g G₁) (label : U → ℤ) : Set.range (label ∘ f) = Set.range label := by
  ext x
  exact ⟨fun ⟨v,h⟩ => ⟨f v,h⟩,fun ⟨v,h⟩ => ⟨f.symm v,by simpa only [Function.comp_apply,f.apply_symm_apply]⟩⟩

private theorem range_iso_edgeSum {W U : Type*} {G₀ : SimpleGraph W} {G₁ : SimpleGraph U}
    (f : G₀ ≃g G₁) (label : U → ℤ) :
    Set.range (fun e : G₀.edgeSet => edgeSum (label ∘ f) e.val) =
      Set.range (fun e : G₁.edgeSet => edgeSum label e.val) := by
  ext x
  constructor
  · rintro ⟨e,rfl⟩
    exact ⟨⟨Sym2.map f e.val,f.map_mem_edgeSet_iff.mpr e.property⟩,(edgeSum_comp _ _ _).symm⟩
  · rintro ⟨e,rfl⟩
    refine ⟨⟨Sym2.map f.symm e.val,f.symm.map_mem_edgeSet_iff.mpr e.property⟩,?_⟩
    change edgeSum (label ∘ f) (Sym2.map f.symm e.val) = edgeSum label e.val
    rw [edgeSum_comp]
    rcases e with ⟨e,he⟩
    revert he
    exact e.inductionOn (fun a b _ => by simp)

theorem finish_ordinary_one_hub {n : ℕ} [NeZero n] (hCard : Nat.card V = n)
    (hT : G.IsTree) (O : RootedOrientation G root)
    (hParent : ∀ v : {v : V // v ≠ root}, parent v.val = O.parent v)
    (P : PartialRows parent root) (hTemp : P.temporary = ∅) (hBalanced : P.Balanced 0)
    (hLeaf : ∀ v, v ∉ P.used → IsLeafAt G v root)
    {lo hi : ℤ} (hBounds : ∀ x ∈ P.rows.map Prod.snd, x ∈ Set.Icc lo hi)
    (hSpan : hi-lo < (n:ℤ)) :
    ∃ label : V → ZMod n, IsRainbowBijection G label := by
  classical
  let zeroLeaves : Set V := P.retainedᶜ
  let hub : (zeroLeavesᶜ : Set V) := ⟨root,by simp [zeroLeaves,retained,P.root_used]⟩
  let f : G.induce zeroLeavesᶜ ≃g G.induce P.retained :=
    ⟨⟨fun v => ⟨v.val,by simpa [zeroLeaves] using v.property⟩,
      fun v => ⟨v.val,by simpa [zeroLeaves] using v.property⟩,
      fun _ => Subtype.ext rfl,fun _ => Subtype.ext rfl⟩,Iff.rfl⟩
  let old : P.retained → ℤ := fun v => P.value v.val
  obtain ⟨hInj,hInteger,hZero,hBalance⟩ := P.to_induced_integer_labelling hT O hParent hTemp hBalanced
  have hDistinct := hInteger.2.2.2.1
  have hCovered : Set.MapsTo (edgeSum (old ∘ f)) (G.induce zeroLeavesᶜ).edgeSet
      (Set.range (old ∘ f)) := by
    intro e he
    rw [range_iso_label f old]
    have hR : edgeSum (old ∘ f) e ∈ Set.range
        (fun a : (G.induce zeroLeavesᶜ).edgeSet => edgeSum (old ∘ f) a.val) := ⟨⟨e,he⟩,rfl⟩
    rw [range_iso_edgeSum f old,hBalance] at hR
    exact hR.1
  have hWidth : hi + 1 - lo ≤ (n:ℤ) := by omega
  have hRange (v : (zeroLeavesᶜ : Set V)) : (old ∘ f) v ∈ Set.Icc lo hi :=
    hBounds _ (P.value_mem_rows (f v).property)
  have hWidth' (u v : (zeroLeavesᶜ : Set V)) : ((old ∘ f) u-(old ∘ f) v).natAbs < n :=
    int_span_of_Ico ⟨(hRange u).1,Int.lt_add_one_iff.mpr (hRange u).2⟩
      ⟨(hRange v).1,Int.lt_add_one_iff.mpr (hRange v).2⟩ hWidth
  obtain ⟨full,hFull,_⟩ := rainbow_of_one_hub_integer_partial G hCard zeroLeaves hub
    (fun v => hLeaf v.val v.property) (old ∘ f) P.root_value (hInj.comp f.injective)
    (hDistinct.comp_iso f) hCovered hWidth'
  exact ⟨full,hFull⟩

theorem finish_ordinary_multi_hub {n : ℕ} [NeZero n] (hCard : Nat.card V = n)
    (hT : G.IsTree) (O : RootedOrientation G root)
    (hParent : ∀ v : {v : V // v ≠ root}, parent v.val = O.parent v)
    (P : PartialRows parent root) (hTemp : P.temporary = ∅) {z hi : ℤ}
    (hBalanced : P.Balanced z) (hBounds : ∀ a ∈ P.rows.map Prod.snd, a ∈ Set.Icc z hi)
    (zeroLeaves : Set V) (hub : (zeroLeavesᶜ : Set V)) (hRoot : hub.val = root)
    (hZeroLeaves : ∀ v : zeroLeaves, IsLeafAt G v.val hub.val)
    (pending : Set (zeroLeavesᶜ : Set V))
    (hUse : ∀ v : (zeroLeavesᶜ : Set V), v ∉ pending ↔ v.val ∈ P.used)
    (hNoZero : ∀ v ∈ P.used, v ∉ zeroLeaves)
    (hHub : hub ∉ pending)
    (parentLeaf : pending → (pendingᶜ : Set (zeroLeavesᶜ : Set V)))
    (hLeaf : ∀ v : pending, IsLeafAt (G.induce zeroLeavesᶜ) v.val (parentLeaf v).val)
    (keys : List pending) (hKeys : keys.Nodup) (hAll : ∀ v, v ∈ keys)
    {B qPos : ℕ} (hB : 0 < B) (quotas : NegativeQuotas) (hQ : ∀ p ∈ quotas, 0 < p.1)
    (hShifts : (quotaShifts B qPos quotas).Perm (keys.map (fun v => P.value (parentLeaf v).val.val)))
    (hSum : 0 < (quotaShifts B qPos quotas).sum)
    (hHoles : hi-z+1-(P.rows.length:ℤ)+((B:ℤ)-1)*
      ((qPos-reservedPos B quotas : ℕ) : ℤ) ≤ (zeroLeaves.ncard:ℤ)) :
    ∃ label : V → ZMod n, IsRainbowBijection G label := by
  classical
  let H := (G.induce zeroLeavesᶜ).induce pendingᶜ
  let f : H ≃g G.induce P.retained :=
    ⟨⟨fun v => ⟨v.val.val,(hUse v.val).mp v.property⟩,
      fun v => ⟨⟨v.val,hNoZero v.val v.property⟩,(hUse _).mpr v.property⟩,
      fun _ => Subtype.ext (Subtype.ext rfl),fun _ => Subtype.ext rfl⟩,Iff.rfl⟩
  let old : P.retained → ℤ := fun v => P.value v.val
  obtain ⟨hInj,hInteger,hZ,hBalance⟩ := P.to_induced_integer_labelling hT O hParent hTemp hBalanced
  have hDistinct := hInteger.2.2.2.1
  let X := (P.rows.map Prod.snd).toFinset
  have hX : Set.range old = (X : Set ℤ) := by
    ext a
    change (∃ v : P.retained, P.value v.val = a) ↔ a ∈ X
    rw [List.mem_toFinset]
    constructor
    · rintro ⟨v,rfl⟩
      exact P.value_mem_rows v.property
    · intro ha
      rw [← map_rowLabel P.keys_nodup] at ha
      obtain ⟨v,hv,hVal⟩ := List.mem_map.mp ha
      exact ⟨⟨v,hv⟩,hVal⟩
  have hZ' : z ∈ X := by
    change z ∈ (X : Set ℤ)
    rw [← hX]
    exact hZ
  have hOldSet : Set.range (old ∘ f) = (X : Set ℤ) := (range_iso_label f old).trans hX
  have hCols : Set.range (fun e : H.edgeSet => edgeSum (old ∘ f) e.val) = (X.erase z : Set ℤ) := by
    rw [range_iso_edgeSum f old,hBalance,hX]
    ext a
    simp [and_comm]
  have hL : ∀ a ∈ X, a ∈ Set.Icc z hi := fun a h => hBounds a (List.mem_toFinset.mp h)
  have hFall (j : ℕ) (hj : 0 < j) : z-(j:ℤ)*(B:ℤ) ∉ X := by
    intro hz
    have h := (hL _ hz).1
    have hp : 0 < (j:ℤ)*(B:ℤ) := by positivity
    change z ≤ z-(j:ℤ)*(B:ℤ) at h
    omega
  have hOldZero : (old ∘ f) ⟨hub,hHub⟩ = 0 := by
    change P.value hub.val = 0
    rw [hRoot,P.root_value]
  have hCount : X.card = P.rows.length := by
    rw [List.toFinset_card_of_nodup P.values_nodup,List.length_map]
  exact rainbow_of_quota_rotations hCard zeroLeaves hub hZeroLeaves pending parentLeaf hLeaf hHub
    (old ∘ f) hOldZero (hInj.comp f.injective) (hDistinct.comp_iso f) keys hKeys hAll hZ' hOldSet hCols hL
    hB quotas hQ hFall hShifts (sub_lt_self _ hSum) (by simpa only [hCount] using hHoles)

end HarmoniousTrees.Compact.PartialRows
