module

public import HarmoniousTrees.Compact.FixedRequests

@[expose] public section

/-! Assemble the fixed-edge claims with the single positive chain of
unmatched heavy leaves. All claim outputs stay outside the initial rows. -/

namespace HarmoniousTrees.Compact.FixedRepair

open RankedAffine RootedChains

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet]
  {parent : V → V} {root : V} {child : G.edgeSet → V} {hubs fixed : Finset V}

structure Requests (P : PartialRows parent root) where
  claims : List (RepairClaim P)
  disjoint : claims.Pairwise (fun A B => Disjoint A.edges B.edges)
  distinct : (claims.map RepairClaim.output).Nodup
  fresh : ∀ A ∈ claims, A.output ∉ P.rows.map Prod.snd

def Requests.reserve {P : PartialRows parent root} (S : Requests P) : Finset ℤ :=
  (S.claims.map RepairClaim.output).toFinset

theorem Requests.mem_reserve {P : PartialRows parent root} (S : Requests P) (A : RepairClaim P)
    (hA : A ∈ S.claims) : A.output ∈ S.reserve :=
  List.mem_toFinset.mpr (List.mem_map_of_mem hA)

noncomputable def liftClaim {base P : PartialRows parent root} (A : RepairClaim base)
    (hKeep : RoundPiece.Keeps base P) (hTemp : base.temporary ⊆ P.temporary) : RepairClaim P where
  edges := A.edges
  output := A.output
  input := A.input
  virtual := A.virtual.trans hTemp
  parents := fun v hv => (hKeep _ (A.parents v hv)).1
  replaces := A.replacement_kept P hKeep (A.virtual.trans hTemp)

theorem prepare_claims (R : RankedPartial root child hubs fixed ∅) (hRoot : root ∈ fixed)
    (O : RootedOrientation G root) (hParent : ∀ v : {v : V // v ≠ root}, parent v.val = O.parent v)
    (keys : List V) (hKeys : keys.Nodup) (hFresh : ∀ v ∈ keys, v ∉ fixed)
    (hKeyParent : ∀ v ∈ keys, parent v ∈ fixed)
    (hPositive : ∀ a ∈ keys.map (R.label ∘ parent), 0 < a)
    (C : ℤ) (hC : 0 ≤ C) (hBound : ∀ v ∈ fixed, |R.label v| ≤ C) :
    let old := fixedRows R hRoot parent
    let M := 2*C+1+(keys.map (R.label ∘ parent)).sum
    ∃ P : PartialRows parent root, ∃ S : Requests P,
      RoundPiece.Keeps old P ∧ P.Balanced 0 ∧
      (∀ v, v ∈ P.used ↔ v ∈ fixed ∨ v ∈ keys) ∧
      S.claims.length ≤ fixed.card+1 ∧
      (∀ v, (∃ A ∈ S.claims, v ∈ A.edges) ↔ v ∈ sites parent root fixed ∨ v ∈ keys) ∧
      (∀ A ∈ S.claims, |A.output| ≤ M ∧ |A.input| ≤ M) ∧
      (∀ a ∈ P.rows.map Prod.snd, |a| ≤ M) ∧
      P.temporary = fixed.erase root ∪ keys.toFinset := by
  classical
  intro old M
  let shifts := keys.map (R.label ∘ parent)
  have hShifts : keys.map (old.value ∘ parent) = shifts := by
    apply List.map_congr_left
    intro v hv
    exact fixedRows_value R hRoot parent (hKeyParent v hv)
  have hOldRow (a : ℤ) (ha : a ∈ old.rows.map Prod.snd) : |a| ≤ C := by
    rw [← map_rowLabel old.keys_nodup] at ha
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ha
    have hf := (fixedRows_used R hRoot parent v).mp hv
    change |old.value v| ≤ C
    rw [fixedRows_value R hRoot parent hf]
    exact hBound v hf
  obtain ⟨Q,hQKeys,hQR,hQT,hQBal,hQParent,hQRange,hQReq⟩ :=
    old.prepare_unmatched_heavy_chain keys hKeys (fun v hv h =>
      hFresh v hv ((fixedRows_used R hRoot parent v).mp h))
      (fun v hv => (fixedRows_used R hRoot parent _).mpr (hKeyParent v hv))
      shifts (List.Perm.of_eq hShifts) hPositive (upper := 2*C)
      (fun a ha => by have hh := le_abs_self a; linarith [hOldRow a ha])
      (fixedRows_balanced R hRoot parent)
  change ∀ a ∈ Q.newRows.map Prod.snd, 2*C+1 ≤ a ∧ a < output Int.add (2*C+1) shifts at hQRange
  rw [integer_chain_output] at hQRange hQReq
  let P := Q.apply
  have hKeep : RoundPiece.Keeps old P := (RoundPiece.Keeps.refl _).extend Q
  have hTemp : P.temporary = fixed.erase root ∪ keys.toFinset := by
    change (old.temporary \ Q.restore) ∪ Q.newTemporary = _
    have hEq : old.temporary = fixed.erase root := by
      ext v
      rw [fixedRows_temporary,Finset.mem_erase]
      exact and_comm
    rw [hQR,hQT,Finset.sdiff_empty,hEq]
  have hTempKept : old.temporary ⊆ P.temporary := by
    intro v hv
    rw [hTemp]
    obtain ⟨hV,hN⟩ := (fixedRows_temporary (parent := parent) R hRoot v).mp hv
    exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hN,hV⟩)
  let lifted (v : sites parent root fixed) := liftClaim (claim R hRoot v) hKeep hTempKept
  let fixedClaims := (sites parent root fixed).attach.toList.map lifted
  let heavyClaim : RepairClaim P := ⟨keys.toFinset,2*C+1+shifts.sum,2*C+1,
    fun _ hv => hTemp.symm ▸ Finset.mem_union_right _ hv,
    fun v hv => hQParent v (List.mem_toFinset.mp hv),hQReq⟩
  let extraClaims := if keys = [] then [] else [heavyClaim]
  let reqs := fixedClaims ++ extraClaims
  have hSum : 0 ≤ shifts.sum := List.sum_nonneg (fun a ha => (hPositive a ha).le)
  have hM : M = 2*C+1+shifts.sum := rfl
  have hB : C ≤ M := by rw [hM]; omega
  have hFixed (v : sites parent root fixed) : |(lifted v).output| ≤ 2*C :=
    output_bounds R hRoot hBound v
  have hFixedIn (v : sites parent root fixed) : |(lifted v).input| ≤ C := by
    have hv := (Finset.mem_filter.mp v.property).1
    change |old.value v.val| ≤ C
    rw [fixedRows_value _ _ _ hv]
    exact hBound _ hv
  have hEdges (v : sites parent root fixed) : (lifted v).edges = {v.val} := by
    rfl
  have hDistinct : Function.Injective (fun v => (lifted v).output) := outputs_injective R hRoot O hParent
  have hHeavyAway (v : sites parent root fixed) : Disjoint (lifted v).edges heavyClaim.edges := by
    rw [hEdges]
    apply Finset.disjoint_left.mpr
    intro a ha hb
    have he := Finset.mem_singleton.mp ha
    subst a
    exact hFresh _ (List.mem_toFinset.mp hb) (Finset.mem_filter.mp v.property).1
  have hHeavyOutput (v : sites parent root fixed) : (lifted v).output ≠ heavyClaim.output := by
    have hF := (le_abs_self _).trans (hFixed v)
    change (lifted v).output ≠ 2*C+1+shifts.sum
    omega
  have hReqDis : reqs.Pairwise (fun A B => Disjoint A.edges B.edges) := by
    change (fixedClaims ++ extraClaims).Pairwise _
    rw [List.pairwise_append]
    refine ⟨?_,?_,?_⟩
    · change ((sites parent root fixed).attach.toList.map lifted).Pairwise _
      rw [List.pairwise_map]
      apply (sites parent root fixed).attach.nodup_toList.imp
      intro v w he
      rw [hEdges,hEdges]
      exact Finset.disjoint_singleton.mpr (fun hn => he (Subtype.ext hn))
    · by_cases he : keys = [] <;> simp [extraClaims,he]
    · intro A ha B hb
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp ha
      by_cases he : keys = []
      · simp [extraClaims,he] at hb
      · have he' : B = heavyClaim := by simpa [extraClaims,he] using hb
        exact he'.symm ▸ hHeavyAway v
  have hReqDistinct : (reqs.map RepairClaim.output).Nodup := by
    change ((fixedClaims ++ extraClaims).map RepairClaim.output).Nodup
    rw [List.map_append,List.nodup_append]
    refine ⟨?_,?_,?_⟩
    · change (((sites parent root fixed).attach.toList.map lifted).map RepairClaim.output).Nodup
      rw [List.map_map]
      exact (sites parent root fixed).attach.nodup_toList.map hDistinct
    · by_cases he : keys = [] <;> simp [extraClaims,he]
    · intro a ha b hb he
      obtain ⟨A,hA,rfl⟩ := List.mem_map.mp ha
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hA
      by_cases hv : keys = []
      · simp [extraClaims,hv] at hb
      · have h : b = heavyClaim.output := by simpa [extraClaims,hv] using hb
        exact hHeavyOutput v (he.trans h)
  have hReqFresh (A : RepairClaim P) (hA : A ∈ reqs) : A.output ∉ P.rows.map Prod.snd := by
    intro hUsed
    change A.output ∈ Q.apply.rows.map Prod.snd at hUsed
    rw [Q.values_append,List.mem_append] at hUsed
    rcases List.mem_append.mp hA with hR|hR
    · obtain ⟨v,_,rfl⟩ := List.mem_map.mp hR
      rcases hUsed with hold|hnew
      · exact output_fresh R hRoot O hParent v hold
      · have hsmall := (le_abs_self _).trans (hFixed v)
        have hlarge := (hQRange _ hnew).1
        omega
    · by_cases he : keys = []
      · simp [extraClaims,he] at hR
      · have h : A = heavyClaim := by simpa [extraClaims,he] using hR
        subst A
        rcases hUsed with hold|hnew
        · have hL := (le_abs_self _).trans (hOldRow _ hold)
          change 2*C+1+shifts.sum ≤ C at hL
          omega
        · have hL := (hQRange _ hnew).2
          change 2*C+1+shifts.sum < 2*C+1+shifts.sum at hL
          omega
  refine ⟨P,⟨reqs,hReqDis,hReqDistinct,hReqFresh⟩,hKeep,hQBal,?_,?_,?_,?_,?_,hTemp⟩
  · intro v
    change v ∈ Q.apply.used ↔ _
    rw [Q.used_append,List.mem_append,(fixedRows_used R hRoot parent v),hQKeys.mem_iff]
  · change (fixedClaims ++ extraClaims).length ≤ _
    rw [List.length_append]
    have hNum : fixedClaims.length ≤ fixed.card := by
      simp only [fixedClaims,List.length_map,Finset.length_toList,Finset.card_attach]
      exact Finset.card_le_card (Finset.filter_subset _ _)
    have hExtra : extraClaims.length ≤ 1 := by
      by_cases h : keys = [] <;> simp [extraClaims,h]
    omega
  · intro v
    change (∃ A ∈ reqs, v ∈ A.edges) ↔ _
    constructor
    · rintro ⟨A,hA,hv⟩
      rcases List.mem_append.mp hA with hA|hA
      · obtain ⟨w,_,rfl⟩ := List.mem_map.mp hA
        rw [hEdges] at hv
        exact Or.inl ((Finset.mem_singleton.mp hv).symm ▸ w.property)
      · by_cases he : keys = []
        · simp [extraClaims,he] at hA
        · have h : A = heavyClaim := by simpa [extraClaims,he] using hA
          subst A
          exact Or.inr (List.mem_toFinset.mp hv)
    · rintro (hv|hv)
      · let v' : sites parent root fixed := ⟨v,hv⟩
        exact ⟨lifted v',List.mem_append_left _ (List.mem_map_of_mem (by simp)),by simp [hEdges,v']⟩
      · have he : keys ≠ [] := fun h => List.not_mem_nil (h ▸ hv)
        exact ⟨heavyClaim,List.mem_append_right _ (by simp [extraClaims,he]),List.mem_toFinset.mpr hv⟩
  · intro A hA
    rcases List.mem_append.mp hA with hA|hA
    · obtain ⟨v,_,rfl⟩ := List.mem_map.mp hA
      exact ⟨(hFixed v).trans (by rw [hM]; omega),(hFixedIn v).trans hB⟩
    · by_cases he : keys = []
      · simp [extraClaims,he] at hA
      · have h : A = heavyClaim := by simpa [extraClaims,he] using hA
        subst A
        change |2*C+1+shifts.sum| ≤ M ∧ |2*C+1| ≤ M
        rw [abs_of_nonneg (by omega),abs_of_nonneg (by omega),hM]
        omega
  · intro a ha
    change a ∈ Q.apply.rows.map Prod.snd at ha
    rw [Q.values_append,List.mem_append] at ha
    rcases ha with h|h
    · exact (hOldRow _ h).trans hB
    · obtain ⟨hL,hU⟩ := hQRange _ h
      rw [abs_of_nonneg (by omega),hM]
      exact hU.le

end HarmoniousTrees.Compact.FixedRepair
