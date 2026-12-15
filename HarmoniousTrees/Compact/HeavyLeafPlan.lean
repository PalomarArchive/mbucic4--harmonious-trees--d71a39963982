module

public import HarmoniousTrees.Compact.OrdinaryLeafPacking
public import HarmoniousTrees.Compact.OrdinaryFixedLabelling
public import HarmoniousTrees.Compact.OrdinaryLightProfile

@[expose] public section

/-! Convert rank matching into the disjoint matched and unmatched heavy
leaves of the original tree, with their actual shifts. -/

namespace HarmoniousTrees.Compact

open GroupedRankPairs RankedAffine
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet]

structure HeavyLeafPlan (G : SimpleGraph V) (heavy : Finset V) (shift : V → ℤ) where
  unmatched : List V
  matched : List V
  magnitudes : List ℤ
  keys : (unmatched ++ matched).Nodup
  covers : ∀ v, v ∈ unmatched ++ matched ↔ ∃ u ∈ heavy, IsLeafAt G v u
  matchedShifts : matched.map shift = (magnitudes.map (fun a => [a,-a])).flatten
  positiveUnmatched : ∀ a ∈ unmatched.map shift, 0 < a
  magnitudeBound : ℤ
  magnitudesBounds : ∀ a ∈ magnitudes, 0 < a ∧ a ≤ magnitudeBound

theorem exists_heavy_leaf_plan {g : V} {child : G.edgeSet → V}
    {hubs fixed heavy : Finset V} (hG : G.IsAcyclic) (hg : g ∈ hubs)
    (hHubs : hubs ⊆ fixed) (hHeavy : heavy ⊆ fixed) (hNoHub : Disjoint heavy hubs)
    (hChild : ∀ e, child e ∈ e.val)
    (parent : V → V) (hParent : ∀ u v, IsLeafAt G v u → u ∈ heavy → parent v = u)
    (initial : RankedPartial g child hubs hubs ∅) :
    ∃ R : RankedPartial g child hubs fixed ∅,
      ∃ leaves : HeavyLeafPlan G heavy (R.label ∘ parent),
      (∀ v ∈ hubs, R.label v = initial.label v) ∧
      (∀ v ∈ fixed, v ∉ hubs → |R.label v| ≤ (ordinaryMagnitudeBound hubs.card 0*fixed.card : ℕ)) ∧
      leaves.magnitudeBound = (ordinaryMagnitudeBound hubs.card 0*fixed.card : ℕ) ∧
      ((leaves.unmatched.map (R.label ∘ parent)).sum:ℝ) ≤
        3*(ordinaryMagnitudeBound hubs.card 0:ℝ) * (removedHubLeaves G heavy).card := by
  classical
  let weight (u : V) := if u ∈ heavy then (directLeavesFinset G u).card else 0
  obtain ⟨r,K,R,mag,hKeep,hR,hMag,hRank,hOrder⟩ :=
    exists_ordinary_fixed_labelling hG hg hHubs hHeavy hChild initial weight (fun u hu => by simp [weight,hu])
  let I := Fintype.card {u : V // u ∉ hubs}
  let P := K.grouped
  let atRank (ℓ : ℕ) (h : ℓ ∈ Finset.Icc 1 I) := r.symm ⟨ℓ,h⟩
  let pool (ℓ : ℕ) : Finset V :=
    if h : ℓ ∈ Finset.Icc 1 I then
      if (atRank ℓ h).val ∈ heavy then directLeavesFinset G (atRank ℓ h).val else ∅
    else ∅
  have hPool (ℓ : ℕ) (h : ℓ ∈ Finset.Icc 1 I) :
      pool ℓ = if (atRank ℓ h).val ∈ heavy then directLeavesFinset G (atRank ℓ h).val else ∅ := by
    unfold pool
    rw [dite_eq_left h]
  have hWeight (w : {u : V // u ∉ hubs}) :
      (pool (r w).val).card = weight w.val := by
    rw [hPool _ (r w).property]
    by_cases hw : w.val ∈ heavy <;> simp [atRank,weight,hw]
  have hEmpty (ℓ : ℕ) (h : ℓ ∉ Finset.Icc 1 I) : pool ℓ = ∅ := by
    unfold pool
    rw [dite_eq_right h]
  have hDis (a b : ℕ) (hn : a ≠ b) : Disjoint (pool a) (pool b) := by
    by_cases ha : a ∈ Finset.Icc 1 I
    · by_cases hb : b ∈ Finset.Icc 1 I
      · rw [hPool a ha,hPool b hb]
        split_ifs <;> try simp
        exact directLeavesFinset_disjoint (fun h => hn (congrArg Subtype.val
          (r.symm.injective (Subtype.ext h))))
      · rw [hEmpty b hb]; simp
    · rw [hEmpty a ha]; simp
  let C := ordinaryMagnitudeBound hubs.card 0
  let atWeight (a : ℕ) := (pool (max a 1)).card
  have hRankWeight {a b : ℕ} (ha : a ∈ Finset.Icc 1 I) (hb : b ∈ Finset.Icc 1 I) (hab : a ≤ b) :
      (pool b).card ≤ (pool a).card := by
    have hA : r (atRank a ha) = ⟨a,ha⟩ := r.apply_symm_apply _
    have hB : r (atRank b hb) = ⟨b,hb⟩ := r.apply_symm_apply _
    have h := hOrder (atRank a ha) (atRank b hb) (hA.symm ▸ hB.symm ▸ hab)
    simpa only [hA,hB] using (hWeight (atRank b hb)).trans_le (h.trans_eq (hWeight (atRank a ha)).symm)
  have hMono : Antitone atWeight := by
    intro a b hab
    have hh : max a 1 ≤ max b 1 := max_le_max_right 1 hab
    by_cases hb : max b 1 ∈ Finset.Icc 1 I
    · exact hRankWeight (Finset.mem_Icc.mpr ⟨le_max_right _ _,hh.trans (Finset.mem_Icc.mp hb).2⟩) hb hh
    · simp [atWeight,hEmpty _ hb]
  have hSingle (a : ℕ) (ha : a ∈ K.exceptions) : pool a = ∅ := by
    by_cases hb : a ∈ Finset.Icc 1 I
    · have he : r (atRank a hb) = ⟨a,hb⟩ := r.apply_symm_apply _
      have hEx : (r (atRank a hb)).val ∈ K.exceptions := he.symm ▸ ha
      have hNo : (atRank a hb).val ∉ heavy := by
        rcases ((K.forcedSingles _).mp hEx).2 with h|h
        · exact fun _ => (atRank a hb).property (h.symm ▸ hg)
        · exact (Finset.mem_sdiff.mp h).2
      rw [hPool _ hb,if_neg hNo]
    · exact hEmpty _ hb
  have hFirst (q : P.pairs) : q.val.1 ∈ Finset.Icc 1 I := P.first_rank_mem q
  have hOwner (q : P.pairs) : P.owner (r (atRank q.val.1 (hFirst q))) = q := by
    apply (P.owner_eq_iff _ _).mpr
    exact Or.inl (by simp [atRank])
  let magnitude (a : ℕ) : ℤ :=
    if h : a ∈ Finset.Icc 1 I then
      if (atRank a h).val ∈ fixed then mag (P.owner ⟨a,h⟩) else 1
    else 1
  have hMagnitude (q : P.pairs) :
      1 ≤ magnitude q.val.1 ∧ magnitude q.val.1 ≤ (C*q.val.1 : ℕ) := by
    have hA : (1:ℤ) ≤ (C*q.val.1 : ℕ) := by
      have h := (Finset.mem_Icc.mp (hFirst q)).1
      have hC : 0 < C := by unfold C ordinaryMagnitudeBound; positivity
      exact_mod_cast Nat.mul_pos hC (by omega : 0 < q.val.1)
    unfold magnitude
    rw [dite_eq_left (hFirst q)]
    split_ifs with hh
    · have hOwn : P.owner ⟨q.val.1,hFirst q⟩ = q := (P.owner_eq_iff _ _).mpr (Or.inl rfl)
      rw [hOwn]
      exact hMag q ⟨atRank _ (hFirst q),hh,hOwner q⟩
    · exact ⟨le_rfl,hA⟩
  have hLeft (q : P.pairs) (v : V) (hv : v ∈ pool q.val.1) :
      (R.label ∘ parent) v = magnitude q.val.1 := by
    have h₁ := hFirst q
    let u := atRank q.val.1 h₁
    have hu : u.val ∈ heavy := by
      by_contra h
      simpa [hPool _ h₁,u,h] using hv
    have hf := hHeavy hu
    have hLeaf : IsLeafAt G v u.val := by
      rw [hPool _ h₁,if_pos hu] at hv
      exact mem_directLeavesFinset.mp hv
    have hs : P.sign (r u) = 1 := P.sign_first _ q (by simp [u,atRank])
    have hO : P.owner ⟨q.val.1,h₁⟩ = q := (P.owner_eq_iff _ _).mpr (Or.inl rfl)
    change R.label (parent v) = _
    rw [hParent _ _ hLeaf hu]
    change R.label u.val = _
    rw [hR u hf,hs,hOwner q,one_mul]
    unfold magnitude
    rw [dite_eq_left h₁,ite_eq_left hf,hO]
  have hRight (q : P.pairs) (v : V) (hv : v ∈ pool q.val.2) :
      (R.label ∘ parent) v = -magnitude q.val.1 := by
    have h₂ : q.val.2 ∈ Finset.Icc 1 I := by
      by_contra h
      simpa [hEmpty _ h] using hv
    let u := atRank q.val.2 h₂
    have hu : u.val ∈ heavy := by
      by_contra h
      simpa [hPool _ h₂,u,h] using hv
    have hf := hHeavy hu
    have hLeaf : IsLeafAt G v u.val := by
      rw [hPool _ h₂,if_pos hu] at hv
      exact mem_directLeavesFinset.mp hv
    have hI := P.rankBounds q.val q.property
    have h₁ := hFirst q
    have hPool₁ : 0 < (pool q.val.1).card :=
      (Finset.card_pos.mpr ⟨v,hv⟩).trans_le (hRankWeight h₁ h₂ hI.2.1.le)
    have hF₁ : (atRank q.val.1 h₁).val ∈ fixed := by
      by_contra hn
      have hh : (atRank q.val.1 h₁).val ∉ heavy := fun h => hn (hHeavy h)
      simpa [hPool _ h₁,hh] using hPool₁
    have hs : P.sign (r u) = -1 := P.sign_second _ q (by simp [u,atRank])
    have hO : P.owner (r u) = q := (P.owner_eq_iff _ _).mpr (Or.inr (by simp [u,atRank]))
    have hO₁ : P.owner ⟨q.val.1,h₁⟩ = q := (P.owner_eq_iff _ _).mpr (Or.inl rfl)
    change R.label (parent v) = _
    rw [hParent _ _ hLeaf hu]
    change R.label u.val = _
    rw [hR u hf,hs,hO,neg_mul,one_mul]
    unfold magnitude
    rw [dite_eq_left h₁,ite_eq_left hF₁,hO₁]
  have hAbs (v : V) (hv : v ∈ fixed) (hn : v ∉ hubs) : |R.label v| ≤ (C*fixed.card : ℕ) := by
    let u : {u : V // u ∉ hubs} := ⟨v,hn⟩
    let q := P.owner (r u)
    obtain ⟨hm₁,hm₂⟩ := hMag q ⟨u,hv,rfl⟩
    have hq := P.owner_contains (r u)
    have hp := (P.rankBounds q.val q.property).2.1
    have hBound : q.val.1 ≤ fixed.card := by
      have hh := hRank u hv
      change q.val.1 = (r u).val ∨ q.val.2 = (r u).val at hq
      omega
    change |R.label u.val| ≤ _
    rw [hR u hv,abs_mul,show |P.sign (r u)| = 1 by rcases P.sign_unit (r u) with h|h <;> simp [h],
      one_mul,abs_of_nonneg (by omega : 0 ≤ mag q)]
    exact hm₂.trans (by exact_mod_cast Nat.mul_le_mul_left C hBound)
  let shifts := P.unmatchedChildrenShifts (fun a => (pool a).card) (P.leafPack pool) magnitude
  obtain ⟨hShift,hMatch⟩ := P.packed_leaf_graph_shifts pool magnitude (R.label ∘ parent) hLeft hRight
  obtain ⟨hInv,hKeys⟩ := P.packed_leaf_inventory pool hEmpty hDis
  have hCover (v : V) : v ∈ P.unmatchedLeaves pool ++ P.matchedLeaves pool ↔
      ∃ u ∈ heavy, IsLeafAt G v u := by
    rw [hInv.mem_iff,List.mem_flatMap]
    constructor
    · rintro ⟨a,ha,hv⟩
      have hA := Finset.mem_toList.mp ha
      have hLeaf := Finset.mem_toList.mp hv
      rw [hPool _ hA] at hLeaf
      split_ifs at hLeaf with h
      · exact ⟨_,h,mem_directLeavesFinset.mp hLeaf⟩
      · exact (Finset.notMem_empty _ hLeaf).elim
    · rintro ⟨u,hu,hLeaf⟩
      have hNotHub := fun hh => Finset.disjoint_left.mp hNoHub hu hh
      let w : {u : V // u ∉ hubs} := ⟨u,hNotHub⟩
      have hRk := (r w).property
      refine ⟨(r w).val,Finset.mem_toList.mpr hRk,Finset.mem_toList.mpr ?_⟩
      rw [hPool _ hRk]
      simpa [atRank,w,hu] using mem_directLeavesFinset.mpr hLeaf
  have hPosShift : ∀ a ∈ shifts, 0 < a := by
    intro a ha
    obtain ⟨q,_,hq⟩ := List.mem_flatMap.mp ha
    have hP := P.rankBounds q.val q.property
    have hO : (pool q.val.2).card ≤ (pool q.val.1).card := by
      have hr := hMono hP.2.1.le
      simpa only [atWeight,max_eq_left hP.1,max_eq_left (hP.1.trans hP.2.1.le)] using hr
    exact (P.leafPack pool q).unmatchedShifts_pos hO
      (lt_of_lt_of_le Int.zero_lt_one (hMagnitude q).1) a hq
  have hBoundMatch : ∀ a ∈ P.matchedMagnitudes pool magnitude, 0 < a ∧ a ≤ (C*fixed.card : ℕ) := by
    intro a ha
    obtain ⟨q,_,hq⟩ := List.mem_flatMap.mp ha
    obtain ⟨hNon,hA⟩ := List.mem_replicate.mp hq
    have hPoolL : (P.leafPack pool q).packing.pairs.length ≤ (pool q.val.1).card := by
      have h := (P.leafPack pool q).packing.left_perm.length_eq
      simpa [leafPack] using (show (P.leafPack pool q).packing.pairs.length ≤ (P.leafPack pool q).left.length by
        simp only [List.length_append,List.length_map] at h
        omega)
    have h₁ := hFirst q
    have hU : (atRank q.val.1 h₁).val ∈ heavy := by
      by_contra! hn
      rw [hPool _ h₁,if_neg hn,Finset.card_empty] at hPoolL
      omega
    have hRk := hRank (atRank q.val.1 h₁) (hHeavy hU)
    have he : (r (atRank q.val.1 h₁)).val = q.val.1 := by simp [atRank]
    rw [he] at hRk
    subst a
    exact ⟨lt_of_lt_of_le Int.zero_lt_one (hMagnitude q).1,
      (hMagnitude q).2.trans (by exact_mod_cast Nat.mul_le_mul_left C hRk)⟩
  have hSums : ∑ rnk ∈ Finset.Ico 1 (I+1), (atWeight rnk : ℝ) ≤ (removedHubLeaves G heavy).card := by
    have hLists := hInv.length_eq
    have hPerm := (List.perm_ext_iff_of_nodup (hInv.nodup_iff.mp hKeys)
      (removedHubLeaves G heavy).nodup_toList).mpr (fun v => by
        rw [← hInv.mem_iff,hCover]
        simp [removedHubLeaves])
    have hLength := hPerm.length_eq
    rw [List.length_flatMap,Finset.length_toList] at hLength
    have hEq := Finset.sum_map_toList (Finset.Icc 1 I) (fun a => (pool a).card)
    simp only [Finset.length_toList] at hLength
    have hLo : Finset.Ico 1 (I+1) = Finset.Icc 1 I := by ext a; simp
    rw [hLo]
    have hWeights : ∑ rnk ∈ Finset.Icc 1 I, (atWeight rnk : ℝ) =
        (∑ rnk ∈ Finset.Icc 1 I, (pool rnk).card : ℕ) := by
      rw [Nat.cast_sum]
      exact Finset.sum_congr rfl (fun a ha => by rw [show atWeight a = (pool a).card from
        by simp [atWeight,max_eq_left (Finset.mem_Icc.mp ha).1]])
    rw [hWeights]
    exact_mod_cast ((hEq.symm.trans hLength).le)
  have hSum : (shifts.sum : ℝ) ≤ 3*(C:ℝ)*(removedHubLeaves G heavy).card := by
    have hEq := P.unmatchedChildrenShifts_sum (fun a => (pool a).card) (P.leafPack pool) magnitude
    have hR : (shifts.sum : ℝ) =
      ∑ q ∈ P.pairs, (magnitude q.1:ℝ)*((atWeight q.1:ℝ)-atWeight q.2) := by
      rw [hEq]
      push_cast
      exact Finset.sum_congr rfl (fun q hq => by
        have hq₁ := P.rankBounds q hq
        simp only [atWeight,max_eq_left hq₁.1,max_eq_left (hq₁.1.trans hq₁.2.1.le)])
    rw [hR]
    have hCap : ∀ q ∈ P.pairs, (magnitude q.1:ℝ) ≤ (C:ℝ)*q.1 := by
      intro q hq
      exact_mod_cast (hMagnitude ⟨q,hq⟩).2
    have hAnt : Antitone (fun a => (atWeight a:ℝ)) := by
      intro a b h
      change (atWeight b:ℝ) ≤ (atWeight a:ℝ)
      exact_mod_cast hMono h
    have hLast : (atWeight (I+1) : ℝ) = 0 := by
      have he : max (I+1) 1 = I+1 := by omega
      simp [atWeight,he,hEmpty (I+1) (by simp)]
    have hEx : ∀ a ∈ K.exceptions, (atWeight a : ℝ) = 0 := by
      intro a ha
      by_cases h : a = 0
      · subst a
        have hPair : (0,I+1) ∈ P.pairs := (P.source _).mpr (Or.inr ⟨ha,rfl⟩)
        have hR := (P.rankBounds _ hPair).1
        omega
      · have he : max a 1 = a := max_eq_left (Nat.pos_of_ne_zero h)
        change ((pool (max a 1)).card : ℝ) = 0
        rw [he,hSingle a ha,Finset.card_empty,Nat.cast_zero]
    have hBound := P.weighted_surplus_zero_exceptions (fun a => (atWeight a:ℝ)) (fun a => magnitude a)
      hAnt hLast hEx (show (0:ℝ) ≤ C by positivity) hCap
    have hBound' : (∑ q ∈ P.pairs, (magnitude q.1:ℝ)*((atWeight q.1:ℝ)-atWeight q.2)) ≤ 3*(C:ℝ)*∑ a ∈ Finset.Ico 1 (I+1), (atWeight a:ℝ) := by
      simpa only [Fintype.card_option,Fintype.card_fin,Nat.reduceAdd,Nat.cast_ofNat] using hBound
    exact hBound'.trans (mul_le_mul_of_nonneg_left hSums (by positivity))
  change (P.unmatchedLeaves pool).map (R.label ∘ parent) = shifts at hShift
  rw [← hShift] at hPosShift hSum
  exact ⟨R,⟨P.unmatchedLeaves pool,P.matchedLeaves pool,P.matchedMagnitudes pool magnitude,
    hKeys,hCover,hMatch,hPosShift,C*fixed.card,hBoundMatch⟩,hKeep,hAbs,rfl,hSum⟩

end HarmoniousTrees.Compact
