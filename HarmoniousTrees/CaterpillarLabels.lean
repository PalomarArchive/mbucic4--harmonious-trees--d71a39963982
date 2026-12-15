module

public import HarmoniousTrees.CaterpillarOrder

@[expose] public section

/-! Number each bipartition class in order of first appearance along the
spine and its leaf batches. The sums of the two ranks increase by one. -/

namespace HarmoniousTrees.CaterpillarOrder

variable {V : Type*}

private def total (quota : Bool → ℕ) : ℕ := quota false + quota true

private def rankSum (tag : V → Bool × ℕ) (e : V × V) : ℕ :=
  (tag e.1).2 + (tag e.2).2

private structure Ranked (used : Set V) (edges : Set (V × V)) (cursor : V) where
  quota : Bool → ℕ
  tag : V → Bool × ℕ
  cursor_mem : cursor ∈ used
  cursor_last : (tag cursor).2 + 1 = quota (tag cursor).1
  tag_injective : Set.InjOn tag used
  tag_bound : ∀ w ∈ used, (tag w).2 < quota (tag w).1
  tag_cover : ∀ b i, i < quota b → ∃ w ∈ used, tag w = (b, i)
  edge_ends : ∀ e ∈ edges, e.1 ∈ used ∧ e.2 ∈ used
  edge_opposite : ∀ e ∈ edges, (tag e.1).1 ≠ (tag e.2).1
  edge_bound : ∀ e ∈ edges, rankSum tag e + 1 < total quota
  edge_injective : Set.InjOn (rankSum tag) edges

private def Ranked.start (x : V) : Ranked {x} ∅ x where
  quota := fun b => if b then 0 else 1
  tag := fun _ => (false, 0)
  cursor_mem := rfl
  cursor_last := rfl
  tag_injective := by
    intro a ha b hb _
    exact ha.trans hb.symm
  tag_bound := fun _ _ => by decide
  tag_cover := by
    intro b i hi
    cases b
    · have hz : i = 0 := by simpa using hi
      exact ⟨x, rfl, by simp [hz]⟩
    · simp at hi
  edge_ends := fun _ h => h.elim
  edge_opposite := fun _ h => h.elim
  edge_bound := fun _ h => h.elim
  edge_injective := fun _ h => h.elim

private theorem Ranked.extend {used : Set V} {edges : Set (V × V)} {x y : V}
    (old : Ranked used edges x) (hy : y ∉ used) (advance : Bool) :
    Nonempty (Ranked (insert y used) (insert (x, y) edges) (if advance then y else x)) := by
  classical
  let b := !(old.tag x).1
  let quota (c : Bool) := old.quota c + if c = b then 1 else 0
  let tag := Function.update old.tag y (b, old.quota b)
  have hx : x ∈ used := old.cursor_mem
  have hTag (w : V) (hw : w ∈ used) : tag w = old.tag w := by
    have hne : w ≠ y := fun he => hy (he ▸ hw)
    exact Function.update_of_ne hne _ _
  have hNew : tag y = (b, old.quota b) := Function.update_self _ _ _
  have hOpp : (old.tag x).1 ≠ b := by simp [b]
  have hQuota (c : Bool) : old.quota c ≤ quota c := by
    change old.quota c ≤ old.quota c + _
    omega
  have hTotal : total quota = total old.quota + 1 := by
    cases hb : b <;> simp [total, quota, hb] <;> omega
  have hNewSum : rankSum tag (x, y) + 1 = total old.quota := by
    unfold rankSum
    rw [hTag x hx, hNew]
    have hCursor := old.cursor_last
    cases hb : (old.tag x).1 <;> simp [total, b, hb] at hCursor ⊢ <;> omega
  have hOldSum (e : V × V) (he : e ∈ edges) : rankSum tag e = rankSum old.tag e := by
    rw [rankSum, hTag _ (old.edge_ends e he).1, hTag _ (old.edge_ends e he).2]
    rfl
  have hFreshRank (w : V) (hw : w ∈ used) : tag y ≠ tag w := by
    rw [hNew, hTag w hw]
    intro he
    have hc := congrArg Prod.fst he
    have hi := congrArg Prod.snd he
    have hBound := old.tag_bound w hw
    change b = (old.tag w).1 at hc
    change old.quota b = (old.tag w).2 at hi
    rw [← hc, ← hi] at hBound
    exact (lt_irrefl _ hBound)
  refine ⟨{
    quota := quota
    tag := tag
    cursor_mem := ?_
    cursor_last := ?_
    tag_injective := ?_
    tag_bound := ?_
    tag_cover := ?_
    edge_ends := ?_
    edge_opposite := ?_
    edge_bound := ?_
    edge_injective := ?_ }⟩
  · cases advance
    · exact Or.inr hx
    · exact Or.inl rfl
  · cases advance
    · change (tag x).2 + 1 = quota (tag x).1
      rw [hTag x hx, old.cursor_last]
      simp [quota, hOpp]
    · change (tag y).2 + 1 = quota (tag y).1
      rw [hNew]
      simp [quota]
  · rintro a (rfl | ha) c (rfl | hc) h
    · rfl
    · exact (hFreshRank c hc h).elim
    · exact (hFreshRank a ha h.symm).elim
    · exact old.tag_injective ha hc (by simpa [hTag _ ha, hTag _ hc] using h)
  · rintro w (rfl | hw)
    · rw [hNew]
      simp [quota]
    · rw [hTag w hw]
      exact (old.tag_bound w hw).trans_le (hQuota _)
  · intro c i hi
    by_cases hSmall : i < old.quota c
    · obtain ⟨w, hw, he⟩ := old.tag_cover c i hSmall
      exact ⟨w, Or.inr hw, (hTag _ hw).trans he⟩
    · by_cases hcb : c = b
      · subst c
        have he : i = old.quota b := by
          simp [quota] at hi
          omega
        exact ⟨y, Or.inl rfl, hNew.trans (by rw [he])⟩
      · exact (hSmall (by simpa [quota, hcb] using hi)).elim
  · rintro e (rfl | he)
    · exact ⟨Or.inr hx, Or.inl rfl⟩
    · exact ⟨Or.inr (old.edge_ends e he).1, Or.inr (old.edge_ends e he).2⟩
  · rintro e (rfl | he)
    · change (tag x).1 ≠ (tag y).1
      rw [hTag x hx, hNew]
      exact hOpp
    · rw [hTag _ (old.edge_ends e he).1, hTag _ (old.edge_ends e he).2]
      exact old.edge_opposite e he
  · rintro e (rfl | he)
    · rw [hNewSum, hTotal]
      exact Nat.lt_succ_self _
    · rw [hOldSum _ he, hTotal]
      exact (old.edge_bound _ he).trans (Nat.lt_succ_self _)
  · rintro e (rfl | he) f (rfl | hf) h
    · rfl
    · have hOld := old.edge_bound f hf
      rw [hOldSum _ hf] at h
      omega
    · have hOld := old.edge_bound e he
      rw [hOldSum _ he] at h
      omega
    · exact old.edge_injective he hf (by simpa [hOldSum _ he, hOldSum _ hf] using h)

private theorem existsRanked {used : Set V} {edges : Set (V × V)} {x : V}
    (order : CaterpillarOrder V used edges x) : Nonempty (Ranked used edges x) := by
  induction order with
  | start w => exact ⟨Ranked.start w⟩
  | leaf fresh _ ih =>
    obtain ⟨r⟩ := ih
    exact r.extend fresh false
  | advance fresh _ ih =>
    obtain ⟨r⟩ := ih
    exact r.extend fresh true

private def flatten (quota : Bool → ℕ) (row : Bool × ℕ) : ℕ :=
  if row.1 then quota false + row.2 else row.2

private theorem flatten_lt {quota : Bool → ℕ} {row : Bool × ℕ} (h : row.2 < quota row.1) :
    flatten quota row < total quota := by
  obtain ⟨b, i⟩ := row
  cases b <;> simp [flatten, total] at h ⊢ <;> omega

private theorem flatten_inj {quota : Bool → ℕ} {row col : Bool × ℕ}
    (hr : row.2 < quota row.1) (hc : col.2 < quota col.1)
    (he : flatten quota row = flatten quota col) : row = col := by
  obtain ⟨b, i⟩ := row
  obtain ⟨c, j⟩ := col
  cases b <;> cases c <;> simp [flatten] at hr hc he ⊢ <;> omega

private theorem finEquiv_eq_natCast (n : ℕ) [NeZero n] (i : Fin n) :
    ZMod.finEquiv n i = (i.val : ZMod n) := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    apply Fin.ext
    exact (ZMod.val_natCast_of_lt i.isLt).symm

/-- Every caterpillar order covering the graph yields a rainbow bijection. -/
theorem rainbow_of_order [Finite V] {G : SimpleGraph V} {edges : Set (V × V)} {x : V}
    (order : CaterpillarOrder V Set.univ edges x)
    (hGraph : ∀ e ∈ G.edgeSet, ∃ uv ∈ edges, s(uv.1, uv.2) = e) :
    ∃ label : V → ZMod (Nat.card V), IsRainbowBijection G label := by
  obtain ⟨r⟩ := existsRanked order
  let n := total r.quota
  let index (w : V) : Fin n := ⟨flatten r.quota (r.tag w), flatten_lt (r.tag_bound w trivial)⟩
  have hIndex : Function.Bijective index := by
    constructor
    · intro a b hab
      apply r.tag_injective (Set.mem_univ a) (Set.mem_univ b)
      exact flatten_inj (r.tag_bound a trivial) (r.tag_bound b trivial) (congrArg Fin.val hab)
    · intro i
      by_cases hi : i.val < r.quota false
      · obtain ⟨w, _, hw⟩ := r.tag_cover false i.val hi
        exact ⟨w, Fin.ext (by change flatten r.quota (r.tag w) = _; simp [flatten, hw])⟩
      · have hUpper := i.isLt
        unfold n total at hUpper
        obtain ⟨w, _, hw⟩ := r.tag_cover true (i.val - r.quota false) (by omega)
        refine ⟨w, Fin.ext ?_⟩
        change flatten r.quota (r.tag w) = _
        simp [flatten, hw, Nat.add_sub_of_le (Nat.le_of_not_gt hi)]
  have hCard : Nat.card V = n := (Nat.card_congr (Equiv.ofBijective index hIndex)).trans (Nat.card_fin n)
  have hn : 0 < n := (index x).isLt |> (Nat.zero_le _).trans_lt
  have hNz : NeZero n := ⟨Nat.ne_of_gt hn⟩
  let values : V → ZMod n := ZMod.finEquiv n ∘ index
  have hVal (w : V) : values w = (flatten r.quota (r.tag w) : ZMod n) :=
    finEquiv_eq_natCast n (index w)
  have hSum (e : V × V) (he : e ∈ edges) :
      edgeSum values s(e.1, e.2) = (r.quota false : ZMod n) + (rankSum r.tag e : ZMod n) := by
    rw [edgeSum_mk, hVal, hVal]
    have hOpp := r.edge_opposite e he
    have hNat : flatten r.quota (r.tag e.1) + flatten r.quota (r.tag e.2) =
        r.quota false + rankSum r.tag e := by
      cases h₁ : (r.tag e.1).1 <;> cases h₂ : (r.tag e.2).1 <;>
        simp [h₁, h₂, flatten, rankSum] at hOpp ⊢ <;> omega
    simpa only [Nat.cast_add] using congrArg (fun a : ℕ => (a : ZMod n)) hNat
  have hDistinct : HasDistinctEdgeSums G values := by
    intro e he f hf h
    obtain ⟨a, ha, rfl⟩ := hGraph e he
    obtain ⟨b, hb, rfl⟩ := hGraph f hf
    rw [hSum a ha, hSum b hb] at h
    have hm := (ZMod.natCast_eq_natCast_iff' _ _ n).mp (add_left_cancel h)
    have hA : rankSum r.tag a < n := by have := r.edge_bound a ha; omega
    have hB : rankSum r.tag b < n := by have := r.edge_bound b hb; omega
    rw [Nat.mod_eq_of_lt hA, Nat.mod_eq_of_lt hB] at hm
    exact congrArg (fun e : V × V => s(e.1, e.2)) (r.edge_injective ha hb hm)
  rw [hCard]
  exact ⟨values, (ZMod.finEquiv n).bijective.comp hIndex, hDistinct⟩

end HarmoniousTrees.CaterpillarOrder
