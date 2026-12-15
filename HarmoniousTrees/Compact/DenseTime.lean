module

public import HarmoniousTrees.Compact.DenseFront

@[expose] public section

/-! Each level has one slot for ordinary vertices and one for marks. The grouping counts are exact. -/

open Finset
open scoped BigOperators Classical ZMod

namespace HarmoniousTrees.CompactDense

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]
  {r : V} {M : ℕ} {L : TreeLayers T r M} {region marks : Finset V} {common : Bool}

def markTag (i : Fin (2*M)) := decide (i.val%2=1)

namespace TreeLayers

variable (L : TreeLayers T r M) (marks : Finset V)

def time (v : V) := 2*L.level v + if v ∈ marks then 1 else 0

theorem time_lt (v) : L.time marks v < 2*M := by
  have := L.bound v
  unfold time
  split <;> omega

def index (v : V) : Fin (2*M) := ⟨L.time marks v,L.time_lt marks v⟩

theorem tag (v) : markTag (L.index marks v) = true ↔ v ∈ marks := by
  rw [markTag,decide_eq_true_iff]
  by_cases hv : v ∈ marks <;> simp [index,time,hv] <;> omega

theorem time_strict {u v} (h : L.level u < L.level v) : L.time marks u < L.time marks v := by
  unfold time
  split_ifs <;> omega

theorem time_same {u v} (h : L.time marks u = L.time marks v) : L.level u = L.level v := by
  rcases lt_trichotomy (L.level u) (L.level v) with h'|h'|h'
  · exact ((L.time_strict marks h').ne h).elim
  · exact h'
  · exact ((L.time_strict marks h').ne h.symm).elim

end TreeLayers

namespace Front

variable (F : Front L region marks common)

def batch (i : ℕ) := F.waiting.filter (fun v => L.time marks v = i)
def group (i : Fin (2*M)) := F.eligible.filter (fun v => L.index marks v = i)
def demand (i : Fin (2*M)) := (F.group i).card

theorem group_sub (i) : F.group i ⊆ F.batch i := by
  intro v hv
  obtain ⟨ha,hb⟩ := mem_filter.mp hv
  exact mem_filter.mpr ⟨(mem_sdiff.mp ha).1,congrArg Fin.val hb⟩

theorem demand_sum : ∑ i, F.demand i = F.eligible.card := by
  simpa [demand,group] using sum_card_fiberwise_eq_card_filter F.eligible univ (L.index marks)

theorem batch_sum : ∑ i : Fin (2*M), (F.batch i).card = F.waiting.card := by
  have he (i : Fin (2*M)) :
      F.batch i = F.waiting.filter (fun v => L.index marks v = i) := by
    ext v
    simp only [batch,mem_filter,Fin.ext_iff,TreeLayers.index]
  simp_rw [he]
  simpa using sum_card_fiberwise_eq_card_filter F.waiting univ (L.index marks)

theorem tag_sum (a : Bool) : (∑ i, taggedDemand markTag F.demand a i) =
    (F.eligible.filter (fun v => markTag (L.index marks v) = a)).card := by
  let S := univ.filter (fun i : Fin (2*M) => markTag i = a)
  rw [show (∑ i, taggedDemand markTag F.demand a i) = ∑ i ∈ S, F.demand i by
    simp only [S,sum_filter,taggedDemand]]
  unfold demand group
  rw [sum_card_fiberwise_eq_card_filter]
  simp [S]

theorem marked_demand : (∑ i, taggedDemand markTag F.demand true i) ≤
    if common then 0 else marks.card := by
  rw [F.tag_sum]
  split
  · rename_i h
    rw [Nat.le_zero,card_eq_zero]
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    obtain ⟨he,ht⟩ := mem_filter.mp hv
    have hn := (mem_sdiff.mp he).2
    exact hn (mem_union_right _ (by rw [ite_eq_left h]; exact (L.tag _ _).mp ht))
  · exact card_le_card (fun v hv => (L.tag _ _).mp (mem_filter.mp hv).2)

theorem ordinary_demand : (∑ i, taggedDemand markTag F.demand false i) ≤
    (F.waiting \ marks).card := by
  rw [F.tag_sum]
  apply card_le_card
  intro v hv
  obtain ⟨he,ht⟩ := mem_filter.mp hv
  refine mem_sdiff.mpr ⟨(mem_sdiff.mp he).1,?_⟩
  intro hm
  rw [(L.tag _ _).mpr hm] at ht
  contradiction

theorem batch_tag {i : Fin (2*M)} {v} (hv : v ∈ F.batch i) :
    markTag i = true ↔ v ∈ marks := by
  have he : L.index marks v = i := Fin.ext (mem_filter.mp hv).2
  rw [← he,L.tag]

end Front

end

end HarmoniousTrees.CompactDense
