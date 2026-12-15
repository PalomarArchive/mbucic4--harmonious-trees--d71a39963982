module

public import HarmoniousTrees.TradeWalk
public import HarmoniousTrees.WalkCycles

@[expose] public section

namespace HarmoniousTrees.CycleTrades

open TradeWalk WalkCycles

variable {ι G : Type*}

/-- An alternating edge retains the direction and the original shift type. -/
inductive Edge (ι G : Type*)
  | positive (type : ι) (row column : G)
  | negative (type : ι) (row column : G)

def Edge.source : Edge ι G → Sum G G
  | .positive _ row _ => .inl row
  | .negative _ _ column => .inr column

def Edge.target : Edge ι G → Sum G G
  | .positive _ _ column => .inr column
  | .negative _ row _ => .inl row

def Edge.valid [AddGroup G] (a : ι → G) : Edge ι G → Prop
  | .positive i row column | .negative i row column => row + a i = column

def Edge.positiveType : Edge ι G → Option ι
  | .positive i _ _ => some i
  | .negative .. => none

def Edge.negativeType : Edge ι G → Option ι
  | .positive .. => none
  | .negative i _ _ => some i

def arcs (step : Step ι G) : List (Edge ι G) :=
  [.positive step.positive step.row step.column, .negative step.negative step.nextRow step.column]

theorem legalPathTraces [AddGroup G] {a : ι → G} {walk : List (Step ι G)} {start finish : G}
    (h : LegalPath a start walk finish) :
    Traces Edge.source Edge.target (walk.flatMap arcs) (.inl start) (.inl finish) := by
  induction h with
  | nil => rfl
  | cons _ _ _ ih => exact ⟨rfl, rfl, ih⟩

theorem legalPathArcsValid [AddGroup G] {a : ι → G} {walk : List (Step ι G)} {start finish : G}
    (h : LegalPath a start walk finish) : ∀ edge ∈ walk.flatMap arcs, edge.valid a := by
  induction h with
  | nil => simp
  | cons hPositive hNegative _ ih =>
    intro edge he
    simp only [List.flatMap_cons, List.mem_append, arcs, List.mem_cons, List.not_mem_nil,
      or_false] at he
    rcases he with (rfl | rfl) | he
    · exact hPositive
    · exact hNegative
    · exact ih edge he

private theorem traceEndpoints {E V : Type*} (source target : E → V)
    {path : List E} {start finish : V} (h : Traces source target path start finish) :
    path.map source ++ [finish] = start :: path.map target := by
  induction path generalizing start with
  | nil =>
    change start = finish at h
    simp [h]
  | cons first rest ih =>
    change start = source first ∧ Traces source target rest (target first) finish at h
    simp only [List.map_cons, List.cons_append, h.1]
    rw [ih h.2]

private theorem traceClosedEndpoints {E V : Type*} (source target : E → V)
    {path : List E} {root : V} (h : Traces source target path root root) :
    (path.map source).Perm (path.map target) := by
  apply List.Perm.cons_inv (a := root)
  have hp : ([root] ++ path.map source).Perm (path.map source ++ [root]) :=
    List.perm_append_comm
  simpa only [List.singleton_append, traceEndpoints source target h] using hp

def positiveRows (l : List (Edge ι G)) : List G := (l.map Edge.source).filterMap Sum.getLeft?
def negativeRows (l : List (Edge ι G)) : List G := (l.map Edge.target).filterMap Sum.getLeft?
def positiveColumns (l : List (Edge ι G)) : List G := (l.map Edge.target).filterMap Sum.getRight?
def negativeColumns (l : List (Edge ι G)) : List G := (l.map Edge.source).filterMap Sum.getRight?

/-- Both signs of the cycle give matchings, and their vertex sets agree.
The four lists enumerate the row or column endpoints of the indicated sign. -/
structure MatchingTrade (l : List (Edge ι G)) : Prop where
  positiveRows_nodup : (positiveRows l).Nodup
  positiveColumns_nodup : (positiveColumns l).Nodup
  negativeRows_nodup : (negativeRows l).Nodup
  negativeColumns_nodup : (negativeColumns l).Nodup
  sameRows : (positiveRows l).Perm (negativeRows l)
  sameColumns : (positiveColumns l).Perm (negativeColumns l)

theorem simpleClosedCycleIsTrade {cycle : List (Edge ι G)} {root : Sum G G}
    (h : Traces Edge.source Edge.target cycle root root) (hs : (cycle.map Edge.source).Nodup) :
    MatchingTrade cycle := by
  have hp := traceClosedEndpoints Edge.source Edge.target h
  have ht := hp.nodup_iff.1 hs
  have hLeft {u v : Sum G G} {x : G} :
      x ∈ u.getLeft? → x ∈ v.getLeft? → u = v := by
    cases u <;> cases v <;> simp_all
  have hRight {u v : Sum G G} {x : G} :
      x ∈ u.getRight? → x ∈ v.getRight? → u = v := by
    cases u <;> cases v <;> simp_all
  exact ⟨hs.filterMap (fun _ _ _ => hLeft), ht.filterMap (fun _ _ _ => hRight),
    ht.filterMap (fun _ _ _ => hLeft), hs.filterMap (fun _ _ _ => hRight),
    hp.filterMap Sum.getLeft?, hp.symm.filterMap Sum.getRight?⟩

/-- Split the initial closed alternating walk into trades, preserving all
signed edge occurrences, including their shift types. -/
theorem tradesOfLegalClosedWalk [AddGroup G] {a : ι → G} {walk : List (Step ι G)} {start : G}
    (h : LegalPath a start walk start) :
    ∃ trades : List (List (Edge ι G)), trades.flatten.Perm (walk.flatMap arcs) ∧
      ∀ trade ∈ trades, trade ≠ [] ∧ (trade.map Edge.source).Nodup ∧
        (∃ root, Traces Edge.source Edge.target trade root root) ∧
        MatchingTrade trade ∧ ∀ edge ∈ trade, edge.valid a := by
  obtain ⟨trades, hPerm, hTrades⟩ :=
    decomposeClosedWalk Edge.source Edge.target (walk.flatMap arcs) (.inl start) (legalPathTraces h)
  refine ⟨trades, hPerm, ?_⟩
  intro trade ht
  obtain ⟨hNonempty, hNodup, root, hTrace⟩ := hTrades trade ht
  refine ⟨hNonempty, hNodup, ⟨root, hTrace⟩, simpleClosedCycleIsTrade hTrace hNodup, ?_⟩
  intro edge he
  exact legalPathArcsValid h edge (hPerm.mem_iff.1 (List.mem_flatten.2 ⟨trade, ht, he⟩))

private theorem positiveArcTypes (walk : List (Step ι G)) :
    (walk.flatMap arcs).filterMap Edge.positiveType = walk.map Step.positive := by
  induction walk with
  | nil => rfl
  | cons step rest ih =>
    simp only [List.flatMap_cons, arcs, List.cons_append, List.nil_append, List.filterMap_cons,
      Edge.positiveType, List.map_cons, ih]

private theorem negativeArcTypes (walk : List (Step ι G)) :
    (walk.flatMap arcs).filterMap Edge.negativeType = walk.map Step.negative := by
  induction walk with
  | nil => rfl
  | cons step rest ih =>
    simp only [List.flatMap_cons, arcs, List.cons_append, List.nil_append, List.filterMap_cons,
      Edge.negativeType, List.map_cons, ih]

/-- Realize a vector of zero total and displacement as cycle switches, with
the smallest possible total number of occurrences of each shift type. -/
theorem tradesRealizeBalancedVector [Fintype ι] [DecidableEq ι] {n : ℕ} (a : ι → ZMod n)
    (d : ι → ℤ) (hTotal : ∑ i, d i = 0) (hDisplacement : ∑ i, (d i : ZMod n) * a i = 0) :
    ∃ trades : List (List (Edge ι (ZMod n))),
      (∀ trade ∈ trades, trade ≠ [] ∧ (trade.map Edge.source).Nodup ∧
        (∃ root, Traces Edge.source Edge.target trade root root) ∧
        MatchingTrade trade ∧ ∀ edge ∈ trade, edge.valid a) ∧
      let pos := trades.flatten.filterMap Edge.positiveType
      let neg := trades.flatten.filterMap Edge.negativeType
      ∀ i, (pos.count i : ℤ) - (neg.count i : ℤ) = d i ∧
        pos.count i + neg.count i = (d i).natAbs := by
  obtain ⟨pairs, hChange, hLoad⟩ := pairsOfZeroTotal d hTotal
  have hPairs : ∑ i, (change pairs i : ZMod n) * a i = 0 := by
    simpa only [hChange] using hDisplacement
  obtain ⟨walk, hWalk, hTypes⟩ := closedWalkOfZeroDisplacement a 0 pairs hPairs
  obtain ⟨trades, hPerm, hTrade⟩ := tradesOfLegalClosedWalk hWalk
  refine ⟨trades, hTrade, ?_⟩
  dsimp only
  intro i
  have hPosWalk : walk.map Step.positive = pairs.map Prod.fst := by
    simpa only [List.map_map, Function.comp_def] using congrArg (List.map Prod.fst) hTypes
  have hNegWalk : walk.map Step.negative = pairs.map Prod.snd := by
    simpa only [List.map_map, Function.comp_def] using congrArg (List.map Prod.snd) hTypes
  have hPos := (hPerm.filterMap Edge.positiveType).count_eq i
  have hNeg := (hPerm.filterMap Edge.negativeType).count_eq i
  rw [positiveArcTypes, hPosWalk] at hPos
  rw [negativeArcTypes, hNegWalk] at hNeg
  rw [hPos, hNeg]
  exact ⟨hChange i, hLoad i⟩

theorem minLoad (positive negative : ℕ) (d : ℤ)
    (h : (positive : ℤ) - (negative : ℤ) = d) :
    d.natAbs ≤ positive + negative := by omega

private theorem partitionRows (edges : List (Edge ι G)) :
    (positiveRows edges).length + (negativeRows edges).length = edges.length := by
  induction edges with
  | nil => rfl
  | cons edge rest ih =>
    cases edge <;>
      simp only [positiveRows, negativeRows, List.map_cons, List.filterMap_cons, Edge.source,
        Edge.target, Sum.getLeft?, List.length_cons] at ih ⊢ <;> omega

private theorem returnUsesBothSigns [AddGroup G] {a : ι → G} (ha : Function.Injective a)
    (e f : Edge ι G) (root : Sum G G) (h : Traces Edge.source Edge.target [e, f] root root)
    (he : e.valid a) (hf : f.valid a) :
    ∃ i, i ∈ ([e, f].filterMap Edge.positiveType) ∧
      i ∈ ([e, f].filterMap Edge.negativeType) := by
  change root = e.source ∧ e.target = f.source ∧ f.target = root at h
  have hMid := h.2.1
  have hEnd := h.2.2.trans h.1
  cases e with
  | positive i row column =>
    cases f with
    | positive => cases hMid
    | negative j row' column' =>
      have hRow : row' = row := Sum.inl.inj hEnd
      have hColumn : column = column' := Sum.inr.inj hMid
      subst row'
      subst column'
      have hType : i = j := ha (add_left_cancel (Eq.trans he (Eq.symm hf)))
      subst j
      exact ⟨i, by simp [Edge.positiveType], by simp [Edge.negativeType]⟩
  | negative i row column =>
    cases f with
    | negative => cases hMid
    | positive j row' column' =>
      have hRow : row = row' := Sum.inl.inj hMid
      have hColumn : column' = column := Sum.inr.inj hEnd
      subst row'
      subst column'
      have hType : i = j := ha (add_left_cancel (Eq.trans he (Eq.symm hf)))
      subst j
      exact ⟨i, by simp [Edge.positiveType], by simp [Edge.negativeType]⟩

/-- For distinct shifts, the minimal-load decomposition has no two-edge
returns. Each trade is a simple bipartite cycle of length at least four. -/
theorem tradesRealizeDistinctShifts [Fintype ι] [DecidableEq ι] {n : ℕ} (a : ι → ZMod n)
    (ha : Function.Injective a) (d : ι → ℤ) (hTotal : ∑ i, d i = 0)
    (hDisplacement : ∑ i, (d i : ZMod n) * a i = 0) :
    ∃ trades : List (List (Edge ι (ZMod n))),
      (∀ trade ∈ trades, 4 ≤ trade.length ∧ (trade.map Edge.source).Nodup ∧
        (∃ root, Traces Edge.source Edge.target trade root root) ∧
        MatchingTrade trade ∧ ∀ edge ∈ trade, edge.valid a) ∧
      let pos := trades.flatten.filterMap Edge.positiveType
      let neg := trades.flatten.filterMap Edge.negativeType
      ∀ i, (pos.count i : ℤ) - (neg.count i : ℤ) = d i ∧
        pos.count i + neg.count i = (d i).natAbs := by
  obtain ⟨trades, hTrades, hCounts⟩ := tradesRealizeBalancedVector a d hTotal hDisplacement
  refine ⟨trades, ?_, hCounts⟩
  intro trade ht
  obtain ⟨hNonempty, hNodup, ⟨root, hTrace⟩, hMatch, hValid⟩ := hTrades trade ht
  have hPositiveLength : 0 < trade.length := List.length_pos_iff.2 hNonempty
  have hRows := partitionRows trade
  have hRowsAgree := hMatch.sameRows.length_eq
  refine ⟨?_, hNodup, ⟨root, hTrace⟩, hMatch, hValid⟩
  by_contra! hShort
  have hTwo : trade.length = 2 := by omega
  obtain ⟨e, f, rfl⟩ := List.length_eq_two.1 hTwo
  obtain ⟨i, hPos, hNeg⟩ :=
    returnUsesBothSigns ha e f root hTrace (hValid _ (by simp)) (hValid _ (by simp))
  have hsub (type : Edge ι (ZMod n) → Option ι) (hi : i ∈ [e, f].filterMap type) :
      i ∈ trades.flatten.filterMap type := by
    obtain ⟨edge, he, hEdge⟩ := List.mem_filterMap.1 hi
    exact List.mem_filterMap.2 ⟨edge, List.mem_flatten.2 ⟨[e, f], ht, he⟩, hEdge⟩
  have hPosCount := List.count_pos_iff.2 (hsub Edge.positiveType hPos)
  have hNegCount := List.count_pos_iff.2 (hsub Edge.negativeType hNeg)
  have ⟨hDifference, hLoad⟩ := hCounts i
  omega

private theorem length_eq_sum_counts [Fintype ι] [DecidableEq ι] (types : List ι) :
    types.length = ∑ i, types.count i := by
  classical
  induction types with
  | nil => simp
  | cons t ts ih =>
    simp only [List.length_cons, List.count_cons, beq_iff_eq, Finset.sum_add_distrib]
    rw [← ih]
    simp

private theorem signed_type_lengths (edges : List (Edge ι G)) :
    (edges.filterMap Edge.positiveType).length + (edges.filterMap Edge.negativeType).length =
      edges.length := by
  induction edges with
  | nil => rfl
  | cons e edges ih =>
    cases e <;> simp only [List.filterMap_cons, Edge.positiveType, Edge.negativeType, List.length_cons]
    all_goals omega

/-- A balanced vector admits a collection of simple trades whose total
length is exactly its integer one-norm. In particular every individual
trade has length at most that norm. -/
theorem trades_realize_with_length [Fintype ι] [DecidableEq ι] {n : ℕ}
    (a : ι → ZMod n) (ha : Function.Injective a) (d : ι → ℤ)
    (hTotal : ∑ i, d i = 0) (hDisplacement : ∑ i, (d i : ZMod n) * a i = 0) :
    ∃ trades : List (List (Edge ι (ZMod n))),
      (∀ trade ∈ trades, 4 ≤ trade.length ∧ trade.length ≤ ∑ i, (d i).natAbs ∧
        (trade.map Edge.source).Nodup ∧
        (∃ root, Traces Edge.source Edge.target trade root root) ∧
        MatchingTrade trade ∧ ∀ edge ∈ trade, edge.valid a) ∧
      trades.flatten.length = (∑ i, (d i).natAbs) ∧
      ∀ i, (((trades.flatten.filterMap Edge.positiveType).count i : ℕ) : ℤ) -
        (((trades.flatten.filterMap Edge.negativeType).count i : ℕ) : ℤ) = d i ∧
        (trades.flatten.filterMap Edge.positiveType).count i +
          (trades.flatten.filterMap Edge.negativeType).count i = (d i).natAbs := by
  obtain ⟨trades, hTrades, hCounts⟩ := tradesRealizeDistinctShifts a ha d hTotal hDisplacement
  have hLength : trades.flatten.length = (∑ i, (d i).natAbs) := calc
    _ = (trades.flatten.filterMap Edge.positiveType).length +
        (trades.flatten.filterMap Edge.negativeType).length := (signed_type_lengths _).symm
    _ = _ := by
      rw [length_eq_sum_counts, length_eq_sum_counts, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => (hCounts i).2)
  refine ⟨trades, fun trade ht => ?_, hLength, hCounts⟩
  obtain ⟨h₄, hCycle⟩ := hTrades trade ht
  exact ⟨h₄, hLength ▸ (List.sublist_flatten_of_mem ht).length_le, hCycle⟩

end HarmoniousTrees.CycleTrades
