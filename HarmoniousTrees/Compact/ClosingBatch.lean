module

public import HarmoniousTrees.Compact.InstallHubRound
public import HarmoniousTrees.Compact.StageRunner

@[expose] public section

/-! Forget the numerical parameters of a closing round to recover its
fixed vertices, possible hub leaves, and restored boundary edges. -/

namespace HarmoniousTrees.Compact.PreparedClosing

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V}
  {base : PartialRows parent root} (pieces : Fin 3 → PreparedClosing base)

def batch (exposed : List V) (pool : Finset V) : StageBatch V :=
  ⟨exposed.toFinset ∪ (pieces 0).keys ∪ (pieces 1).keys ∪ (pieces 2).keys,
    pool,(pieces 0).restore ∪ (pieces 1).restore ∪ (pieces 2).restore⟩

def shape (exposed : List V) (pool : Finset V) : List (Finset V × Finset V) :=
  [(exposed.toFinset,∅),((pieces 0).keys,(pieces 0).restore),(pool,∅),
   ((pieces 1).keys,(pieces 1).restore),((pieces 2).keys,(pieces 2).restore)]

def shapeDisjoint (a b : Finset V × Finset V) : Prop :=
  Disjoint a.1 b.1 ∧ Disjoint a.2 b.2

open RootedChains

variable {path : List ℤ} {S : Finset ℤ} {A B : ℤ}
  (Q : IntegralClosing (fun i => (pieces i).group) path (fun i => (pieces i).negative) S A B)
  (cycles : List (ℤ × ℤ)) (exposed hubs : List V)

theorem roundPlan_shape :
    (Q.roundPlan pieces cycles exposed hubs).map (fun a => (a.keys,a.restore)) =
      shape pieces exposed hubs.toFinset := rfl

theorem roundPlan_graph_disjoint {pool : Finset V} (hIn : hubs.toFinset ⊆ pool)
    (hShape : (shape pieces exposed pool).Pairwise shapeDisjoint) :
    (Q.roundPlan pieces cycles exposed hubs).Pairwise
      (fun a b => Disjoint a.keys b.keys ∧ Disjoint a.restore b.restore) := by
  change (Q.roundPlan pieces cycles exposed hubs).Pairwise
    (fun a b => shapeDisjoint (a.keys,a.restore) (b.keys,b.restore))
  rw [← List.pairwise_map,roundPlan_shape]
  simp only [shape,List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,
    forall_eq,List.Pairwise.nil,and_true] at hShape ⊢
  obtain ⟨⟨h01,h0h,h02,h03⟩,⟨⟨h1h,h12,h13⟩,⟨⟨hh2,hh3⟩,hTail⟩⟩⟩ := hShape
  exact ⟨⟨h01,⟨Disjoint.mono_right hIn h0h.1,h0h.2⟩,h02,h03⟩,
    ⟨⟨⟨Disjoint.mono_right hIn h1h.1,h1h.2⟩,h12,h13⟩,
      ⟨⟨⟨Disjoint.mono_left hIn hh2.1,hh2.2⟩,⟨Disjoint.mono_left hIn hh3.1,hh3.2⟩⟩,hTail⟩⟩⟩

theorem batch_required_subset (pool : Finset V) :
    (batch pieces exposed pool).required ⊆ (RoundPiece.glue (Q.roundPlan pieces cycles exposed hubs)).keys := by
  change exposed.toFinset ∪ (pieces 0).keys ∪ (pieces 1).keys ∪ (pieces 2).keys ⊆
    exposed.toFinset ∪ ((pieces 0).keys ∪ (hubs.toFinset ∪
      ((pieces 1).keys ∪ ((pieces 2).keys ∪ ∅))))
  simp only [Finset.union_subset_iff,Finset.union_empty]
  exact ⟨⟨⟨Finset.subset_union_left,fun _ h => Finset.mem_union_right _ (Finset.mem_union_left _ h)⟩,
    fun _ h => Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mem_union_left _ h)))⟩,fun _ h => Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mem_union_right _ (Finset.mem_union_right _ h)))⟩

theorem batch_footprint_subset {pool : Finset V} (hIn : hubs.toFinset ⊆ pool) :
    (RoundPiece.glue (Q.roundPlan pieces cycles exposed hubs)).keys ⊆ (batch pieces exposed pool).footprint := by
  change exposed.toFinset ∪ ((pieces 0).keys ∪ (hubs.toFinset ∪
      ((pieces 1).keys ∪ ((pieces 2).keys ∪ ∅)))) ⊆
    exposed.toFinset ∪ (pieces 0).keys ∪ (pieces 1).keys ∪ (pieces 2).keys ∪ pool
  simp only [Finset.union_subset_iff,Finset.union_empty]
  exact ⟨fun _ h => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_left _ h))),fun _ h => Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_union_right _ h))),hIn.trans Finset.subset_union_right,
    fun _ h => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h)),
    fun _ h => Finset.mem_union_left _ (Finset.mem_union_right _ h)⟩

theorem batch_restore :
    (RoundPiece.glue (Q.roundPlan pieces cycles exposed hubs)).restore =
      (batch pieces exposed hubs.toFinset).restore := by
  change ∅ ∪ ((pieces 0).restore ∪ (∅ ∪ ((pieces 1).restore ∪ ((pieces 2).restore ∪ ∅)))) =
    (pieces 0).restore ∪ (pieces 1).restore ∪ (pieces 2).restore
  simp [Finset.union_assoc]

theorem piece_key_subset_glue {l : List (RoundPiece V)} {a : RoundPiece V} (ha : a ∈ l) :
    a.keys ⊆ (RoundPiece.glue l).keys := by
  induction l with
  | nil => exact (List.not_mem_nil ha).elim
  | cons b rest ih =>
    intro v hv
    rcases List.mem_cons.mp ha with rfl|ha
    · exact Finset.mem_union_left _ hv
    · exact Finset.mem_union_right _ (ih ha hv)

theorem piece_restore_subset_glue {l : List (RoundPiece V)} {a : RoundPiece V} (ha : a ∈ l) :
    a.restore ⊆ (RoundPiece.glue l).restore := by
  induction l with
  | nil => exact (List.not_mem_nil ha).elim
  | cons b rest ih =>
    intro v hv
    rcases List.mem_cons.mp ha with rfl|ha
    · exact Finset.mem_union_left _ hv
    · exact Finset.mem_union_right _ (ih ha hv)

theorem batch_piece_ready {P : PartialRows parent root} {pool : Finset V}
    (hReady : (batch pieces exposed pool).Ready P) (hIn : hubs.toFinset ⊆ pool)
    (a : RoundPiece V) (ha : a ∈ Q.roundPlan pieces cycles exposed hubs) :
    (∀ v ∈ a.keys, v ∉ P.used) ∧ a.restore ⊆ P.temporary := by
  refine ⟨fun v hv => hReady.1 v (batch_footprint_subset pieces Q cycles exposed hubs hIn
    (piece_key_subset_glue ha hv)),?_⟩
  intro v hv
  exact hReady.2 ((batch_restore pieces Q cycles exposed hubs) ▸ piece_restore_subset_glue ha hv)

theorem batch_plan_finished {P : PartialRows parent root} {pool : Finset V} (hIn : hubs.toFinset ⊆ pool)
    {C missing : ℤ} {reserved : Finset ℤ} {patch : P.Patch}
    (hRound : (RoundPiece.glue (Q.roundPlan pieces cycles exposed hubs)).Realization P reserved
      (fun a => |a| ≤ C) patch) (hB : patch.apply.Balanced missing) :
    (batch pieces exposed pool).Finished P C missing patch := by
  refine ⟨?_,?_,?_,hRound.no_temp,hB,hRound.bound⟩
  · rw [hRound.keys]
    exact batch_required_subset pieces Q cycles exposed hubs pool
  · rw [hRound.keys]
    exact batch_footprint_subset pieces Q cycles exposed hubs hIn
  · rw [hRound.restore,batch_restore pieces Q cycles exposed hubs]
    rfl

end HarmoniousTrees.Compact.PreparedClosing
