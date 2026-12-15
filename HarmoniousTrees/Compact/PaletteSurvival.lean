module

public import HarmoniousTrees.Compact.FlowSupport

@[expose] public section

/-! Bounding the probability that a raw path hits a deleted site. -/

namespace HarmoniousTrees.Compact

open List CycleTrades WalkCycles DenseExact

variable {G I : Type*}

def liveSite (rows columns : Finset G) : Sum G G → Prop
  | .inl x => x ∈ rows
  | .inr y => y ∈ columns

theorem isLiveEdge_iff_sites (rows columns : Finset G) (e : Edge I G) :
    isLiveEdge rows columns e ↔ liveSite rows columns e.source ∧ liveSite rows columns e.target := by
  cases e <;> simp [isLiveEdge, liveSite, Edge.source, Edge.target, and_comm]

theorem live_walk_iff_targets (rows columns : Finset G) (path : List (Edge I G))
    {start finish : Sum G G} (hTrace : Traces Edge.source Edge.target path start finish)
    (hStart : liveSite rows columns start) :
    (∀ e ∈ path, isLiveEdge rows columns e) ↔ ∀ e ∈ path, liveSite rows columns e.target := by
  constructor
  · intro h e he
    exact ((isLiveEdge_iff_sites rows columns e).mp (h e he)).2
  · induction path generalizing start with
    | nil => simp
    | cons e rest ih =>
      intro hTargets f hf
      obtain ⟨hFirst, hTail⟩ := hTrace
      have hSite := hTargets e (mem_cons_self ..)
      rcases mem_cons.mp hf with rfl | hRest
      · exact (isLiveEdge_iff_sites rows columns f).mpr ⟨hFirst ▸ hStart, hSite⟩
      · exact ih hTail hSite (fun g hg => hTargets g (mem_cons_of_mem _ hg)) f hRest

noncomputable def deadTargetCount (rows columns : Finset G) (path : List (Edge I G)) : ℝ := by
  classical
  exact (path.map fun e => if liveSite rows columns e.target then 0 else (1 : ℝ)).sum

theorem deadTargetCount_append (rows columns : Finset G) (left right : List (Edge I G)) :
    deadTargetCount rows columns (left ++ right) =
      deadTargetCount rows columns left + deadTargetCount rows columns right := by
  simp only [deadTargetCount, List.map_append, List.sum_append]

/-- The sum includes multiplicities, since a walk may return to a site. -/
theorem probability_dead_walk_le_expect {A : Type*} [Fintype A] (law : FiniteLaw A)
    (rows columns : Finset G) (path : A → List (Edge I G))
    (start : Sum G G) (finish : A → Sum G G) (hStart : liveSite rows columns start)
    (hTrace : ∀ p, Traces Edge.source Edge.target (path p) start (finish p)) :
    law.probability (fun p => ¬ ∀ e ∈ path p, isLiveEdge rows columns e) ≤
      law.expect (fun p => deadTargetCount rows columns (path p)) := by
  classical
  let failed (p : A) := ¬ ∀ e ∈ path p, isLiveEdge rows columns e
  let f (p : A) : ℝ := if failed p then 1 else 0
  have hProb : law.probability failed = law.expect f := by
    unfold FiniteLaw.probability FiniteLaw.expect
    apply Finset.sum_congr rfl
    intro p _
    by_cases h : failed p <;> simp [f, h]
  change law.probability failed ≤ _
  rw [hProb]
  apply law.expect_le
  intro p
  let score (e : Edge I G) : ℝ := if liveSite rows columns e.target then 0 else 1
  have hNonneg (l : List (Edge I G)) : 0 ≤ (l.map score).sum := by
    apply List.sum_nonneg
    intro y hy
    obtain ⟨g, _, rfl⟩ := List.mem_map.mp hy
    dsimp [score]
    split_ifs <;> norm_num
  by_cases h : failed p
  · have hTargets : ¬ ∀ e ∈ path p, liveSite rows columns e.target :=
      fun hall => h ((live_walk_iff_targets rows columns _ (hTrace p) hStart).mpr hall)
    push Not at hTargets
    obtain ⟨e, he, hDead⟩ := hTargets
    obtain ⟨before, after, hList⟩ := List.append_of_mem he
    change (if failed p then 1 else 0) ≤ ((path p).map score).sum
    rw [ite_eq_left h, hList, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    have heValue : score e = 1 := by simp [score, hDead]
    linarith [hNonneg before, hNonneg after]
  · change (if failed p then 1 else 0) ≤ ((path p).map score).sum
    rw [ite_eq_right h]
    exact hNonneg _

end HarmoniousTrees.Compact
