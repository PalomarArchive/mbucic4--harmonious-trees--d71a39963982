module

public import HarmoniousTrees.Compact.PathConditioning
public import HarmoniousTrees.Compact.FlowSupport

@[expose] public section

/-! Joining two raw palette walks while retaining their expected load bounds. -/

namespace HarmoniousTrees.Compact

open Finset CycleTrades WalkCycles DenseExact

variable {G I : Type*}

def reverseEdge : Edge I G → Edge I G
  | .positive i x y => .negative i x y
  | .negative i x y => .positive i x y

def reverseWalk (path : List (Edge I G)) : List (Edge I G) := path.reverse.map reverseEdge

@[simp] theorem reverseEdge_source (e : Edge I G) : (reverseEdge e).source = e.target := by
  cases e <;> rfl

@[simp] theorem reverseEdge_target (e : Edge I G) : (reverseEdge e).target = e.source := by
  cases e <;> rfl

theorem reverseWalk_traces (path : List (Edge I G)) {start finish : Sum G G}
    (hPath : Traces Edge.source Edge.target path start finish) :
    Traces Edge.source Edge.target (reverseWalk path) finish start := by
  induction path generalizing start with
  | nil => exact hPath.symm
  | cons e es ih =>
    change start = e.source ∧ Traces Edge.source Edge.target es e.target finish at hPath
    have hStep : Traces Edge.source Edge.target [reverseEdge e] e.target start := by
      change e.target = (reverseEdge e).source ∧ (reverseEdge e).target = start
      simp [hPath.1]
    simp only [reverseWalk, List.reverse_cons, List.map_append, List.map_cons, List.map_nil]
    exact (tracesAppend _ _ _ _ _ _).mpr ⟨e.target, ih hPath.2, hStep⟩

theorem reverseEdge_valid [AddCommGroup G] (shift : I → G) (e : Edge I G) :
    (reverseEdge e).valid shift ↔ e.valid shift := by
  cases e <;> rfl

theorem reverseEdge_live (rows columns : Finset G) (e : Edge I G) :
    isLiveEdge rows columns (reverseEdge e) ↔ isLiveEdge rows columns e := by
  cases e <;> rfl

variable [DecidableEq G] [DecidableEq I]

theorem pathLoad_append (a b : List (Edge I G)) (i : I) (x : G) :
    pathLoad (a ++ b) i x = pathLoad a i x + pathLoad b i x := by
  simp only [pathLoad, List.map_append, List.sum_append]

theorem pathLoad_reverseWalk (a : List (Edge I G)) (i : I) (x : G) :
    pathLoad (reverseWalk a) i x = pathLoad a i x := by
  have hEdge (e : Edge I G) : |edgeContribution i x (reverseEdge e)| = |edgeContribution i x e| := by
    cases e <;> simp only [reverseEdge, edgeContribution] <;> split_ifs <;> norm_num
  simp only [pathLoad, reverseWalk, List.map_map, Function.comp_def, hEdge]
  rw [List.map_reverse, List.sum_reverse]

theorem pathLoad_nonneg (a : List (Edge I G)) (i : I) (x : G) : 0 ≤ pathLoad a i x := by
  apply List.sum_nonneg
  intro z hz
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp hz
  exact abs_nonneg _

section Join

variable [AddCommGroup G]
variable {A B : Type*} [Fintype A] [Fintype B]

def joinWalk (a : A → List (Edge I G)) (b : B → List (Edge I G)) (p : A × B) : List (Edge I G) :=
  a p.1 ++ reverseWalk (b p.2)

theorem exists_joined_live_walk (shift : I → G) (rows columns : Finset G)
    (a : A → List (Edge I G)) (b : B → List (Edge I G)) (start target : Sum G G)
    (side : G → Sum G G) (u : A → G) (v : B → G) (μ : FiniteLaw A) (ν : FiniteLaw B)
    (hATrace : ∀ p, Traces Edge.source Edge.target (a p) start (side (u p)))
    (hBTrace : ∀ p, Traces Edge.source Edge.target (b p) target (side (v p)))
    (hAValid : ∀ p e, e ∈ a p → e.valid shift) (hBValid : ∀ p e, e ∈ b p → e.valid shift)
    {lenA lenB : ℕ} (hALen : ∀ p, (a p).length ≤ lenA) (hBLen : ∀ p, (b p).length ≤ lenB)
    {c : ℝ} (hc : 0 < c)
    (hUniformA : ∀ z, μ.probability (fun p => u p = z) = c)
    (hUniformB : ∀ z, ν.probability (fun p => v p = z) = c)
    (hBadA : μ.probability (fun p => ¬ ∀ e ∈ a p, isLiveEdge rows columns e) ≤ 1 / 4)
    (hBadB : ν.probability (fun p => ¬ ∀ e ∈ b p, isLiveEdge rows columns e) ≤ 1 / 4) :
    let liveA (p : A) := ∀ e ∈ a p, isLiveEdge rows columns e
    let liveB (p : B) := ∀ e ∈ b p, isLiveEdge rows columns e
    let Samples := {p // JoinedPaths u v liveA liveB p}
    ∃ (samplesFinite : Fintype Samples) (law : @FiniteLaw Samples samplesFinite),
      (∀ p : Samples, Traces Edge.source Edge.target (joinWalk a b p.val) start target ∧
        (∀ e ∈ joinWalk a b p.val, e.valid shift ∧ isLiveEdge rows columns e) ∧
        (joinWalk a b p.val).length ≤ lenA + lenB) ∧
      ∀ i x, @FiniteLaw.expect Samples samplesFinite law (fun p => pathLoad (joinWalk a b p.val) i x) ≤
        2 * (μ.expect (fun p => pathLoad (a p) i x) + ν.expect (fun p => pathLoad (b p) i x)) := by
  classical
  let liveA (p : A) := ∀ e ∈ a p, isLiveEdge rows columns e
  let liveB (p : B) := ∀ e ∈ b p, isLiveEdge rows columns e
  let Samples := {p // JoinedPaths u v liveA liveB p}
  change ∃ (samplesFinite : Fintype Samples) (law : @FiniteLaw Samples samplesFinite), _
  obtain ⟨law, hLeft, hRight⟩ := exists_joined_path_law μ ν u v liveA liveB hc hUniformA hUniformB hBadA hBadB
  refine ⟨_, law, ?_, ?_⟩
  · intro p
    have hLeftPath := hATrace p.val.1
    have hRightPath := reverseWalk_traces _ (hBTrace p.val.2)
    refine ⟨(tracesAppend _ _ _ _ _ _).mpr ⟨side (u p.val.1), hLeftPath, ?_⟩, ?_, ?_⟩
    · rw [p.property.1]
      exact hRightPath
    · intro e he
      rcases List.mem_append.mp he with he | he
      · exact ⟨hAValid _ _ he, p.property.2.1 e he⟩
      · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
        have hf' : f ∈ b p.val.2 := List.mem_reverse.mp hf
        exact ⟨(reverseEdge_valid shift f).mpr (hBValid p.val.2 f hf'),
          (reverseEdge_live rows columns f).mpr (p.property.2.2 f hf')⟩
    · simp only [joinWalk, List.length_append, reverseWalk, List.length_map, List.length_reverse]
      exact Nat.add_le_add (hALen _) (hBLen _)
  · intro i x
    simp_rw [joinWalk, pathLoad_append, pathLoad_reverseWalk]
    rw [FiniteLaw.expect_add]
    have ha := hLeft (fun p => pathLoad (a p) i x) (fun _ => pathLoad_nonneg _ _ _)
    have hb := hRight (fun p => pathLoad (b p) i x) (fun _ => pathLoad_nonneg _ _ _)
    linarith

end Join

end HarmoniousTrees.Compact
