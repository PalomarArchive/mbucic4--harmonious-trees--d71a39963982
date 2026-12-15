module

public import HarmoniousTrees.Compact.PathMixture

@[expose] public section

/-! A walk from a live start to a uniform live destination on the same side. -/

namespace HarmoniousTrees.Compact

open Finset CycleTrades WalkCycles DenseExact

universe u v w

variable {G : Type*} {I : Type*} {V : Type u}
variable [AddCommGroup G] [DecidableEq G] [DecidableEq I] [Fintype V]

structure UniformLiveWalk (shift : I → G) (rows columns : Finset G)
    (start : V → Sum G G) (s : V) (lengthBound : ℕ) where
  Sample : Type w
  finite : Fintype Sample
  law : @FiniteLaw Sample finite
  dest : Sample → V
  path : Sample → List (Edge I G)
  traces : ∀ p, Traces Edge.source Edge.target (path p) (start s) (start (dest p))
  valid : ∀ p e, e ∈ path p → e.valid shift ∧ isLiveEdge rows columns e
  length : ∀ p, (path p).length ≤ lengthBound
  destination : ∀ t, @FiniteLaw.probability Sample finite law (fun p => dest p = t) =
    1 / (Fintype.card V : ℝ)

variable {A : Type v} [Fintype A]

theorem exists_uniform_live_walk [Nonempty V] (shift : I → G) (rows columns : Finset G)
    (start : V → Sum G G) (side : G → Sum G G) (s : V)
    (raw : V → A → List (Edge I G)) (finish : V → A → G) (law : V → FiniteLaw A)
    (hTrace : ∀ v p, Traces Edge.source Edge.target (raw v p) (start v) (side (finish v p)))
    (hValid : ∀ v p e, e ∈ raw v p → e.valid shift)
    {len : ℕ} (hLen : ∀ v p, (raw v p).length ≤ len) {c : ℝ} (hc : 0 < c)
    (hUniform : ∀ v x, (law v).probability (fun p => finish v p = x) = c)
    (hBad : ∀ v, (law v).probability (fun p => ¬ ∀ e ∈ raw v p, isLiveEdge rows columns e) ≤ 1 / 4) :
    ∃ P : UniformLiveWalk.{u, max u v} shift rows columns start s (len + len),
      ∀ i x, @FiniteLaw.expect P.Sample P.finite P.law (fun p => pathLoad (P.path p) i x) ≤
        2 * ((law s).expect (fun p => pathLoad (raw s p) i x) +
          (∑ t, (law t).expect (fun p => pathLoad (raw t p) i x)) / (Fintype.card V : ℝ)) := by
  classical
  let live (v : V) (p : A) := ∀ e ∈ raw v p, isLiveEdge rows columns e
  let Outcome (t : V) := {p // JoinedPaths (finish s) (finish t) (live s) (live t) p}
  have hJoin (t : V) := exists_joined_live_walk shift rows columns (raw s) (raw t) (start s) (start t)
    side (finish s) (finish t) (law s) (law t) (hTrace s) (hTrace t) (hValid s) (hValid t)
    (hLen s) (hLen t) hc (hUniform s) (hUniform t) (hBad s) (hBad t)
  choose outcomeFinite chooseWalk hWalk hLoad using hJoin
  let _ (t : V) : Fintype (Outcome t) := outcomeFinite t
  let sampler := dependentLaw (FiniteLaw.uniform V) chooseWalk
  let path (p : Σ t, Outcome t) := joinWalk (raw s) (raw p.1) p.2.val
  let P : UniformLiveWalk shift rows columns start s (len + len) := {
    Sample := Σ t, Outcome t
    finite := inferInstance
    law := sampler
    dest := Sigma.fst
    path := path
    traces := fun p => (hWalk p.1 p.2).1
    valid := fun p => (hWalk p.1 p.2).2.1
    length := fun p => (hWalk p.1 p.2).2.2
    destination := by
      intro t
      unfold sampler
      rw [probability_dependentLaw_destination (FiniteLaw.uniform V) chooseWalk (fun x : V => x = t),
        FiniteLaw.probability_atom]
      simp [FiniteLaw.uniform, one_div] }
  refine ⟨P, ?_⟩
  intro i x
  exact uniform_destination_cost_le chooseWalk (fun p => pathLoad (path p) i x)
    ((law s).expect (fun p => pathLoad (raw s p) i x))
    (fun t => (law t).expect (fun p => pathLoad (raw t p) i x)) (fun t => hLoad t i x)

end HarmoniousTrees.Compact
