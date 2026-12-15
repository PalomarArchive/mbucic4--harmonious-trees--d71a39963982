module

public import HarmoniousTrees.Compact.WindowCuts
public import HarmoniousTrees.Compact.TrunkCase
public import HarmoniousTrees.Compact.TrunkGaps

@[expose] public section

/-! Coordinates of a chosen subpath of each retained window. They are
counted downwards on a path and upwards in a trunk run. -/

namespace HarmoniousTrees.Compact

structure PathSlice where
  first : ℕ
  last : ℕ
  lt : first < last
  bound : last ≤ 24

namespace PathSlice

def long : PathSlice := ⟨1,24,by decide,by decide⟩

def short {V : Type*} {parent : V → V} {P : PathPlace parent} (S : P.Side) : PathSlice :=
  ⟨S.second-2,S.second+1,by omega,by have := S.upper_bound; omega⟩

def cut (s : PathSlice) (i : ℕ) : ℕ × ℕ := (placeEnd i-s.last,placeEnd i-s.first)

theorem bounds (s : PathSlice) (i : ℕ) :
    placeStart i ≤ (s.cut i).1 ∧ (s.cut i).1 < (s.cut i).2 ∧ (s.cut i).2 ≤ placeEnd i := by
  have h := s.bound
  have h' := s.lt
  have he : placeEnd i = placeStart i+24 := rfl
  unfold cut
  dsimp only
  omega

end PathSlice

namespace ParentDepth

variable {V : Type*} [Fintype V] [DecidableEq V] {Q : ParentDepth V} {D H : Finset V}

structure RunAtlas (Q : ParentDepth V) (D H : Finset V) where
  split : Q.root ∈ Q.splitVertices D H
  closed : ∀ v ∈ D, 0 < Q.depth v → Q.parent v ∈ D
  selected : Finset (V × ℕ)
  valid : selected ⊆ Q.pathPlaces split
  slice : V × ℕ → PathSlice

namespace RunAtlas

variable (A : RunAtlas Q D H)

noncomputable def longEnds := (Q.runEnds D H).filter (fun v => 54 ≤ Q.runLength A.split v)

def interval (s : V × ℕ) : ℕ × ℕ := (A.slice s).cut s.2

def lower (s : V × ℕ) := Q.ancestor (A.interval s).1 s.1
def upper (s : V × ℕ) := Q.ancestor (A.interval s).2 s.1

def inside (s : V × ℕ) := (Finset.Ioo (A.interval s).1 (A.interval s).2).image
  (fun i => Q.ancestor i s.1)

theorem selected_bounds {s} (hs : s ∈ A.selected) :
    54 ≤ (A.interval s).1 ∧ (A.interval s).1 < (A.interval s).2 ∧
      (A.interval s).2+54 ≤ Q.runLength A.split s.1 := by
  obtain ⟨h₁,_,h₂⟩ := place_bounds (Finset.mem_filter.mp (A.valid hs)).2.2
  have hc := (A.slice s).bounds s.2
  unfold interval
  omega

theorem selected_end {s} (hs : s ∈ A.selected) : s.1 ∈ A.longEnds := by
  have h := A.selected_bounds hs
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (A.valid hs)).2.1,by omega⟩

theorem separated {s t : V × ℕ} (hst : s.1 = t.1) (hne : s ≠ t) :
    (A.interval s).2+54 ≤ (A.interval t).1 ∨ (A.interval t).2+54 ≤ (A.interval s).1 := by
  have hs := (A.slice s).bounds s.2
  have ht := (A.slice t).bounds t.2
  have h : s.2 ≠ t.2 := fun e => hne (Prod.ext hst e)
  unfold interval
  rcases lt_or_gt_of_ne h with h|h
  · have := place_gap h; omega
  · have := place_gap h; omega

theorem end_depth {v} (hv : v ∈ A.longEnds) : Q.runLength A.split v ≤ Q.depth v :=
  Q.runLength_le_depth A.split (Nat.pos_of_ne_zero (fun e =>
    (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1).1 (Q.eq_root _ e)))

def cuts (v : V) := (A.selected.filter (fun s => s.1 = v)).image A.interval

theorem cut_iff {v : V} {e} :
    e ∈ A.cuts v ↔ ∃ s ∈ A.selected, s.1 = v ∧ A.interval s = e := by
  simp [cuts,and_assoc]

noncomputable def windows (v : A.longEnds) : WindowCuts (Q.runLength A.split v.val) where
  cuts := A.cuts v.val
  large := (Finset.mem_filter.mp v.property).2
  bounds := by
    intro e he
    obtain ⟨s,hs,hEnd,rfl⟩ := A.cut_iff.mp he
    obtain ⟨h₁,h₂,h₃⟩ := A.selected_bounds hs
    exact ⟨h₁,h₂,h₃.trans_eq (congrArg (Q.runLength A.split) hEnd)⟩
  separated := by
    intro e he f hf h
    obtain ⟨s,_,hs,rfl⟩ := A.cut_iff.mp he
    obtain ⟨t,_,ht,rfl⟩ := A.cut_iff.mp hf
    exact A.separated (hs.trans ht.symm) (fun eq => h (congrArg A.interval eq))

theorem run_unique {u v : V} (hu : u ∈ A.longEnds) (hv : v ∈ A.longEnds)
    {i j : ℕ} (hi : i < Q.runLength A.split u) (hj : j < Q.runLength A.split v)
    (he : Q.ancestor i u = Q.ancestor j v) : u = v ∧ i = j := by
  have huv : u = v := by
    by_contra h
    have hd := (Q.run_partition A.split A.closed).2
      (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hv).1 h
    exact Finset.disjoint_left.mp hd (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,rfl⟩)
      (Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr hj,he.symm⟩)
  subst v
  have hd := congrArg Q.depth he
  rw [Q.depth_ancestor (hi.le.trans (A.end_depth hu)),Q.depth_ancestor (hj.le.trans (A.end_depth hu))] at hd
  have := A.end_depth hu
  exact ⟨rfl,by omega⟩

end RunAtlas
end ParentDepth
end HarmoniousTrees.Compact
