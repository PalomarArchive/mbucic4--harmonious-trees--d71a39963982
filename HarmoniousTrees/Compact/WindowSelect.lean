module

public import HarmoniousTrees.Compact.WindowChoice
public import HarmoniousTrees.Compact.BranchSizes

@[expose] public section

/-! Select just the windows actually used by a repair, by the saved
minimum, or by one of the complete batches. -/

namespace HarmoniousTrees.Compact

variable {V A J : Type*} [Fintype V] [DecidableEq V] [DecidableEq A] [Fintype J]
  {D : ParentDepth V} {trunk : Finset V} {hg : D.root ∈ trunk} {sites : Finset A} {n s K : ℕ}

set_option maxHeartbeats 800000 in
theorem ReservedPlaces.select_windows (R : ReservedPlaces sites n s)
    (path : sites → PathPlace D.parent)
    (hDis : Pairwise (fun a b => Disjoint (path a).windowSites (path b).windowSites))
    (hSite : ∀ i, WindowSite D hg (path i))
    (hCard : ∀ i, (D.sideHull hg (path i).windowSites).card ≤ K)
    (hSize : (K+1)*(Fintype.card J*3) ≤ R.remaining.card) :
    ∃ w : ℕ, ∃ e : WindowIndex n s J w ↪ sites, ∃ cut : WindowIndex n s J w → PathSlice,
      (∀ i, cut (.inl i) = PathSlice.long) ∧ ∀ j, Nonempty (WindowBundle D
        (fun a => ⟨path (e (.inr (j,a))),cut (.inr (j,a))⟩) K) := by
  classical
  obtain ⟨c,f,hF⟩ := R.same_class path (fun a => (hSite a).kind (hCard a)) hSize
  by_cases hz : c.val = 0
  · let g : J × Fin 1 ↪ J × Fin 3 := ⟨fun i => (i.1,0),by
      intro x y h
      exact Prod.ext (congrArg (fun i : J × Fin 3 => i.1) h) (Subsingleton.elim _ _)⟩
    let e := R.combined (g.trans f)
    refine ⟨1,e,fun _ => PathSlice.long,fun i => rfl,?_⟩
    intro j
    have hB : Nonempty (path (e (.inr (j,0)))).Bare := by
      rcases hF (j,0) with h|⟨S,hS⟩
      · exact h.2
      · have := S.childPool_pos
        omega
    exact ⟨WindowBundle.bare _ _ rfl (Classical.choice hB)⟩
  · have hS (b) : ∃ S : (path (R.freeSite (f b))).Side, S.childPool.card = c.val :=
      (hF b).resolve_left (fun h => hz h.1)
    choose S hC using hS
    let e := R.combined f
    let cut : WindowIndex n s J 3 → PathSlice := Sum.elim (fun _ => PathSlice.long)
      (fun b => PathSlice.short (S b))
    refine ⟨3,e,cut,fun _ => rfl,?_⟩
    intro j
    exact ⟨WindowBundle.side _ (fun {a b} h => hDis (e.injective.ne (fun he =>
      h (congrArg Prod.snd (Sum.inr.inj he))))) (fun a => S (j,a)) (fun _ => rfl)
      (fun a => hC (j,a)) (Nat.le_of_lt_succ c.isLt)⟩

def windowRatio (K : ℕ) := 3*(800*(K+1))

theorem choose_window_batches {d places R K : ℕ} (depth : ℕ)
    (hd : batchesDivisor depth (windowRatio K) ≤ d) (hMany : d ≤ 800*places) :
    ∃ b : ℕ, (K+1)*((depth+1)*b*3*3) ≤ places ∧ (depth+1)*b ≤ d ∧
      R*d ≤ b*ordinaryBatchCapacity depth (windowRatio K) R := by
  let m := batchesDivisor depth (windowRatio K)
  let b := d/m
  have hm : 0 < m := by unfold m batchesDivisor windowRatio; positivity
  have hb : 0 < b := Nat.div_pos hd hm
  have hLo : b*m ≤ d := Nat.div_mul_le_self d m
  have hHi : d ≤ 2*b*m := by
    have he : d < (b+1)*m := by
      rw [Nat.add_mul,Nat.one_mul]
      have h := Nat.div_add_mod d m
      have h' := Nat.mod_lt d hm
      rw [Nat.mul_comm m] at h
      unfold b
      omega
    exact he.le.trans (Nat.mul_le_mul_right _ (by omega))
  refine ⟨b,?_,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 800)
    exact (show 800*((K+1)*((depth+1)*b*3*3)) = b*m by
      unfold m batchesDivisor windowRatio; ring).le.trans (hLo.trans hMany)
  · rw [Nat.mul_comm]
    exact (Nat.mul_le_mul_left _ (show depth+1 ≤ m from le_trans
      (Nat.le_mul_of_pos_right _ (by decide : 0 < 3))
      (Nat.le_mul_of_pos_right _ (show 0 < windowRatio K by unfold windowRatio; positivity)))).trans hLo
  · refine (Nat.mul_le_mul_left R hHi).trans ?_
    unfold ordinaryBatchCapacity m
    exact le_of_eq (by ring)

end HarmoniousTrees.Compact
