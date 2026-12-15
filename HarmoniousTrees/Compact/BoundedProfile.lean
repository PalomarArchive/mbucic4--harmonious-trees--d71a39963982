module

public import HarmoniousTrees.Compact.BoundedSkeleton

@[expose] public section

/-! Dispatch the bounded compact branch from a three-or-more hub profile. -/

namespace HarmoniousTrees.Compact

open SortedQuotas Filter
open scoped Topology

private theorem third_quota_lower {n : ℕ} (G : SimpleGraph (Fin n)) (hub : Fin 3 ↪ Fin n)
    {T : ℝ} (hQuotas : ∀ j, T ≤ (leafNeighbourCount G (hub j) : ℝ)) :
    T ≤ (raw G 2 : ℝ) := by
  classical
  by_contra! h
  choose rank hRank using (fun j : Fin 3 => (orderedVertex_bijective G).2 (hub j))
  have hRankInj : Function.Injective rank := fun i j h => hub.injective <|
    (hRank i).symm.trans ((congrArg (orderedVertex G) h).trans (hRank j))
  have hSmall (j : Fin 3) : (rank j).val < 2 := by
    by_contra! hLarge
    have hLe : (raw G (rank j).val : ℝ) ≤ (raw G 2 : ℝ) := by
      exact_mod_cast raw_antitone G hLarge
    rw [raw_eq_vertex,hRank] at hLe
    exact (not_lt_of_ge ((hQuotas j).trans hLe)) h
  let e (j : Fin 3) : Fin 2 := ⟨(rank j).val,hSmall j⟩
  have he : Function.Injective e := fun i j h =>
    hRankInj (Fin.ext (congrArg (fun x : Fin 2 => x.val) h))
  have hCard := Fintype.card_le_of_injective e he
  simp at hCard

theorem eventually_rainbow_of_bounded_hub_profile
    {n : ℕ → ℕ} (G : ∀ i, SimpleGraph (Fin (n i))) (hn : Tendsto n atTop atTop)
    (hTree : ∀ i, (G i).IsTree) (profile : HubProfile n G) (hThree : 3 ≤ profile.count)
    {K : ℕ} (hCard : ∀ᶠ i in atTop, Nat.card (skeletonVertices (G i)) ≤ K) :
    ∀ᶠ i in atTop, ∃ label : Fin (n i) → ZMod (n i), IsRainbowBijection (G i) label := by
  let p : Fin 3 ↪ Fin profile.count := Fin.castLEEmb hThree
  let δ := min (profile.limit (p 0)) (min (profile.limit (p 1)) (profile.limit (p 2))) / 2
  have hp0 := profile.positive_limit (p 0)
  have hp1 := profile.positive_limit (p 1)
  have hp2 := profile.positive_limit (p 2)
  have hδpos : 0 < δ := div_pos (lt_min hp0 (lt_min hp1 hp2)) (by norm_num)
  have hδlt (j : Fin 3) : δ < profile.limit (p j) := by
    have hδ : δ < min (profile.limit (p 0)) (min (profile.limit (p 1)) (profile.limit (p 2))) := by
      dsimp [δ]
      have h : 0 < min (profile.limit (p 0)) (min (profile.limit (p 1)) (profile.limit (p 2))) :=
        lt_min hp0 (lt_min hp1 hp2)
      linarith
    fin_cases j
    · exact hδ.trans_le (min_le_left _ _)
    · exact hδ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    · exact hδ.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hN (i : ℕ) : 3 ≤ n i := by
    simpa using Fintype.card_le_of_embedding (p.trans (profile.hubs i))
  let index (i : ℕ) (j : Fin 3) : Fin (n i) := Fin.castLE (hN i) j
  let ordered (i : ℕ) (j : Fin 3) := orderedVertex (G i) (index i j)
  have hInj (i : ℕ) : Function.Injective (ordered i) :=
    (orderedVertex_bijective (G i)).1.comp (Fin.castLE_injective _)
  have hRichEach (j : Fin 3) : ∀ᶠ i in atTop, δ * (n i : ℝ) ≤
      (leafNeighbourCount (G i) (profile.hubs i (p j)) : ℝ) := by
    filter_upwards [(profile.quota_limit (p j)).eventually (Ioi_mem_nhds (hδlt j))] with i hi
    have hpos : 0 < (n i : ℝ) := by exact_mod_cast (show 0 < n i by have h:=hN i; omega)
    exact ((lt_div_iff₀ hpos).mp (show δ < _ from hi)).le
  have hRichAll : ∀ᶠ i in atTop, ∀ j : Fin 3, δ * (n i : ℝ) ≤
      (leafNeighbourCount (G i) (profile.hubs i (p j)) : ℝ) := by
    simpa only [Set.mem_univ,true_implies] using
      (Set.finite_univ : (Set.univ : Set (Fin 3)).Finite).eventually_all.mpr (fun j _ => hRichEach j)
  have hThird : ∀ᶠ i in atTop, δ * (n i : ℝ) ≤ (leafNeighbourCount (G i) (ordered i 2) : ℝ) := by
    filter_upwards [hRichAll] with i hi
    have h := third_quota_lower (G i) (p.trans (profile.hubs i)) hi
    simpa only [show raw (G i) 2 = leafNeighbourCount (G i) (ordered i 2) from raw_eq_vertex (G i) (index i 2)] using h
  have hDistinct : ∀ᶠ i in atTop, ordered i 0 ≠ ordered i 1 ∧ ordered i 0 ≠ ordered i 2 ∧
      ordered i 1 ≠ ordered i 2 := Eventually.of_forall (fun i =>
    ⟨(hInj i).ne (by decide), (hInj i).ne (by decide), (hInj i).ne (by decide)⟩)
  have hOrder : ∀ᶠ i in atTop, leafNeighbourCount (G i) (ordered i 2) ≤
      leafNeighbourCount (G i) (ordered i 1) ∧
      leafNeighbourCount (G i) (ordered i 1) ≤ leafNeighbourCount (G i) (ordered i 0) :=
    Eventually.of_forall (fun i => by
      rw [show leafNeighbourCount (G i) (ordered i 0) = raw (G i) 0 from (raw_eq_vertex (G i) (index i 0)).symm,
        show leafNeighbourCount (G i) (ordered i 1) = raw (G i) 1 from (raw_eq_vertex (G i) (index i 1)).symm,
        show leafNeighbourCount (G i) (ordered i 2) = raw (G i) 2 from (raw_eq_vertex (G i) (index i 2)).symm]
      exact ⟨raw_antitone (G i) (by decide),raw_antitone (G i) (by decide)⟩)
  exact eventually_rainbow_of_compact_bounded_skeleton G hTree hn hCard
    (fun i => ordered i 0) (fun i => ordered i 1) (fun i => ordered i 2) hDistinct hOrder hδpos hThird

end HarmoniousTrees.Compact
