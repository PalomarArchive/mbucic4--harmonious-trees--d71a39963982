module

public import HarmoniousTrees.Compact.PreparedClosing
public import HarmoniousTrees.Compact.SideForest

@[expose] public section

/-! Prepare a triple of side passages and their bounded attached forest
for the signed placement used in a closing round. -/

namespace HarmoniousTrees.Compact.SidePaths.Place

noncomputable section

open TwoRootedChains

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V} {c : ℕ}
  (P : Place parent c)

private theorem seedMem (a b : ℤ) (i : Fin 3) (j : Fin c) :
    seed c a b i j ∈ seedRows c a b :=
  List.mem_map_of_mem (Finset.mem_toList.mpr (Finset.mem_univ (i,j)))

private theorem seedValueMem (a b w x : ℤ) (i : Fin 3) (j : Fin c) :
    y c a b x i (j.val+1) ∈ (seedRows c a b).map (evalRaw w x) := by
  rw [← seed_evaluation c a b x w i j]
  exact List.mem_map_of_mem (seedMem a b i j)

theorem sideValueMem (a b w x : ℤ) {z : ℤ} (hz : z ∈ (P.sideRows a b x).map Prod.snd) :
    z ∈ (seedRows c a b).map (evalRaw w x) ∨
      z ∈ (negativeOffsets a b).map (fun o => o-x) := by
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hz
  rcases P.sideRows_classify a b x hr with ⟨i,rfl⟩|⟨i,j,rfl⟩
  · exact Or.inr (negative_evaluation_mem a b x i)
  · exact Or.inl (seedValueMem a b w x i j)

theorem sideValuesNodup (a b w x : ℤ)
    (hP : ∀ i, p a b i ≠ 0)
    (hOffsets : ∀ i j, 0 < j → j ≤ c → y c a b 0 (i+1) j ≠ y c a b 0 i j)
    (hKeys : P.newVertices.Nodup) (hSeedN : ((seedRows c a b).map (evalRaw w x)).Nodup)
    (hDisjoint : ((seedRows c a b).map (evalRaw w x)).Disjoint
      ((negativeOffsets a b).map (fun o => o-x))) :
    ((P.sideRows a b x).map Prod.snd).Nodup := by
  have hN : (P.sideRows a b x).Nodup := by
    apply List.Nodup.of_map Prod.fst
    rwa [P.row_keys]
  apply (List.nodup_map_iff_inj_on hN).mpr
  intro r hr s hs he
  rcases P.sideRows_classify a b x hr with ⟨i,rfl⟩|⟨i,j,rfl⟩
  · rcases P.sideRows_classify a b x hs with ⟨k,rfl⟩|⟨k,l,rfl⟩
    · have hh := u_injective hP he
      subst k
      rfl
    · change u a b x i = y c a b x k (l.val+1) at he
      exact (hDisjoint (seedValueMem a b w x k l) (he ▸ negative_evaluation_mem a b x i)).elim
  · rcases P.sideRows_classify a b x hs with ⟨k,rfl⟩|⟨k,l,rfl⟩
    · change y c a b x i (j.val+1) = u a b x k at he
      exact (hDisjoint (seedValueMem a b w x i j) (he.symm ▸ negative_evaluation_mem a b x k)).elim
    · have hRawEq : evalRaw w x (seed c a b i j) = evalRaw w x (seed c a b k l) := by
        rwa [seed_evaluation,seed_evaluation]
      have hPair : (i,j) = (k,l) :=
        seed_injective hOffsets (a₁ := (i,j)) (a₂ := (k,l))
          (List.inj_on_of_nodup_map hSeedN (seedMem a b i j) (seedMem a b k l) hRawEq)
      have hIJ := congrArg Prod.fst hPair
      have hKL := congrArg Prod.snd hPair
      cases hIJ
      cases hKL
      rfl

variable {T : SimpleGraph V} {O : RootedOrientation T root}
  {order : List {v : V // v ≠ root}}

def prepareClosing (base : PartialRows parent root)
    (hActual : ∀ v : {v : V // v ≠ root}, parent v.val = O.parent v)
    (hc : 0 < c) (a b : ℤ)
    (hNonzero : ∀ i, p a b i ≠ 0)
    (hOffsets : ∀ i j, 0 < j → j ≤ c → y c a b 0 (i+1) j ≠ y c a b 0 i j)
    (schedule : O.BoundaryOrderedForest P.seedKeys order) (hOrder : order ≠ [])
    (hUp : ∀ i, P.upper i ∈ base.used ∧ base.value (P.upper i) = p a b i)
    (hLow : ∀ i, P.lower i ∈ base.used ∧ base.value (P.lower i) = q c a b i)
    (hLowN : P.lowerVertices.Nodup) (hKeyN : P.newVertices.Nodup)
    (hDistinct : (order.map Subtype.val).Nodup)
    (hDisjoint : (order.map Subtype.val).Disjoint P.newVertices) :
    PreparedClosing base where
  group := P.closingGroup a b hOffsets schedule hOrder
  negative := negativeOffsets a b
  negative_nodup := negativeOffsets_nodup hNonzero
  keys := (P.newVertices ++ order.map Subtype.val).toFinset
  restore := P.lowerVertices.toFinset
  install := by
    intro w x K reserved old hKeep hBase hKeyFresh hRes hValN hValFresh
    let g := P.closingGroup a b hOffsets schedule hOrder
    let seedValues := (seedRows c a b).map (evalRaw w x)
    let chainValues := g.chainLabels.map (evalRaw w x)
    let negValues := (negativeOffsets a b).map (fun o => o-x)
    have hRows : preparedValues g (negativeOffsets a b) w x = (seedValues ++ chainValues) ++ negValues := by
      simp [preparedValues,ClosingGroup.rows,seedValues,chainValues,negValues]
      rfl
    have hPlan : ((seedValues ++ chainValues) ++ negValues).Nodup := hRows ▸ hValN
    have hFresh (z : ℤ) (hz : z ∈ (seedValues ++ chainValues) ++ negValues) :
        z ∉ old.rows.map Prod.snd := hValFresh z (hRows.symm ▸ hz)
    have hN := List.nodup_append.mp hPlan
    have hS := List.nodup_append.mp hN.1
    have hValFresh' (z : ℤ) (hz : z ∈ (P.sideRows a b x).map Prod.snd) :
        z ∉ old.rows.map Prod.snd := by
      rcases P.sideValueMem a b w x hz with h|h
      · exact hFresh z (List.mem_append_left _ (List.mem_append_left _ h))
      · exact hFresh z (List.mem_append_right _ h)
    have hPlanDisjoint : seedValues.Disjoint negValues := by
      intro z hs hn
      exact hN.2.2 _ (List.mem_append_left _ hs) _ hn rfl
    have hN' := P.sideValuesNodup a b w x hNonzero hOffsets hKeyN hS.1 hPlanDisjoint
    obtain ⟨Q,hQKey,hQVal,hQRes,hQTemp,hQTransfer⟩ := P.install_closing_group old hActual hc a b
      hOffsets schedule hOrder w x
      (fun i => ⟨(hKeep _ (hUp i).1).1,((hKeep _ (hUp i).1).2).trans (hUp i).2⟩)
      (fun i => ⟨hRes (List.mem_toFinset.mpr (List.mem_ofFn.mpr ⟨i,rfl⟩)),
        ((hKeep _ (hLow i).1).2).trans (hLow i).2⟩)
      hLowN hKeyN (fun v hv => hKeyFresh v (List.mem_toFinset.mpr (List.mem_append_left _ hv)))
      hN' hValFresh' hDistinct (fun v hv =>
        ⟨hKeyFresh v (List.mem_toFinset.mpr (List.mem_append_right _ hv)),fun h => hDisjoint hv h⟩)
      hS.2.1 (fun z hz => ⟨hFresh z (List.mem_append_left _ (List.mem_append_right _ hz)),fun h => by
        rcases P.sideValueMem a b w x h with h|h
        · exact hS.2.2 _ h _ hz rfl
        · exact hN.2.2 _ (List.mem_append_right _ hz) _ h rfl⟩)
    refine ⟨Q,congrArg List.toFinset hQKey,hQRes,hQTemp,hQTransfer,?_⟩
    intro z hz
    apply Or.inl
    change z ∈ preparedValues g (negativeOffsets a b) w x
    rw [hRows]
    rcases List.mem_append.mp (hQVal ▸ hz) with hs|hf
    · rcases P.sideValueMem a b w x hs with h|h
      · exact List.mem_append_left _ (List.mem_append_left _ h)
      · exact List.mem_append_right _ h
    · exact List.mem_append_left _ (List.mem_append_right _ hf)

end

end HarmoniousTrees.Compact.SidePaths.Place
