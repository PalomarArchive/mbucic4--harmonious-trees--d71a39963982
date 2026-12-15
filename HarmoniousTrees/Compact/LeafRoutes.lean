module

public import HarmoniousTrees.Compact.ReturnArrows

@[expose] public section

/-! Directed leaf routes, keeping both endpoint roles and every intermediate site. -/

namespace HarmoniousTrees.Compact

structure LeafRoute where
  source : ℤ
  target : ℤ
  interior : List ℤ

namespace LeafRoute

def edges (source target : ℤ) : List ℤ → List (ℤ × ℤ)
  | [] => [(source, target)]
  | next :: rest => (source, next) :: edges next target rest

def arrows (p : LeafRoute) : List (ℤ × ℤ) := edges p.source p.target p.interior

@[simp] theorem arrows_rows (p : LeafRoute) : p.arrows.map Prod.fst = p.source :: p.interior := by
  obtain ⟨s, t, middle⟩ := p
  simp only [arrows]
  induction middle generalizing s with
  | nil => rfl
  | cons i is ih => simp [edges, ih]

@[simp] theorem arrows_cols (p : LeafRoute) : p.arrows.map Prod.snd = p.interior ++ [p.target] := by
  obtain ⟨s, t, middle⟩ := p
  simp only [arrows]
  induction middle generalizing s with
  | nil => rfl
  | cons i is ih => simp [edges, ih]

def join (p q : LeafRoute) : LeafRoute := ⟨p.source, q.target, p.interior ++ p.target :: q.interior⟩

theorem join_arrows (p q : LeafRoute) (h : p.target = q.source) :
    (p.join q).arrows = p.arrows ++ q.arrows := by
  obtain ⟨s, t, middle⟩ := p
  obtain ⟨u, v, tail⟩ := q
  change t = u at h
  subst u
  simp only [join, arrows]
  induction middle generalizing s with
  | nil => rfl
  | cons i is ih => simp [edges, ih]

def direct (s t : ℤ) : LeafRoute := ⟨s, t, []⟩

@[simp] theorem direct_arrows (s t : ℤ) : (direct s t).arrows = [(s, t)] := rfl

theorem row_inventory (routes : List LeafRoute) :
    (routes.flatMap arrows |>.map Prod.fst).Perm (routes.map source ++ routes.flatMap interior) := by
  induction routes with
  | nil => exact .nil
  | cons p routes ih =>
    simp only [List.flatMap_cons, List.map_cons, List.map_append, arrows_rows, List.cons_append]
    exact ((List.Perm.append_left p.interior ih).trans (List.perm_append_comm_assoc _ _ _)).cons p.source

theorem column_inventory (routes : List LeafRoute) :
    (routes.flatMap arrows |>.map Prod.snd).Perm (routes.map target ++ routes.flatMap interior) := by
  induction routes with
  | nil => exact .nil
  | cons p routes ih =>
    simp only [List.flatMap_cons, List.map_cons, List.map_append, arrows_cols, List.cons_append]
    refine (ih.append_left (p.interior ++ [p.target])).trans ?_
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using
      List.perm_append_comm_assoc p.interior (p.target :: routes.map target) (routes.flatMap interior)

/-- The complete return inventory fills each old open colour and row, and carries one ending
site of the auxiliary walk as the new missing colour. -/
theorem completion_inventory (routes : List LeafRoute) (shared sources targets : List ℤ) (least : ℤ)
    (hSources : (routes.map source).Perm (least :: targets))
    (hTargets : (routes.map target).Perm (0 :: sources))
    (hDistinct : (least :: 0 :: (shared ++ (sources ++ (targets ++ routes.flatMap interior)))).Nodup) :
    let oldRows := 0 :: shared ++ sources
    let oldCols := shared ++ targets
    let rows := routes.flatMap arrows |>.map Prod.fst
    let cols := routes.flatMap arrows |>.map Prod.snd
    (oldRows ++ rows).Nodup ∧ (oldCols ++ cols).Nodup ∧
      (oldRows ++ rows).Perm (least :: (oldCols ++ cols)) ∧ least ∉ oldCols ++ cols := by
  let all := least :: 0 :: (shared ++ (sources ++ (targets ++ routes.flatMap interior)))
  let rows := routes.flatMap arrows |>.map Prod.fst
  let cols := routes.flatMap arrows |>.map Prod.snd
  have hr : rows.Perm (least :: targets ++ routes.flatMap interior) :=
    (row_inventory routes).trans (hSources.append_right _)
  have hc : cols.Perm (0 :: sources ++ routes.flatMap interior) :=
    (column_inventory routes).trans (hTargets.append_right _)
  have pRows : ((0 :: shared ++ sources) ++ rows).Perm all := by
    refine (hr.append_left _).trans ?_
    simp only [all, List.cons_append, List.append_assoc]
    simpa only [List.append_assoc] using
      ((List.perm_middle (a := least) (l₁ := shared ++ sources) (l₂ := targets ++ routes.flatMap interior)).cons 0).trans
        (List.Perm.swap _ _ _)
  have pCols : (least :: ((shared ++ targets) ++ cols)).Perm all := by
    refine (hc.append_left _ |>.cons least).trans ?_
    simp only [all, List.append_assoc]
    apply List.Perm.cons
    have hMiddle := List.perm_middle (a := 0) (l₁ := shared ++ targets)
      (l₂ := sources ++ routes.flatMap interior)
    have hSwap := (List.perm_append_comm_assoc targets sources (routes.flatMap interior) |>.append_left shared).cons 0
    simp only [List.append_assoc] at hMiddle
    simpa only [List.append_assoc, List.cons_append] using hMiddle.trans hSwap
  have hr' := pRows.nodup_iff.mpr hDistinct
  have hc' := pCols.nodup_iff.mpr hDistinct
  exact ⟨hr', (List.nodup_cons.mp hc').2, pRows.trans pCols.symm, (List.nodup_cons.mp hc').1⟩

end LeafRoute

variable {Batch : Type*} [DecidableEq Batch] [Fintype Batch] {digit : Batch → ℤ}

def TwoDigitPath.leafRoute (p : TwoDigitPath digit) (values : Batch → ℤ) : LeafRoute :=
  ⟨p.finish.eval values, p.start.eval values, (p.internalSites values).reverse⟩

theorem TwoDigitPath.leafRoute_arrows (p : TwoDigitPath digit) (values : Batch → ℤ) :
    (p.leafRoute values).arrows = (p.returnArrows values).reverse := rfl

theorem TwoDigitPath.leafRoutePair_shifts (p q : TwoDigitPath digit) (values : Batch → ℤ)
    (hFirst : p.first = q.first) (hSecond : p.second = q.second) (hOpposite : q.orientation = -p.orientation) :
    (((p.leafRoute values).arrows ++ (q.leafRoute values).arrows).map (fun a => a.2 - a.1)).Perm
      [values p.first, -values p.first, values p.first - digit p.first, -(values p.first - digit p.first),
        values p.second, -values p.second, values p.second - digit p.second, -(values p.second - digit p.second)] := by
  rw [p.leafRoute_arrows, q.leafRoute_arrows]
  exact ((p.returnArrows values).reverse_perm.append (q.returnArrows values).reverse_perm |>.map _).trans
    (p.returnPair_shifts q values hFirst hSecond hOpposite)

end HarmoniousTrees.Compact
