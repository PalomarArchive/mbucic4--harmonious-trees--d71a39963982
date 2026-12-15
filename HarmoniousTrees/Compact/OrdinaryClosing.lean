module

public import HarmoniousTrees.Compact.ClosingSigned
public import HarmoniousTrees.Compact.ClosingBalance
public import HarmoniousTrees.Compact.ClosingInterval
public import HarmoniousTrees.Compact.ChainTranslations

@[expose] public section

/-! Assemble one ordinary path and a triple of closing forests with an
interval made from the available hub shifts. -/

namespace HarmoniousTrees.Compact

open RootedChains TwoRootedChains ClosingLayout

def closingOffsets (ordinary : List ℤ) (capacity : ℕ) : Fin 3 → List ℤ :=
  ![labels Int.add 0 ordinary,reservedOffsets capacity,[]]

def actualShifts (g : Fin 3 → ClosingGroup) (R : ℤ)
    (coordinates parameters : Fin 3 → ℤ) (i : Fin 3) : List ℤ :=
  (g i).shifts.map (evalRaw (coordinates i+inputOffset R i) (parameters i))

theorem actualShifts_output (g : Fin 3 → ClosingGroup) (R d : ℤ)
    (coordinates parameters : Fin 3 → ℤ) (i : Fin 3)
    (h : evalRaw (coordinates i+inputOffset R i) (parameters i) (g i).terminal =
      coordinates (i+1)+outputOffset d i) :
    output Int.add (coordinates i+inputOffset R i) (actualShifts g R coordinates parameters i) =
      coordinates (i+1)+outputOffset d i := by
  let v := coordinates i+inputOffset R i
  have he := map_chain_output rawAdd Int.add (evalRaw v (parameters i))
    (evalRaw_add _ _) rawStart (g i).shifts
  rw [evalRaw_start] at he
  exact he.trans h

structure IntegralClosing (g : Fin 3 → ClosingGroup) (ordinary : List ℤ)
    (negative : Fin 3 → List ℤ) (S : Finset ℤ) (aHub bHub : ℤ) where
  deficit : ℤ
  coordinates : Fin 3 → ℤ
  parameters : Fin 3 → ℤ
  capacity : ℕ
  capacity_bound : (capacity : ℤ) ≤ B g 0 + aHub*bHub
  deficit_nonneg : 0 ≤ deficit
  deficit_lt : deficit < B g 0
  interval : IntervalPath aHub bHub (coordinates 1) deficit
  interval_width : interval.width ≤ (capacity : ℤ)
  terminal : ∀ i, evalRaw (coordinates i+inputOffset (output Int.add 0 ordinary) i)
      (parameters i) (g i).terminal =
        coordinates (i+1)+outputOffset deficit i
  sites_injective : Function.Injective
    (signedValue g (output Int.add 0 ordinary) (closingOffsets ordinary capacity) negative
      coordinates parameters)
  sites_fresh : ∀ s,
    signedValue g (output Int.add 0 ordinary) (closingOffsets ordinary capacity) negative
      coordinates parameters s ∉ S
  interval_in_reserved : ∀ y ∈ interval.arrows.map Prod.fst,
    y-coordinates 1 ∈ reservedOffsets capacity
  coordinate_bound : ∀ i,
    let n := Fintype.card (SignedSite g (closingOffsets ordinary capacity) negative)
    |coordinates i| ≤ |A g 2*C g 1|+|C g 2|+|C g 1|+
      scale g*((2*n*(n+S.card)+1 : ℕ) : ℤ)

theorem exists_integral_closing_for_residues (g : Fin 3 → ClosingGroup) (ordinary : List ℤ)
    (negative : Fin 3 → List ℤ) (S : Finset ℤ) {aHub bHub : ℤ}
    (hOrdinary : (labels Int.add 0 ordinary ++ [output Int.add 0 ordinary]).Nodup)
    (hNegative : ∀ i, (negative i).Nodup) (hHub : 0 ≤ aHub*bHub)
    (res : ClosingResidues (A g) (B g) (C g) (output Int.add 0 ordinary))
    (hStep : res.step = scale g) (hBase : ∀ i, |res.base i| ≤ |A g 2*C g 1|+|C g 2|+|C g 1|)
    (hInterval : ∀ s : ℤ, Nonempty (IntervalPath aHub bHub s res.deficit)) :
    ∃ Q : IntegralClosing g ordinary negative S aHub bHub, Q.deficit = res.deficit := by
  let R := output Int.add 0 ordinary
  let L := (B g 0+aHub*bHub).toNat
  let extra : ℤ → Fin 3 → List ℤ := fun _ => closingOffsets ordinary L
  have hN (d : ℤ) (i : Fin 3) : (extra d i).Nodup := by
    fin_cases i
    · exact (List.nodup_append.mp hOrdinary).1
    · exact reservedOffsets_nodup L
    · exact .nil
  have hExtra (d : ℤ) (i : Fin 3) : inputOffset R i ∉ extra d i := by
    fin_cases i
    · intro he
      change R ∈ labels Int.add 0 ordinary at he
      exact (List.nodup_append.mp hOrdinary).2.2 R he R (by simp [R]) rfl
    · intro he
      exact (lt_irrefl (0 : ℤ)) ((mem_reservedOffsets.mp he).2)
    · exact List.not_mem_nil
  obtain ⟨values,params,hTerm,hInj,hFresh,hMagnitude⟩ :=
    exists_signed_closing_positions g R S extra negative hN hExtra hNegative res
  obtain ⟨P⟩ := hInterval (values 1)
  have hW : P.width ≤ (L : ℤ) := by
    have hh : 0 ≤ B g 0+aHub*bHub := add_nonneg (B_pos g 0).le hHub
    rw [show (L : ℤ) = B g 0+aHub*bHub from Int.toNat_of_nonneg hh]
    exact P.width_upper.trans (by have h := res.deficit_lt; omega)
  have hCap : (L : ℤ) ≤ B g 0+aHub*bHub := by
    change ((B g 0+aHub*bHub).toNat : ℤ) ≤ _
    rw [Int.toNat_of_nonneg (add_nonneg (B_pos g 0).le hHub)]
  refine ⟨⟨res.deficit,values,params,L,hCap,res.deficit_nonneg,res.deficit_lt,P,hW,hTerm,hInj,hFresh,
    (fun y hy => interval_rows_inside_offsets P hW hy),?_⟩,rfl⟩
  intro i
  have hi := hMagnitude i
  rw [hStep] at hi
  exact hi.trans (add_le_add_left (hBase i) _)

theorem exists_integral_closing (g : Fin 3 → ClosingGroup) (ordinary : List ℤ)
    (negative : Fin 3 → List ℤ) (S : Finset ℤ) {aHub bHub : ℤ}
    (hOrdinary : (labels Int.add 0 ordinary ++ [output Int.add 0 ordinary]).Nodup)
    (hNegative : ∀ i, (negative i).Nodup) (hHub : 0 ≤ aHub*bHub)
    (hInterval : ∀ s d : ℤ, 0 ≤ d → Nonempty (IntervalPath aHub bHub s d)) :
    Nonempty (IntegralClosing g ordinary negative S aHub bHub) := by
  obtain ⟨res,hS,hB⟩ := closing_residues_with_bounds (A g) (B g) (C g)
    (output Int.add 0 ordinary) (B_pos g)
  obtain ⟨Q,_⟩ := exists_integral_closing_for_residues g ordinary negative S hOrdinary hNegative
    hHub res hS hB (fun s => hInterval s _ res.deficit_nonneg)
  exact ⟨Q⟩

theorem exists_integral_closing_without_interval (g : Fin 3 → ClosingGroup) (ordinary : List ℤ)
    (negative : Fin 3 → List ℤ) (S : Finset ℤ)
    (hOrdinary : (labels Int.add 0 ordinary ++ [output Int.add 0 ordinary]).Nodup)
    (hNegative : ∀ i, (negative i).Nodup)
    (hR : B g 0 ∣ output Int.add 0 ordinary) (hC : ∀ i, B g i ∣ C g i) :
    ∃ Q : IntegralClosing g ordinary negative S 0 1, Q.deficit = 0 := by
  obtain ⟨res,hDeficit,hBase,hStep⟩ := closing_residues_without_interval_bound (A g) (B g) (C g)
    (output Int.add 0 ordinary) (B_pos g) hR hC
  have hB (i : Fin 3) : |res.base i| ≤ |A g 2*C g 1|+|C g 2|+|C g 1| := by
    rw [hBase]
    simp
    positivity
  obtain ⟨Q,hQ⟩ := exists_integral_closing_for_residues g ordinary negative S hOrdinary hNegative
    (aHub := 0) (bHub := 1) (by simp) res hStep hB (fun s => by
      rw [hDeficit]
      exact unit_interval_path (by decide : (0:ℤ) ≤ 0))
  exact ⟨Q,hQ.trans hDeficit⟩

theorem IntegralClosing.colours_balance {g : Fin 3 → ClosingGroup} {ordinary : List ℤ}
    {negative : Fin 3 → List ℤ} {S : Finset ℤ} {aHub bHub : ℤ}
    (P : IntegralClosing g ordinary negative S aHub bHub) :
    let R := output Int.add 0 ordinary
    let shifts := actualShifts g R P.coordinates P.parameters
    let w := P.coordinates 0
    let s := P.coordinates 1
    let t := P.coordinates 2
    (colours Int.add w ordinary ++ colours Int.add (w+R) (shifts 0) ++
      P.interval.arrows.map Prod.snd ++ colours Int.add s (shifts 1) ++
      colours Int.add t (shifts 2)).Perm
    (labels Int.add w ordinary ++ labels Int.add (w+R) (shifts 0) ++
      P.interval.arrows.map Prod.fst ++ labels Int.add s (shifts 1) ++
      labels Int.add t (shifts 2)) := by
  dsimp only
  apply closing_cycle_balance_with_interval P.interval
  · simpa only [add_zero] using output_translate (P.coordinates 0) 0 ordinary
  · exact actualShifts_output g _ _ P.coordinates P.parameters 0 (P.terminal 0)
  · simpa [inputOffset,outputOffset] using
      actualShifts_output g _ _ P.coordinates P.parameters 1 (P.terminal 1)
  · simpa [inputOffset,outputOffset] using
      actualShifts_output g _ _ P.coordinates P.parameters 2 (P.terminal 2)

theorem IntegralClosing.parameter_bound {g : Fin 3 → ClosingGroup} {ordinary : List ℤ}
    {negative : Fin 3 → List ℤ} {S : Finset ℤ} {aHub bHub : ℤ}
    (P : IntegralClosing g ordinary negative S aHub bHub) (i : Fin 3) :
    |P.parameters i| ≤
      |P.coordinates (i+1)+outputOffset P.deficit i| +
      |A g i*(P.coordinates i+inputOffset (output Int.add 0 ordinary) i)| + |C g i| := by
  let lhs := B g i*P.parameters i
  have h := P.terminal i
  change A g i*(P.coordinates i+inputOffset (output Int.add 0 ordinary) i) + lhs + C g i =
    P.coordinates (i+1)+outputOffset P.deficit i at h
  have hEq : lhs = P.coordinates (i+1)+outputOffset P.deficit i -
      A g i*(P.coordinates i+inputOffset (output Int.add 0 ordinary) i)-C g i := by omega
  have hB : 1 ≤ B g i := by have := B_pos g i; omega
  have hLe : |P.parameters i| ≤ |lhs| := by
    rw [show lhs = B g i*P.parameters i from rfl,abs_mul,abs_of_pos (B_pos g i)]
    exact le_mul_of_one_le_left (abs_nonneg _) hB
  refine hLe.trans ?_
  rw [hEq]
  have hSub (a b : ℤ) : |a-b| ≤ |a|+|b| := by
    simpa only [sub_eq_add_neg,abs_neg] using abs_add_le a (-b)
  exact (hSub _ _).trans (add_le_add_left (hSub _ _) _)

end HarmoniousTrees.Compact
