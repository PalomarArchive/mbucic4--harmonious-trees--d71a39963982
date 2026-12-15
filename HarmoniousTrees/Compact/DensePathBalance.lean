module

public import HarmoniousTrees.Compact.PathFinish

@[expose] public section

/-! Removing one exceptional path decreases the residual sum by its chosen phase charge. -/

open Finset
open scoped BigOperators

namespace HarmoniousTrees.CompactDense

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def pathResidualSum (K L Z : Finset G) : G :=
  (∑ x ∈ K, x)+(∑ y ∈ L, y)-(∑ z ∈ Z, z)

def exceptionalInterior (x γ t e step : G) (j : Fin 5) : G :=
  exceptionalPathLabels x γ t e step j.succ.castSucc

theorem exceptional_inner_sum (x γ t e step : G) :
    (∑ j, exceptionalInterior x γ t e step j) = (γ-x)+2 • t+step+2 • e := by
  rw [Fin.sum_univ_five]
  simp only [exceptionalInterior,exceptionalPathLabels,Fin.succ_mk,Fin.castSucc_mk]
  change (γ-x)+(t-(γ-x))+((γ-x)+e)+(t+step-(γ-x)-e)+((γ-x)+2 • e) = _
  abel

theorem exceptional_path_residual_sum (K L Z : Finset G) (x γ t e step : G)
    (hx : x ∈ K) (ht : t ∈ Z) (hte : t+e ∈ Z) (he : e ≠ 0)
    (hDistinct : Function.Injective (exceptionalInterior x γ t e step))
    (hInside : ∀ j, exceptionalInterior x γ t e step j ∈ L) :
    pathResidualSum (K.erase x) (L \ univ.image (exceptionalInterior x γ t e step)) (Z \ {t,t+e}) =
      pathResidualSum K L Z - (γ+e+step) := by
  have hInside' : univ.image (exceptionalInterior x γ t e step) ⊆ L := by
    intro y hy
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    exact hInside j
  have hZinside : ({t,t+e} : Finset G) ⊆ Z := by
    intro z hz
    rcases mem_insert.mp hz with rfl | h
    · exact ht
    · obtain rfl := mem_singleton.mp h
      exact hte
  have hStart := sum_erase_add K (fun x : G => x) hx
  have hLabels := sum_sdiff (f := fun x : G => x) hInside'
  rw [sum_image hDistinct.injOn,exceptional_inner_sum] at hLabels
  have hColors := sum_sdiff (f := fun x : G => x) hZinside
  have hNe : t ≠ t+e := fun h => he (by
    have h' := congrArg (fun z => z-t) h
    simpa [add_sub_cancel_left,add_comm] using h'.symm)
  rw [sum_pair hNe] at hColors
  unfold pathResidualSum
  rw [eq_sub_of_add_eq hStart,eq_sub_of_add_eq hLabels,eq_sub_of_add_eq hColors]
  abel

theorem double_path_residual_sum (K L starts unpaired colours : Finset G) (step : G)
    (hColours : (∑ z ∈ colours, z) = 2 • (∑ z ∈ starts, z)+starts.card • step+∑ z ∈ unpaired, z)
    (hLabels : (∑ z ∈ colours, z) = 2 • ((∑ x ∈ K, x)+(∑ y ∈ L, y))+(3*K.card) • step)
    (hCard : 2*starts.card+unpaired.card=6*K.card)
    (hEven : Even unpaired.card) :
    2 • pathResidualSum K L starts = (∑ z ∈ unpaired, z)-(unpaired.card/2) • step := by
  have hCount : starts.card+unpaired.card/2=3*K.card := by
    obtain ⟨j,hj⟩ := hEven
    omega
  have hCountStep : starts.card • step+(unpaired.card/2) • step=(3*K.card) • step := by
    rw [← add_nsmul,hCount]
  unfold pathResidualSum
  rw [nsmul_sub]
  calc
    _ = ((∑ z ∈ colours, z)-(3*K.card) • step)-2 • (∑ z ∈ starts,z) := by rw [hLabels]; abel
    _ = _ := by rw [hColours,← hCountStep]; abel

end HarmoniousTrees.CompactDense
