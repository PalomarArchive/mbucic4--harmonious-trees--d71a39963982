module

public import HarmoniousTrees.Compact.BridgeChain

@[expose] public section

/-! A zero child with a spare child, simulated at any nonzero parent. -/

namespace HarmoniousTrees.Compact

/-- Choose all the values of a family of distinct nonconstant affine
integer forms while avoiding a specified finite set of existing labels. -/
theorem exists_affine_list_avoiding {n : ℕ} (slope offset : Fin n → ℤ)
    (hSlope : ∀ i, slope i ≠ 0) (hDistinct : Function.Injective (fun i => (slope i,offset i)))
    (S : Finset ℤ) :
    ∃ x : ℤ, 0 < x ∧ x ≤ ((2*n*(n+S.card)+1 : ℕ) : ℤ) ∧
      Function.Injective (fun i => slope i*x+offset i) ∧
      ∀ i, slope i*x+offset i ∉ S := by
  classical
  let N := 2*n*(n+S.card)+1
  let F : Fin n ⊕ S → AffineForm Unit ℤ :=
    Sum.elim (fun i => ⟨fun _ => slope i,offset i⟩) (fun v => ⟨fun _ => 0,v.val⟩)
  let sites : Finset (Fin n ⊕ S) := Finset.univ
  have hInj : Set.InjOn F (sites : Set (Fin n ⊕ S)) := by
    rintro (i|v) _ (j|w) _ h
    · apply congrArg Sum.inl
      apply hDistinct
      exact Prod.ext (congrArg (fun f : AffineForm Unit ℤ => f.coeff ()) h)
        (congrArg (fun f : AffineForm Unit ℤ => f.constant) h)
    · exact (hSlope i (congrArg (fun f : AffineForm Unit ℤ => f.coeff ()) h)).elim
    · exact (hSlope j (congrArg (fun f : AffineForm Unit ℤ => f.coeff ()) h.symm)).elim
    · exact congrArg Sum.inr (Subtype.ext (congrArg (fun f : AffineForm Unit ℤ => f.constant) h))
  have hSites : sites.card = n+S.card := by simp [sites,Fintype.card_sum]
  have hFilter : (sites.filter (fun f => () ∈ (F f).support)).card ≤ n := by
    have hSub : sites.filter (fun f => () ∈ (F f).support) ⊆
        (Finset.univ : Finset (Fin n)).image (Sum.inl : Fin n → Fin n ⊕ S) := by
      rintro (i|v) hm
      · exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
      · have h := (Finset.mem_filter.mp hm).2
        simp [F] at h
    exact (Finset.card_le_card hSub).trans (Finset.card_image_le.trans_eq (by simp))
  obtain ⟨a,ha,hA⟩ := exists_distinct_affine_values sites F
    (fun _ => Finset.Icc 1 (N : ℤ)) hInj (fun u => by
      cases u
      rw [positive_interval_card,hSites]
      exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hFilter)).trans_lt (by simp [N]))
  let u := a ()
  have hBounds := Finset.mem_Icc.mp (ha ())
  have hmem (v : Fin n ⊕ S) : v ∈ sites := Finset.mem_univ _
  have hForm (i : Fin n) : (F (Sum.inl i)).eval a = slope i*u+offset i := by
    simp [F,AffineForm.eval,u,add_comm]
  have hConst (v : S) : (F (Sum.inr v)).eval a = v.val := by simp [F,AffineForm.eval]
  refine ⟨u,by dsimp [u]; omega,hBounds.2,?_,?_⟩
  · intro i j e
    exact Sum.inl.inj (hA (hmem _) (hmem _) (by simpa only [hForm] using e))
  · intro i hv
    have h : (F (Sum.inl i)).eval a = (F (Sum.inr ⟨slope i*u+offset i,hv⟩)).eval a := by
      rw [hForm,hConst]
    cases hA (hmem _) (hmem _) h

/- The first seven positions are the children and the last four their selected grandchildren.
   Grandchildren use parents at indices 2,3,4,0 respectively. -/
def simulatedPrelim (p X : ℤ) : Fin 11 → ℤ :=
  ![X,X+p,X+2*p,-(X+5*p),-(X+4*p),-(X+3*p),-(X+2*p),
    X+3*p,2*X+5*p,-(X+p),-(2*X+5*p)]

def simulatedPrelimParent (p X : ℤ) : Fin 11 → ℤ :=
  ![p,p,p,p,p,p,p,X+2*p,-(X+5*p),-(X+4*p),X]

theorem simulatedPrelim_neutral (p X : ℤ) :
    (List.ofFn (fun i => simulatedPrelimParent p X i + simulatedPrelim p X i)).Perm
      (List.ofFn (simulatedPrelim p X)) := by
  have hValues : List.ofFn (fun i => simulatedPrelimParent p X i + simulatedPrelim p X i) =
      [X+p,X+2*p,X+3*p,-(X+4*p),-(X+3*p),-(X+2*p),-(X+p),
        2*X+5*p,X,-(2*X+5*p),-(X+5*p)] := by
    simp [List.ofFn_succ,simulatedPrelimParent,simulatedPrelim]
    ring_nf
    simp
  rw [hValues]
  simp only [List.ofFn_succ,List.ofFn_zero,simulatedPrelim,Matrix.cons_val_zero,Matrix.cons_val_succ]
  apply List.perm_iff_count.mpr
  intro a
  simp only [List.count_cons,List.count_nil]
  omega

private def simulatedSlope : Fin 11 → ℤ := ![1,1,1,-1,-1,-1,-1,1,2,-1,-2]
private def simulatedOffset (p : ℤ) : Fin 11 → ℤ :=
  ![0,p,2*p,-5*p,-4*p,-3*p,-2*p,3*p,5*p,-p,-5*p]

theorem exists_simulated_prelim (S : Finset ℤ) {p : ℤ} (hp : p ≠ 0) :
    ∃ X : ℤ, 0 < X ∧ X ≤ ((22*(11+S.card)+1 : ℕ) : ℤ) ∧
      Function.Injective (simulatedPrelim p X) ∧
      (∀ i, simulatedPrelim p X i ∉ S) ∧
      (∀ i, |simulatedPrelim p X i| ≤ 2*X+5*|p|) := by
  have hSlope (i : Fin 11) : simulatedSlope i ≠ 0 := by
    fin_cases i <;> norm_num [simulatedSlope]
  have hDifferent : Function.Injective (fun i => (simulatedSlope i, simulatedOffset p i)) := by
    intro i j he
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    fin_cases i <;> fin_cases j <;> try rfl
    all_goals exfalso
    all_goals norm_num [simulatedSlope] at h₁
    all_goals
      norm_num [simulatedOffset] at h₂
      apply hp
      omega
  obtain ⟨X,hX,hBound,hInj,hFresh⟩ := exists_affine_list_avoiding simulatedSlope
    (simulatedOffset p) hSlope hDifferent S
  have hValue (i : Fin 11) : simulatedPrelim p X i = simulatedSlope i*X+simulatedOffset p i := by
    fin_cases i <;> simp [simulatedPrelim,simulatedSlope,simulatedOffset] <;> ring
  refine ⟨X,hX,hBound,?_,?_,?_⟩
  · intro i j he
    exact hInj (by simpa only [hValue] using he)
  · simpa only [hValue] using hFresh
  · intro i
    have hp' := abs_le.mp (le_refl |p|)
    have hp'' := abs_nonneg p
    fin_cases i <;> simp [simulatedPrelim] <;>
      apply abs_le.mpr <;> constructor <;> linarith

def simulatedFree (p X V : ℤ) : Fin 3 → ℤ := ![V,V+p,V+X+2*p]

def simulatedFreeParent (p X : ℤ) : Fin 3 → ℤ := ![p,X+p,-(X+2*p)]

theorem simulatedFree_neutral (p X V : ℤ) :
    (List.ofFn (fun i => simulatedFreeParent p X i + simulatedFree p X V i)).Perm
      (List.ofFn (simulatedFree p X V)) := by
  have hValues : List.ofFn (fun i => simulatedFreeParent p X i + simulatedFree p X V i) =
      [V+p,V+X+2*p,V] := by
    simp [List.ofFn_succ,simulatedFreeParent,simulatedFree]
    ring_nf
    simp
  rw [hValues]
  simp only [List.ofFn_succ,List.ofFn_zero,simulatedFree,Matrix.cons_val_zero,Matrix.cons_val_succ]
  apply List.perm_iff_count.mpr
  intro a
  simp only [List.count_cons,List.count_nil]
  omega

theorem exists_simulated_free (S : Finset ℤ) {p X : ℤ}
    (hp : p ≠ 0) (h₁ : X+p ≠ 0) (h₂ : X+2*p ≠ 0) :
    ∃ V : ℤ, 0 < V ∧ V ≤ ((6*(3+S.card)+1 : ℕ) : ℤ) ∧
      Function.Injective (simulatedFree p X V) ∧
      (∀ i, simulatedFree p X V i ∉ S) := by
  let offset : Fin 3 → ℤ := ![0,p,X+2*p]
  have hDiff : Function.Injective (fun i : Fin 3 => ((1:ℤ),offset i)) := by
    intro i j he
    have h := congrArg Prod.snd he
    fin_cases i <;> fin_cases j <;> try rfl
    all_goals exfalso
    all_goals simp [offset] at h
    all_goals omega
  obtain ⟨V,hV,hCap,hInj,hFresh⟩ := exists_affine_list_avoiding (fun _ : Fin 3 => 1)
    offset (by simp) hDiff S
  have hEval (i : Fin 3) : simulatedFree p X V i = 1*V+offset i := by
    fin_cases i <;> simp [simulatedFree,offset] <;> ring
  refine ⟨V,hV,hCap,?_,by simpa only [hEval] using hFresh⟩
  intro i j he
  exact hInj (by simpa only [hEval] using he)

end HarmoniousTrees.Compact
