module

public import HarmoniousTrees.Compact.LongGap

@[expose] public section

/-! The saved path makes its lower central label the unique missing minimum. -/

namespace HarmoniousTrees.Compact

private theorem translated_options_card (base : ℤ) (N : ℕ) :
    (Finset.Icc (base+1) (base+(N:ℤ))).card = N := by
  rw [Int.card_Icc,show base+(N:ℤ)+1-(base+1) = N by ring,Int.toNat_natCast]

private theorem min_bridge_left_bound {p M w N Q v : ℤ}
    (hp : |p| ≤ Q) (h₁ : M+1 ≤ w) (h₂ : w ≤ M+N)
    (hM : 10*N+6*Q < M) (hv : v ∈ bridgeInternal p (2*M) w) :
    -2*M < v ∧ v ≤ 2*M+10*N+6*Q := by
  have hp' := abs_le.mp hp
  have hQ : 0 ≤ Q := (abs_nonneg p).trans hp
  let t := 2*w+p-2*M
  have ht₁ : -(2*N+Q) ≤ t := by dsimp [t]; linarith
  have ht₂ : t ≤ 2*N+Q := by dsimp [t]; linarith
  change v ∈ [2*t-p,-t,2*t,-w-2*t,w,2*M-w,t-p,t,-2*t,-w] at hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    constructor <;> linarith only [hp'.1,hp'.2,hQ,h₁,h₂,hM,ht₁,ht₂]

private theorem min_bridge_right_bound {q M w N Q v : ℤ}
    (hq : |q| ≤ Q) (h₁ : M+1 ≤ w) (h₂ : w ≤ M+N)
    (hM : 10*N+6*Q < M) (hv : v ∈ bridgeInternal (-2*M) q w) :
    -2*M < v ∧ v ≤ 2*M+10*N+6*Q := by
  have hq' := abs_le.mp hq
  have hQ : 0 ≤ Q := (abs_nonneg q).trans hq
  let t := 2*w+(-2*M)-q
  have ht₁ : -(2*N+Q) ≤ t := by dsimp [t]; linarith
  have ht₂ : t ≤ 2*N+Q := by dsimp [t]; linarith
  change v ∈ [2*t-(-2*M),-t,2*t,-w-2*t,w,q-w,t-(-2*M),t,-2*t,-w] at hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    constructor <;> linarith only [hq'.1,hq'.2,hQ,h₁,h₂,hM,ht₁,ht₂]

theorem missing_bridge_colours (p q a b : ℤ) (left right : List ℤ)
    (hLeft : NeutralGap p a left) (hRight : NeutralGap b q right) :
    (pathSums (p :: left ++ [a,b] ++ right ++ [q])).Perm
      (q :: a :: (left ++ right ++ [a+b])) := by
  have hBlock := pathSums_append_block (p :: left) [a,b] (right ++ [q])
    (a := a) (b := b) rfl rfl
  have hSplit : pathSums (p :: left ++ [a,b] ++ right ++ [q]) =
      pathSums (p :: left ++ [a]) ++ [a+b] ++ pathSums (b :: right ++ [q]) := by
    simpa only [List.cons_append,List.append_assoc,pathSums] using hBlock
  rw [hSplit]
  unfold NeutralGap at hLeft hRight
  apply ((hLeft.append (List.Perm.refl [a+b])).append hRight).trans
  apply List.perm_iff_count.mpr
  intro x
  simp only [List.count_cons,List.count_append,List.count_nil]
  omega

/-- The two eleven-edge bridges can avoid all earlier sites and stay
strictly above the prescribed missing label `-2*M`. -/
theorem exists_missing_bridge_components {p q M Q : ℤ} (S : Finset ℤ)
    (hp : p ≠ 0) (hq : q ≠ 0) (hpQ : |p| ≤ Q) (hqQ : |q| ≤ Q)
    (hM : 10*((20*(22+S.card)+1 : ℕ) : ℤ)+6*Q < M) :
    ∃ left right : List ℤ, left.length = 10 ∧ right.length = 10 ∧
      (left ++ right).Nodup ∧
      (∀ v ∈ left ++ right, v ∉ insert (2*M) (insert (-2*M) S) ∧
        -2*M < v ∧ v ≤ 2*M+10*((20*(22+S.card)+1 : ℕ) : ℤ)+6*Q) ∧
      NeutralGap p (2*M) left ∧ NeutralGap (-2*M) q right := by
  let T := insert (2*M) (insert (-2*M) S)
  let N := 20*(22+S.card)+1
  let choices := Finset.Icc (M+1) (M+(N:ℤ))
  have hChoices : choices.card = N := translated_options_card M N
  have hT : T.card ≤ S.card+2 := by
    have h₁ := Finset.card_insert_le (a := 2*M) (s := insert (-2*M) S)
    have h₂ := Finset.card_insert_le (a := -2*M) (s := S)
    change T.card ≤ _ at h₁
    omega
  have hMPos : 0 < M := by
    have hN : (0 : ℤ) ≤ (N:ℤ) := by positivity
    have hQ : 0 ≤ Q := (abs_nonneg p).trans hpQ
    change 10*(N:ℤ)+6*Q < M at hM
    linarith
  obtain ⟨w,hw,hL,hLFresh,hLGap⟩ := exists_neutral_bridge p (2*M) hp (by omega) T choices
    (by rw [hChoices]; dsimp [N]; omega)
  let left := bridgeInternal p (2*M) w
  let T' := T ∪ left.toFinset
  have hT' : T'.card ≤ S.card + 12 := by
    have h₁ : T'.card ≤ T.card + left.toFinset.card := Finset.card_union_le _ _
    have h₂ := List.toFinset_card_le left
    have h₃ : left.length = 10 := rfl
    omega
  obtain ⟨u,hu,hR,hRFresh,hRGap⟩ := exists_neutral_bridge (-2*M) q (by omega) hq T' choices
    (by rw [hChoices]; dsimp [N]; omega)
  let right := bridgeInternal (-2*M) q u
  have hw' := Finset.mem_Icc.mp hw
  have hu' := Finset.mem_Icc.mp hu
  refine ⟨left,right,rfl,rfl, List.nodup_append.mpr ⟨hL,hR,?_⟩,?_,hLGap,hRGap⟩
  · intro a ha b hb he
    subst b
    exact hRFresh a hb (Finset.mem_union_right _ (List.mem_toFinset.mpr ha))
  · intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · exact ⟨hLFresh v hv,min_bridge_left_bound hpQ hw'.1 hw'.2 hM hv⟩
    · exact ⟨fun ht => hRFresh v hv (Finset.mem_union_left _ ht),
        min_bridge_right_bound hqQ hu'.1 hu'.2 hM hv⟩

theorem exists_missing_bridge {p q M Q : ℤ} (S : Finset ℤ)
    (hp : p ≠ 0) (hq : q ≠ 0) (hpQ : |p| ≤ Q) (hqQ : |q| ≤ Q)
    (hM : 10*((20*(22+S.card)+1 : ℕ) : ℤ)+6*Q < M) :
    ∃ left right : List ℤ, left.length = 10 ∧ right.length = 10 ∧
      (left ++ right).Nodup ∧
      (∀ v ∈ left ++ right, v ∉ insert (2*M) (insert (-2*M) S) ∧
        -2*M < v ∧ v ≤ 2*M+10*((20*(22+S.card)+1 : ℕ) : ℤ)+6*Q) ∧
      (pathSums (p :: left ++ [2*M,-2*M] ++ right ++ [q])).Perm
        (q :: 2*M :: (left ++ right ++ [0])) := by
  obtain ⟨left,right,hL,hR,hN,hFresh,hLGap,hRGap⟩ :=
    exists_missing_bridge_components S hp hq hpQ hqQ hM
  refine ⟨left,right,hL,hR,hN,hFresh,?_⟩
  have h := missing_bridge_colours p q (2*M) (-2*M) left right hLGap hRGap
  simpa only [show (2*M : ℤ)+(-2*M)=0 by ring] using h

end HarmoniousTrees.Compact
