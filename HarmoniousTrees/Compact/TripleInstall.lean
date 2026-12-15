module

public import HarmoniousTrees.Compact.TripleCosts

@[expose] public section

/-! Graph data for one triple, independent of later numerical choices. -/

namespace HarmoniousTrees.Compact

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V}
  {base : PartialRows parent root}

structure OrdinaryTriple (V : Type*) where
  exposed : List V
  pos : List V
  neg : List V
  keys : Fin 3 → Finset V
  restore : Fin 3 → Finset V

namespace OrdinaryTriple

variable (t : OrdinaryTriple V)

def pool := (t.pos ++ t.neg).toFinset

def stage : StageBatch V :=
  ⟨t.exposed.toFinset ∪ t.keys 0 ∪ t.keys 1 ∪ t.keys 2,t.pool,
    t.restore 0 ∪ t.restore 1 ∪ t.restore 2⟩

def shape : List (Finset V × Finset V) :=
  [(t.exposed.toFinset,∅),(t.keys 0,t.restore 0),(t.pool,∅),
   (t.keys 1,t.restore 1),(t.keys 2,t.restore 2)]

structure Prepared (base : PartialRows parent root) (K M : ℕ) : Prop where
  assignment : ∀ i, ReusableClosing base (t.keys i) (t.restore i) K
  bound : t.exposed.length ≤ M
  distinct : t.shape.Pairwise PreparedClosing.shapeDisjoint
  exposedN : t.exposed.Nodup
  poolN : (t.pos ++ t.neg).Nodup

def Supply (K : ℕ) (A B : ℤ) : Prop :=
  tripleSupply K A B ≤ t.pos.length ∧ (A = 0 ∨ tripleSupply K A B ≤ t.neg.length)

def Inputs (R : PartialRows parent root) (A B : ℤ) : Prop :=
  (∀ v ∈ t.exposed ++ (t.pos ++ t.neg), parent v ∈ R.used) ∧
  (∀ v ∈ t.pos, R.value (parent v) = B) ∧
  (∀ v ∈ t.neg, R.value (parent v) = -A)

theorem install {K M : ℕ} (h : t.Prepared base K M)
    (R : PartialRows parent root) (c : ℤ) (hc : c ≠ 0) (hKeep : RoundPiece.Keeps (base.scaleRows c hc) R)
    (H A B : ℤ) (hH : 0 ≤ H) (hB : ∀ a ∈ R.rows.map Prod.snd, |a| ≤ H)
    (hInputs : t.Inputs R A B)
    (hAB : 0 ≤ A*B) (hMoves : B ≠ -A)
    (hPlan :
      ((∀ s d : ℤ, 0 ≤ d → Nonempty (IntervalPath A B s d)) ∧ t.Supply K A B) ∨
      (A = 0 ∧ B = 1 ∧ t.pos = [] ∧ t.neg = [] ∧ (K.factorial:ℤ) ∣ c ∧
        ∀ v ∈ t.exposed, (K.factorial:ℤ) ∣ R.value (parent v)))
    (ambient : Finset V) (hDomain : t.stage.footprint ⊆ ambient) :
    t.stage.Installable R ambient (closingLayerCap ambient.card (tripleSites K M A B) (tripleHeight K H)) 0 := by
  choose P hKeys hRestore hSmall using fun i => (h.assignment i).realize c hc hKeep H hH hB
  have he : PreparedClosing.batch P t.exposed (t.pos ++ t.neg).toFinset = t.stage := by
    simp only [PreparedClosing.batch,stage,hKeys,hRestore,pool]
  have hd : (PreparedClosing.shape P t.exposed (t.pos ++ t.neg).toFinset).Pairwise
      PreparedClosing.shapeDisjoint := by
    simpa only [PreparedClosing.shape,shape,pool,hKeys,hRestore] using h.distinct
  rw [← he] at hDomain ⊢
  exact PreparedClosing.install_small P t.exposed t.pos t.neg K M c H A B hSmall h.bound hH hB hd
    h.exposedN h.poolN hInputs.1 hAB hMoves hInputs.2.1 hInputs.2.2 hPlan ambient hDomain

end OrdinaryTriple
end HarmoniousTrees.Compact
