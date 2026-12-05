import Mathlib

/-!
# A well-covered extension preserving Shannon capacity

Source: https://mathoverflow.net/questions/109489
Credit: @sjortiz

The question concerns finite simple graphs, with Shannon capacity defined via
the strong graph powers as in the author's linked question 108851.
The supremum of the positive-power roots equals the limit in that question
by supermultiplicativity of the independence numbers of strong powers.
-/

namespace OMA.S_mo_109489

/-- Two distinct vertex tuples are adjacent if all coordinates are equal or adjacent. -/
def strongPower {V : Type*} (G : SimpleGraph V) (n : ℕ) :
    SimpleGraph (Fin n → V) where
  Adj x y := x ≠ y ∧ ∀ i, x i = y i ∨ G.Adj (x i) (y i)
  symm := by
    constructor
    intro x y h
    refine ⟨h.1.symm, fun i => ?_⟩
    exact (h.2 i).imp Eq.symm SimpleGraph.Adj.symm
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The supremum of the independence roots over positive strong powers. -/
noncomputable def shannonCapacity {V : Type*} [Finite V] (G : SimpleGraph V) : ℝ :=
  ⨆ n : ℕ, let k := n + 1
    ((strongPower G k).indepNum : ℝ) ^ (1 / (k : ℝ))

/-- Every inclusion-maximal independent set has maximum cardinality. -/
def WellCovered {V : Type*} [Finite V] (G : SimpleGraph V) : Prop :=
  ∀ s : Set V, Maximal G.IsIndepSet s → s.ncard = G.indepNum

theorem main : ∀ {V : Type*} [Finite V] (G : SimpleGraph V),
    ∃ (n : ℕ) (H : SimpleGraph (Fin n)),
      Nonempty (G ↪g H) ∧
      WellCovered H ∧
      H.indepNum = G.indepNum ∧
      shannonCapacity H = shannonCapacity G := by
  sorry

end OMA.S_mo_109489
