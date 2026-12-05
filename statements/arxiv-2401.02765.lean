import Mathlib

namespace OMA.S_arxiv_2401_02765

/-- Every vertex lies in a closed neighborhood of a member of `D`. -/
def Dominates {V : Type*} (G : SimpleGraph V) (D : Finset V) : Prop :=
  ∀ w : V, ∃ v ∈ D, w = v ∨ G.Adj v w

/-- Theorem 2.1 of Subramanian Arumugam, Suresh Manjanath Hegde, and Shashanka Kulamarva,
*An improved upper bound for the domination number of a graph*
(https://arxiv.org/abs/2401.02765). If a graph of order `n ≥ 2` has a dominating set
of size at most the floor of the square root of `n`, then its maximum degree plus one
is at least the ceiling of that square root. The five-cycle attains the bound. -/
theorem main :
    (∀ (V : Type*) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      2 ≤ Fintype.card V →
      (∃ D : Finset V, Dominates G D ∧ D.card ≤ (Fintype.card V).sqrt) →
      ⌈Real.sqrt (Fintype.card V : ℝ)⌉ ≤ (G.maxDegree : ℤ) + 1) ∧
    (∃ D : Finset (Fin 5), Dominates (SimpleGraph.cycleGraph 5) D ∧ D.card ≤ (5 : ℕ).sqrt ∧
      ⌈Real.sqrt (5 : ℝ)⌉ = ((SimpleGraph.cycleGraph 5).maxDegree : ℤ) + 1) := by
  sorry

end OMA.S_arxiv_2401_02765
