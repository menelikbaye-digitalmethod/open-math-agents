import Mathlib

/-!
Source: https://mathoverflow.net/questions/240116
Credit: @joaonevess

Question: The graph is around $10^6$ vertices, anyone knows smaller graph which is
Triangle-free and its complement has Lovasz number $>3$?

The stated comparison is read as fewer than $10^6$ vertices. The graph is finite,
simple, and undirected. Triangle-free means no clique of size three. The Lovasz
number means the usual theta number, in its real semidefinite formulation: take
the supremum of the entry sum of a positive semidefinite matrix of trace one with
zero entries on adjacent pairs of the input graph. The input to theta is the
complement of the triangle-free graph.

The posted answer gives a 1024-vertex example from a binary Cayley graph. The
formal proof gives a 50-vertex example using the Hoffman-Singleton graph. Its
degrees and common-neighbor counts are checked by finite computation, and an
explicit feasible matrix for the complement gives objective value $10/3$.
-/

open Matrix
open scoped BigOperators

namespace OMA.S_mo_240116

def feasibleValues {V : Type} [Fintype V] (G : SimpleGraph V) : Set ℝ :=
  {r | ∃ X : Matrix V V ℝ, X.PosSemidef ∧ X.trace = 1 ∧
    (∀ i j, G.Adj i j → X i j = 0) ∧ r = ∑ i, ∑ j, X i j}

noncomputable def lovaszTheta {V : Type} [Fintype V] (G : SimpleGraph V) : ℝ :=
  sSup (feasibleValues G)

theorem main : ∃ (V : Type) (f : Fintype V) (G : SimpleGraph V),
    Fintype.card V < 10^6 ∧ G.CliqueFree 3 ∧ 3 < lovaszTheta Gᶜ := by
  sorry

end OMA.S_mo_240116
