import Mathlib

/-!
# Connected domination number of the n × n grid graph (OEIS A369692)

Source: https://oeis.org/A369692
Credit: @max-otc

Claim: with a(n) the connected domination number of the n × n grid graph (offset 1), for every n > 1 we have a(3n) = n(3n+1), a(3n-1) = 3n^2 - 1 and a(3n-2) = (n-1)(3n+1).
Conventions: the grid graph is the box product of two path graphs on Fin n. A connected dominating set is a finset S that dominates every vertex and induces a connected subgraph, which forces S to be nonempty.
The stated inequalities (a(3n) <= ..., etc.) are implied by these equalities for n > 1. The third inequality fails at n = 1, since a(1) = 1 > 0, so only n > 1 is stated.
-/

namespace OMA.S_oeis_a369692

/-- The n × n grid graph as the box product of two path graphs. -/
def grid (n : ℕ) : SimpleGraph (Fin n × Fin n) :=
  SimpleGraph.boxProd (SimpleGraph.pathGraph n) (SimpleGraph.pathGraph n)

/-- Connected domination number of the n × n grid graph. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset (Fin n × Fin n), S.card = k ∧
    (∀ v, v ∈ S ∨ ∃ u ∈ S, (grid n).Adj u v) ∧
    ((grid n).induce (S : Set (Fin n × Fin n))).Connected}

theorem main : ∀ n : ℕ, 2 ≤ n →
    a (3 * n) = n * (3 * n + 1) ∧ a (3 * n - 1) = 3 * n ^ 2 - 1 ∧
    a (3 * n - 2) = (n - 1) * (3 * n + 1) := by
  sorry

end OMA.S_oeis_a369692
