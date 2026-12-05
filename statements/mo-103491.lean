import Mathlib

/-!
# Are the zeros of Tutte polynomials dense in ℂ²?

Source: https://mathoverflow.net/questions/103491
Credit: @petepp2

For chromatic polynomials, Sokal proved that the complex zeros are dense in `ℂ`. Is the union of
the zero sets in `ℂ²` of the Tutte polynomials of all (finite multi-)graphs dense in `ℂ²`?

A graph is given by `n` vertices and `m` edges `e : Fin m → Fin n × Fin n` (loops and parallel
edges allowed). The rank of an edge set `A` is `n` minus the number of connected components of
the spanning subgraph with edge set `A`, and the Tutte polynomial is the rank-generating function
`T(x, y) = ∑_A (x - 1)^(r(E) - r(A)) (y - 1)^(|A| - r(A))`. We state the positive answer.
-/

namespace OMA.S_mo_103491

/-- Rank of the edge set `A`: number of vertices minus number of connected components. -/
noncomputable def rk {n m : ℕ} (e : Fin m → Fin n × Fin n) (A : Finset (Fin m)) : ℕ :=
  n - Nat.card (SimpleGraph.fromRel fun a b => ∃ k ∈ A, e k = (a, b)).ConnectedComponent

/-- The Tutte polynomial of the multigraph `e`, evaluated at `(x, y)`. -/
noncomputable def tutte {n m : ℕ} (e : Fin m → Fin n × Fin n) (x y : ℂ) : ℂ :=
  ∑ A : Finset (Fin m),
    (x - 1) ^ (rk e Finset.univ - rk e A) * (y - 1) ^ (A.card - rk e A)

/-- MathOverflow 103491: the zeros of Tutte polynomials of graphs are dense in `ℂ²`. -/
theorem main : Dense {z : ℂ × ℂ | ∃ (n m : ℕ) (e : Fin m → Fin n × Fin n), tutte e z.1 z.2 = 0} := by
  sorry

end OMA.S_mo_103491
