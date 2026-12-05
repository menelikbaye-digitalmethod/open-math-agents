import Mathlib

/-!
# OEIS A163029: n X 3 binary arrays with connected 1's joining top and bottom rows

Source: https://oeis.org/A163029
Credit: Sudharsan Rajendiran

A163029(n) (offset 1) is the number of n X 3 binary arrays with all 1's connected and a path of
1's from the top row to the bottom row. R. J. Mathar conjectured (Aug 11 2009) the recurrence
`a(n) = 7a(n-1) - 11a(n-2) + 6a(n-3) + a(n-4) - 7a(n-5) + a(n-6)`; we state it for all `n ≥ 7`
(the first index where all terms lie in the offset range). A proof via a transfer matrix is
noted on the OEIS page (Peter Kagey, 2019).

Conventions: an array is the set `S` of positions of its 1's, a finset of `Fin n × Fin 3`
(row, column). Two cells are adjacent when they are orthogonal neighbours, i.e. adjacent in the
grid graph `pathGraph n □ pathGraph 3`. All 1's connected means the induced subgraph on `S` is
connected (in particular `S` is nonempty); the path condition asks for cells `p, q ∈ S` in row `0`
and row `n - 1` respectively that are joined by a path inside `S`.
-/

namespace OMA.S_oeis_a163029

open SimpleGraph

/-- The `n × 3` grid graph with orthogonal adjacency. -/
abbrev grid (n : ℕ) : SimpleGraph (Fin n × Fin 3) := pathGraph n □ pathGraph 3

/-- The induced subgraph of the grid on the set `S` of 1-cells. -/
abbrev ones {n : ℕ} (S : Finset (Fin n × Fin 3)) : SimpleGraph (S : Set (Fin n × Fin 3)) :=
  (grid n).induce (S : Set (Fin n × Fin 3))

/-- The array with 1's at `S` has all 1's connected and a path of 1's from the top row to the
bottom row. -/
def good {n : ℕ} (S : Finset (Fin n × Fin 3)) : Prop :=
  (ones S).Connected ∧
    ∃ p q : (S : Set (Fin n × Fin 3)),
      p.1.1.val = 0 ∧ q.1.1.val = n - 1 ∧ (ones S).Reachable p q

/-- A163029(n): the number of such `n × 3` binary arrays. -/
noncomputable def a (n : ℕ) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Finset (Fin n × Fin 3))).filter good).card

theorem main :
    ∀ n ≥ 7, (a n : ℤ) = 7 * a (n - 1) - 11 * a (n - 2) + 6 * a (n - 3) + a (n - 4) -
      7 * a (n - 5) + a (n - 6) := by
  sorry

end OMA.S_oeis_a163029
