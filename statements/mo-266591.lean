import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Efficient algorithm to construct path augmented graphs with smallest diameter?

Source: https://mathoverflow.net/questions/266591
Credit: @yhay81

The question adds a perfect matching to the path `Pₙ` and asks for a fast algorithm producing
such a graph of smallest diameter. In the comments, Gerhard Paseman observes that the output
graph has all degrees at most 3 and that, "starting from a point and counting left right
turns", the smallest the diameter can be is `Ω(log n)`.

The counting bound behind that remark is formalized here, for every finite graph of maximum
degree at most 3 (which includes every path plus a perfect matching): if every vertex can be
reached from a vertex `v` by a walk of length at most `D`, then the number of vertices is at
most `1 + 3 + 3² + ⋯ + 3^D`. In particular a diameter `D` forces `n ≤ (3^(D+1) - 1)/2`,
so `D ≥ log₃(2n + 1) - 1`.

Not stated here: the question itself (the fastest algorithm and its complexity) and the
comment's guess that a divide-and-conquer greedy construction is nearly optimal.
-/

namespace OMA.S_mo_266591

/-- In a finite graph of maximum degree at most 3, if every vertex is reached from `v` by a
walk of length at most `D`, then there are at most `∑_{i=0}^{D} 3^i` vertices. -/
theorem main :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (D : ℕ) (v : V), (∀ w, G.degree w ≤ 3) → (∀ w, ∃ p : G.Walk v w, p.length ≤ D) →
        Fintype.card V ≤ ∑ i ∈ Finset.range (D + 1), 3 ^ i := by
  sorry

end OMA.S_mo_266591
