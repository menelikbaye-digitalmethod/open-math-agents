import Mathlib

/-!
# Multidigraphs with the degree profile of a symmetric binary operation

Source: https://mathoverflow.net/questions/27217
Credit: @marcusbuffett

Question (MathOverflow 27217, 2010). A symmetric function `f : X × X → X` on a set of `n`
elements gives a multidigraph with `n` object nodes and `n(n+1)/2` argument nodes: each object
node has `n + 1` out-arrows, and each argument node has exactly 2 in-arrows and 1 out-arrow.
Conversely, take any multidigraph on `N = n(n+3)/2` nodes with property P: `n` of the nodes
(the object nodes) have `n + 1` out-arrows each, and the other `n(n+1)/2` nodes (the argument
nodes) have exactly 2 in-arrows and 1 out-arrow each. The asker asks whether such a
multidigraph can be shown to be bipartite, in the sense that every arrow goes from an object
node to an argument node or from an argument node to an object node.

`main` states the affirmative answer.

Conventions:
* A multidigraph on the nodes `Fin N` is a function `E : Fin N → Fin N → ℕ`, where `E u v` is
  the number of arrows from `u` to `v` (loops allowed).
* The object nodes form a set `O` of `n` nodes; all other nodes are argument nodes.
* Out-arrows of `v` are counted by `∑ w, E v w` and in-arrows by `∑ u, E u v`.
-/

namespace OMA.S_mo_27217

/-- Every multidigraph with property P is bipartite between its object and argument nodes. -/
theorem main : ∀ (n : ℕ) (E : Fin (n * (n + 3) / 2) → Fin (n * (n + 3) / 2) → ℕ)
    (O : Finset (Fin (n * (n + 3) / 2))), O.card = n →
    (∀ v ∈ O, ∑ w, E v w = n + 1) →
    (∀ v ∉ O, ∑ u, E u v = 2 ∧ ∑ w, E v w = 1) →
    ∀ u v, 0 < E u v → (u ∈ O ↔ v ∉ O) := by
  sorry

end OMA.S_mo_27217
