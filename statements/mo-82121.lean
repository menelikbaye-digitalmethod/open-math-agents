import Mathlib

/-!
# representing vine copulas

Source: https://mathoverflow.net/questions/82121 (kjetil b halvorsen, 28 November 2011)
Credit: @sobrien032

“Is it possible to use every possible spanning tree to generate a valid vine?”

`main` states the affirmative answer.

Conventions:
* The `n` variable labels are `Fin n`. A spanning tree on these labels is a `SimpleGraph`
  on all of `Fin n` satisfying `IsTree`. If a host graph is supplied, its spanning tree
  already has this full vertex set. Every labeled tree can itself be used as a host graph.
* A valid vine is read as a regular vine. Its `n - 1` levels are trees and its first tree
  is the supplied tree itself. At each following level the vertex type is exactly the
  preceding tree's `edgeSet`. Requiring the next tree to be a subgraph of the preceding
  tree's `lineGraph` imposes the proximity condition. Adjacent vertices must represent
  edges that share an endpoint in the preceding tree. `HasRegularVine` encodes existence
  of the entire sequence by recursion on the number of levels.
* For `n = 2` the input tree is the only level. For `n = 1` the singleton input label
  has an empty vine, with no tree levels. For `n = 0` Mathlib has no tree on the empty
  vertex type because a connected graph must have a vertex.
* The density and copula factors explain the motivation for the graph question. The
  question asks whether the vine can start with the given tree. The request for ideas
  and the author's account of their search do not add mathematical conditions.
-/

namespace OMA.S_mo_82121

universe u

/-- Existence of a regular vine of the given length starting from the supplied tree. -/
def HasRegularVine : ℕ → {V : Type u} → SimpleGraph V → Prop
  | 0, _, _ => True
  | 1, _, T => T.IsTree
  | k + 2, _, T =>
    T.IsTree ∧ ∃ U : SimpleGraph T.edgeSet, U ≤ T.lineGraph ∧ HasRegularVine (k + 1) U

/-- Every spanning tree on `n` variable labels extends to a regular vine. -/
theorem main : ∀ (n : ℕ) (T : SimpleGraph (Fin n)), T.IsTree → HasRegularVine (n - 1) T := by
  sorry

end OMA.S_mo_82121
