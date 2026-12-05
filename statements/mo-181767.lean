import Mathlib.Combinatorics.SimpleGraph.StronglyRegular
import Mathlib.Data.ZMod.Defs
import Mathlib.Data.Fin.VecNotation

/-!
# What do we know about isospectral Cayley graphs?

Source: https://mathoverflow.net/questions/181767
Credit: @yhay81

In the comments, Ken W. Smith gives an example of a graph that is a Cayley graph of many
different groups: take the elementary abelian group `G` of order 16, viewed as the binary
quadruples `(ℤ/2)^4`, and the connection set `S = {1000, 0100, 0010, 0001, 1111}` (in a
correction he removes the identity `0000` from `S` to avoid loops). He states that the Cayley
graph `Γ(G, S)` is a `(16, 5, 0, 2)` strongly regular graph. That claim is formalized here:
the graph on `(ℤ/2)^4` in which `u` and `v` are adjacent when `u - v ∈ S` has 16 vertices,
is regular of degree 5, adjacent vertices have no common neighbour, and distinct non-adjacent
vertices have exactly 2 common neighbours (Mathlib's `SimpleGraph.IsSRGWith 16 5 0 2`).

Not stated here: his further claim that twelve different groups act sharply transitively on
this graph, and the questions themselves, about isospectral Cayley graphs of infinite groups.
-/

namespace OMA.S_mo_181767

/-- The connection set `S = {1000, 0100, 0010, 0001, 1111}` in `(ℤ/2)^4`. -/
def S : Finset (Fin 4 → ZMod 2) :=
  {![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1], ![1, 1, 1, 1]}

/-- The Cayley graph `Γ((ℤ/2)^4, S)`: distinct `u` and `v` are adjacent when `u - v ∈ S` or
`v - u ∈ S` (in `(ℤ/2)^4` the two conditions agree, since every element is its own negative). -/
def cayley : SimpleGraph (Fin 4 → ZMod 2) :=
  SimpleGraph.fromRel fun u v => u - v ∈ S

instance : DecidableRel cayley.Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧ (u - v ∈ S ∨ v - u ∈ S)))

/-- `Γ((ℤ/2)^4, S)` is a `(16, 5, 0, 2)` strongly regular graph. -/
theorem main : cayley.IsSRGWith 16 5 0 2 := by
  sorry

end OMA.S_mo_181767
