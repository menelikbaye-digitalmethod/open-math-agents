import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.LocallyClosed
import Mathlib.Topology.Compactness.LocallyCompact

/-!
# Corresponding analogy for local compactness in algebraic geometry?

Source: https://mathoverflow.net/questions/232650
Credit: @yhay81

The question asks what the algebro-geometric analogue of local compactness is. A comment
answers that among the Zariski-constructible subsets of a complex variety, the ones that are
locally compact in the ordinary topology are the Zariski locally closed ones, and gives the
example `S = {(x, y) : x ≠ 0 ∨ y = 0}` in `ℂ²`: it is not locally closed, and the
corresponding set of complex points is not locally compact.

Stated here is that example, with `ℂ × ℂ` carrying its ordinary (product) topology:

* `S` is not locally closed in the ordinary topology. Since Zariski-open and Zariski-closed
  sets are open and closed in the ordinary topology, this implies that `S` is not Zariski
  locally closed, as the comment says (the Zariski topology itself is not defined here);
* the subspace `S` of `ℂ × ℂ` is not locally compact.

Not stated here: the soft question itself, and the comment's general claim about all
constructible sets.
-/

namespace OMA.S_mo_232650

/-- The comment's example `{(x, y) : x ≠ 0 ∨ y = 0}` in `ℂ²`. -/
def S : Set (ℂ × ℂ) := {p | p.1 ≠ 0 ∨ p.2 = 0}

theorem main : ¬ IsLocallyClosed S ∧ ¬ LocallyCompactSpace S := by
  sorry

end OMA.S_mo_232650
