import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Finset.SymmDiff

/-!
# The uniform odd and even subgraph of ℤ²

Source: https://mathoverflow.net/questions/464445
Credit: @yhay81

The question defines the uniform even (odd) subgraph of a finite graph `G = (V, E)` as the
uniform measure on the spanning subgraphs `(V, E')`, `E' ⊆ E`, in which every vertex has even
(odd) degree, and then passes to `ℤ²`. Along the way it notes two finite facts: the even
subgraphs form a subgroup of the group of spanning subgraphs under symmetric difference (with
the empty subgraph in it), and if `(V, E_odd)` is one odd subgraph, the uniform odd subgraph is
obtained from a uniform even subgraph `η` as `E_odd △ η`.

These finite facts are stated here, for every finite simple graph, with a spanning subgraph
given by its edge set `F ⊆ E` and the degree of `v` in it counted as the number of edges of
`F` that contain `v`: the empty set is even, even edge sets are closed under symmetric
difference, and for an odd edge set `O` the map `F ↦ O △ F` is a bijection from the even edge
sets onto the odd ones (so it carries the uniform measure on the first to the uniform measure
on the second).

Not stated here: the infinite-volume constructions on `ℤ²` (weak limits, Haar measure) and the
question's questions about them.
-/

namespace OMA.S_mo_464445

/-- The degree of `v` in the spanning subgraph with edge set `F`. -/
def deg {V : Type} [DecidableEq V] (F : Finset (Sym2 V)) (v : V) : ℕ :=
  (F.filter (fun e => v ∈ e)).card

/-- `F` is the edge set of an even spanning subgraph of `G`. -/
def IsEvenSub {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : Finset (Sym2 V)) : Prop :=
  F ⊆ G.edgeFinset ∧ ∀ v, Even (deg F v)

/-- `F` is the edge set of an odd spanning subgraph of `G`. -/
def IsOddSub {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : Finset (Sym2 V)) : Prop :=
  F ⊆ G.edgeFinset ∧ ∀ v, Odd (deg F v)

/-- Even edge sets contain `∅` and are closed under `△`; for an odd `O`, `F ↦ O △ F` is a
bijection from the even edge sets onto the odd edge sets. -/
theorem main :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      IsEvenSub G ∅ ∧
        (∀ A B, IsEvenSub G A → IsEvenSub G B → IsEvenSub G (symmDiff A B)) ∧
        ∀ O, IsOddSub G O →
          Set.BijOn (fun F => symmDiff O F) {F | IsEvenSub G F} {F | IsOddSub G F} := by
  sorry

end OMA.S_mo_464445
