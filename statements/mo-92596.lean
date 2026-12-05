import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Image
import Mathlib.Logic.Equiv.Defs

/-!
# Perfect matching in a vertex-transitive hypergraph

Source: https://mathoverflow.net/questions/92596

The question considers a vertex-transitive hypergraph whose vertex set is partitioned into
parts `V_1, …, V_r` so that every edge has exactly one vertex in each part, and asks which
reasonable conditions guarantee a perfect matching; the example of a reasonable condition it
gives is that the hypergraph is non-empty. For `r = 2` (vertex-transitive bipartite graphs)
non-emptiness suffices by Hall's theorem.

Stated here is the claim that non-emptiness suffices for every `r`, for hypergraphs whose
parts are copies of one finite set `V`: the vertices are the pairs `(i, v)` with `i : Fin r`
and `v : V`, an edge is given by a choice `e : Fin r → V` of one vertex in each part, and a
symmetry is a permutation of the vertices that maps the vertex set of every edge onto the
vertex set of an edge.
-/

namespace OMA.S_mo_92596

/-- The vertex set `{(i, e i)}` of the edge given by `e`. -/
def edgeVerts {r : ℕ} {V : Type} [DecidableEq V] (e : Fin r → V) : Finset (Fin r × V) :=
  Finset.univ.image fun i => (i, e i)

/-- `σ` maps the vertex set of every edge in `E` onto the vertex set of an edge in `E`. -/
def IsSymmetry {r : ℕ} {V : Type} [DecidableEq V] (E : Set (Fin r → V))
    (σ : Equiv.Perm (Fin r × V)) : Prop :=
  ∀ e ∈ E, ∃ e' ∈ E, (edgeVerts e).image σ = edgeVerts e'

/-- The symmetries act transitively on the vertices. -/
def VertexTransitive {r : ℕ} {V : Type} [DecidableEq V] (E : Set (Fin r → V)) : Prop :=
  ∀ x y : Fin r × V, ∃ σ : Equiv.Perm (Fin r × V), IsSymmetry E σ ∧ σ x = y

/-- A set of edges covering every vertex exactly once. -/
def HasPerfectMatching {r : ℕ} {V : Type} (E : Set (Fin r → V)) : Prop :=
  ∃ M ⊆ E, ∀ x : Fin r × V, ∃! e, e ∈ M ∧ e x.1 = x.2

theorem main :
    ∀ (r : ℕ) (V : Type) [Fintype V] [DecidableEq V] (E : Set (Fin r → V)),
      E.Nonempty → VertexTransitive E → HasPerfectMatching E := by
  sorry

end OMA.S_mo_92596
