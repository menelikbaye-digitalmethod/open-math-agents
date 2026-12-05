import Mathlib

/-!
# When does the induced directed graph of a directed multigraph preserve information?

Source: https://mathoverflow.net/questions/141010

Let `G` be a directed multigraph, with loops and parallel edges allowed. Its induced directed
graph `H` (also called the line digraph of `G`) has the edges of `G` as its vertices, and an arc
from `v` to `w` exactly when the terminal vertex of `v` in `G` is the initial vertex of `w`.
The first question of the post asks: when `G` has no extremal vertices, is `G` recoverable
from `H`? Following the asker, an extremal vertex is a source or a sink, so the hypothesis is
that every vertex of `G` is the initial vertex of some edge and the terminal vertex of some
edge. This first question is the one stated here.

Formalization. A directed multigraph is a vertex type `V`, an edge type `E` and two maps
`s t : E → V` sending each edge to its initial and its terminal vertex. Having no extremal
vertices means that `s` and `t` are both surjective. For two such multigraphs `G = (V, E, s, t)`
and `G' = (V', E', s', t')`, an isomorphism of their induced directed graphs is a bijection
`φ : E ≃ E'` such that `t e = s f` holds exactly when `t' (φ e) = s' (φ f)` holds. Recoverable
is read in the strong form: every such `φ` comes from an isomorphism of the multigraphs, that is
there is a bijection `ψ : V ≃ V'` of the vertices with `ψ (s e) = s' (φ e)` and
`ψ (t e) = t' (φ e)` for every edge `e`, so that the pair `(ψ, φ)` is an isomorphism from `G`
to `G'` which induces `φ`. In particular, two multigraphs without extremal vertices whose
induced directed graphs are isomorphic are themselves isomorphic, so `H` determines `G` up to
isomorphism; the statement also says that `G` is rebuilt compatibly with any identification of
the induced graphs.

Not stated here: the second question of the post, whether forming the induced graph gives an
equivalence of categories between directed multigraphs and directed graphs without extremal
vertices. The post does not fix the morphisms of these categories, so it is not a precise
claim.
-/

namespace OMA.S_mo_141010

/-- A directed multigraph `(V, E, s, t)` with no sources and no sinks (`s` and `t` surjective)
is recovered from its induced directed graph: every isomorphism `φ` between the induced
directed graphs of two such multigraphs is induced by a bijection `ψ` of their vertices that
matches initial and terminal vertices along `φ`. -/
theorem main :
    ∀ (V E V' E' : Type) (s t : E → V) (s' t' : E' → V'),
      Function.Surjective s → Function.Surjective t →
      Function.Surjective s' → Function.Surjective t' →
      ∀ φ : E ≃ E', (∀ e f, t e = s f ↔ t' (φ e) = s' (φ f)) →
        ∃ ψ : V ≃ V', ∀ e, ψ (s e) = s' (φ e) ∧ ψ (t e) = t' (φ e) := by
  sorry

end OMA.S_mo_141010
