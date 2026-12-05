import Mathlib

/-!
# The graph of 3-cliques is isomorphic to the graph itself: the example of the question

Given a graph G, the 3-clique graph H has as vertices the 3-cliques of G, two of them adjacent
when their vertex sets meet in exactly 2 = 3 - 1 vertices. The question's example is the graph
G on the six vertices 1, ..., 6 formed by the 3-cliques {1,2,3} and {4,5,6} and the 4-clique
{2,3,4,5} (here the vertices are `0, ..., 5`, shifted by one).

This formalizes only that example: G has exactly 6 three-cliques, and H is isomorphic to G.
The general question (when is H isomorphic to G?) is not formalized.

Source: https://mathoverflow.net/questions/236514

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_236514

/-- The graph on `Fin 6` (vertices `1..6` shifted to `0..5`) which is the union of the cliques
`{0,1,2}`, `{3,4,5}` and `{1,2,3,4}`. -/
def G : SimpleGraph (Fin 6) :=
  SimpleGraph.fromRel fun a b =>
    ((a : ℕ) ≤ 2 ∧ (b : ℕ) ≤ 2) ∨ (3 ≤ (a : ℕ) ∧ 3 ≤ (b : ℕ)) ∨
      (1 ≤ (a : ℕ) ∧ (a : ℕ) ≤ 4 ∧ 1 ≤ (b : ℕ) ∧ (b : ℕ) ≤ 4)

instance : DecidableRel G.Adj := by unfold G; infer_instance

/-- The set of `3`-cliques of `G`, as vertex sets. -/
def C3 : Finset (Finset (Fin 6)) :=
  (Finset.univ.powersetCard 3).filter fun s => ∀ a ∈ s, ∀ b ∈ s, a ≠ b → G.Adj a b

/-- The clique graph: two `3`-cliques are adjacent when their vertex sets meet in `3 - 1 = 2`
vertices. -/
def H : SimpleGraph C3 :=
  SimpleGraph.fromRel fun c d => (c.1 ∩ d.1).card = 2

theorem main : C3.card = 6 ∧ Nonempty (G ≃g H) := by sorry

end OMA.S_mo_236514
