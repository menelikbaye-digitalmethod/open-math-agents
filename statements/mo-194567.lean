import Mathlib

/-!
# Neighborhoods in the proposed strongly regular graph

The question observes that in a strongly regular graph with parameters
(76,30,8,14), the graph induced by any vertex neighborhood has 30 vertices
and is 8-regular. This formalizes that observation for any such graph.

Source: https://mathoverflow.net/questions/194567
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_194567

theorem main : ∀ (V : Type*) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj], G.IsSRGWith 76 30 8 14 →
    ∀ v : V, Fintype.card (G.neighborSet v) = 30 ∧
      ∀ w : G.neighborSet v, (G.induce (G.neighborSet v)).degree w = 8 := by sorry

end OMA.S_mo_194567