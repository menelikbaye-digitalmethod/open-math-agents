import Mathlib

/-!
# A disconnected superset of a connected subgraph

The question asserts that a superset of a connected subgraph is connected.
For the connected path on three vertices, the singleton subgraph at 0 is
connected, but the induced subgraph on the larger vertex set {0,2} is not
preconnected. This disproves that assertion under the induced-subgraph reading.

Source: https://mathoverflow.net/questions/78973
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_78973

theorem main : (SimpleGraph.pathGraph 3).Connected ∧
    ((SimpleGraph.pathGraph 3).singletonSubgraph 0).Connected ∧
    ¬ ((SimpleGraph.pathGraph 3).induce ({0, 2} : Set (Fin 3))).Preconnected := by sorry

end OMA.S_mo_78973