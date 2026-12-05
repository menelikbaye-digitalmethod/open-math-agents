import Mathlib

/-!
# Extremal regular bipartite directed graph

Source: https://mathoverflow.net/questions/498438

The original question first asks whether the edge-count bound is always
attained. Its answers include a disjoint counterexample to that first
assertion. This statement is the explicit follow-up about a regular
bipartite graph with the two part sizes both equal to `2^(d-1)`.
Requiring the graph to be the hypercube itself is a separate question.
The range for the positive threshold is `1 ≤ k ≤ d`.
-/

namespace OMA.S_mo_498438

open Finset

/-- An orientation gives each edge exactly one direction and uses no nonedge. -/
structure IsOrientationFor {V : Type} (G : SimpleGraph V) (arc : V → V → Bool) : Prop where
  support : ∀ {u v}, arc u v = true → G.Adj u v
  alternate : ∀ {u v}, G.Adj u v → arc u v = !arc v u

def orientationInDegree {V : Type} [Fintype V] (arc : V → V → Bool) (v : V) : ℕ :=
  (univ.filter (fun u => arc u v = true)).card

theorem main :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (d k : ℕ),
      1 ≤ k → k ≤ d → (∀ v, G.degree v = d) →
      ∀ color : V → Bool,
        (∀ ⦃u v⦄, G.Adj u v → color u ≠ color v) →
        (∀ c : Bool, (univ.filter (fun v => color v = c)).card = 2 ^ (d - 1)) →
        ∃ arc : V → V → Bool, IsOrientationFor G arc ∧
          (univ.filter (fun v => k ≤ orientationInDegree arc v)).card =
            min (G.edgeFinset.card / k) (Fintype.card V) := by
  sorry

end OMA.S_mo_498438
