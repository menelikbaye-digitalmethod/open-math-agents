import Mathlib

/-!
# Sequence of formulae and limit objects

Source: https://mathoverflow.net/questions/254454
Credit: @marcusbuffett
-/

namespace OMA.S_mo_254454

open scoped BigOperators

open Filter Topology

/-- This graph formula is local on the open graph ball of radius two. -/
def AtMostOneNeighbor {V : Type*} (G : SimpleGraph V) (x : V) : Prop :=
  ∀ y z, G.Adj x y → G.Adj x z → y = z

/-- Eventual closed tests pass to a limit in any topological space. For
locally rooted graph tests, it matters which portion of the graph is
tested. The constant sequence at the three-vertex path is a counterexample
to passing from tests on a fixed root ball to tests at every vertex. -/
theorem main :
    (∀ (X : Type*) [TopologicalSpace X] (x : ℕ → X) (x₀ : X)
      (P : ℕ → Set X), Tendsto x atTop (𝓝 x₀) →
      (∀ i, IsClosed (P i)) → (∀ i, ∀ j ≥ i, x j ∈ P i) → ∀ i, x₀ ∈ P i) ∧
    (∀ (V : Type*) (G : SimpleGraph V) (v : V),
      AtMostOneNeighbor G v ↔ AtMostOneNeighbor (G.induce (G.ball v 2))
        ⟨v, G.mem_ball_self (by decide)⟩) ∧
    (∃ (G : SimpleGraph (Fin 3)) (r : Fin 3) (R : ℕ),
      G.Connected ∧ 0 < R ∧
      (∀ v ∈ G.ball r R, AtMostOneNeighbor G v) ∧
      ∃ v, ¬ AtMostOneNeighbor G v) := by
  sorry

end OMA.S_mo_254454
