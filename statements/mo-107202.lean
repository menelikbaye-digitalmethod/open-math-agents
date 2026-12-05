import Mathlib

/-!
# Minimum spanning trees in a random graph on arbitrary plane points

Source: https://mathoverflow.net/questions/107202
Credit: @evstki

The proposed fixed-factor high-probability bound fails even for distinct
collinear points. For every fixed factor, a positive fraction of the labelled
graphs are connected and have minimum spanning tree weight above that factor
times the complete-graph optimum, uniformly for all sufficiently large orders.
Uniform sampling of labelled simple graphs is precisely G(n,1/2).
-/

namespace OMA.S_mo_107202

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The Euclidean edge length, counting each unordered edge once. -/
noncomputable def weight {n : ℕ} (p : Fin n → Plane) (G : SimpleGraph (Fin n)) : ℝ := by
  classical
  exact ∑ i : Fin n, ∑ j : Fin n, if i < j ∧ G.Adj i j then dist (p i) (p j) else 0

/-- For a positive factor this compares the two minima. A complete-graph
spanning tree witnesses the comparison against every spanning tree of G. -/
def expensive {n : ℕ} (a : ℝ) (p : Fin n → Plane) (G : SimpleGraph (Fin n)) : Prop :=
  G.Connected ∧ ∃ B : SimpleGraph (Fin n), B.IsTree ∧
    ∀ T : SimpleGraph (Fin n), T ≤ G → T.IsTree → a * weight p B < weight p T

theorem main : ∀ a : ℝ, 0 < a →
    ∃ C N : ℕ, 0 < C ∧ ∀ n : ℕ, N ≤ n →
      ∃ p : Fin n → Plane, Function.Injective p ∧ (∀ i, p i 1 = 0) ∧
        Nat.card (SimpleGraph (Fin n)) ≤
          C * Nat.card {G : SimpleGraph (Fin n) // expensive a p G} := by
  sorry

end OMA.S_mo_107202
