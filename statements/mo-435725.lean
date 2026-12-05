import Mathlib

/-!
# Reduced-cost edge elimination for symmetric travelling-salesperson tours

Source: https://mathoverflow.net/questions/435725/traveling-salesperson-problem-algorithm
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

We verify a sufficient condition for safely eliminating an edge.
Vertex potentials lower-bound edge weights by the sum of the two
endpoint potentials. A reduced cost above the gap to a known tour
upper bound excludes that edge. The result applies to Hamilton
cycles by using their successor permutations.
-/

namespace OMA.S_mo_435725

theorem main : ∀ {V : Type} [Fintype V] (D : V → V → ℝ) (hD : ∀ x y, D x y = D y x) (p : V → ℝ) (hp : ∀ x y, p x + p y ≤ D x y) (U : ℝ) (u v : V) (hgap : U - 2 * (∑ x, p x) < D u v - p u - p v),
    ∀ σ : Equiv.Perm V, (∑ x, D x (σ x)) ≤ U → σ u ≠ v ∧ σ v ≠ u := by
  sorry

end OMA.S_mo_435725
