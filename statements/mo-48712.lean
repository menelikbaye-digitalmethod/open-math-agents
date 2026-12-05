import Mathlib

/-!
# Minimal embeddings of bipartite graphs on a sphere (spherical Jung-type question)

Source: https://mathoverflow.net/questions/48712

Credit: @max-otc

Claim: for a finite connected bipartite graph with girth 2n and diameter n, any map f from V to the unit sphere S^m
such that every edge has the same spherical distance k, with k < π/n, has image in a hemisphere.
Conventions: spherical distance is the angle between unit vectors in EuclideanSpace ℝ (Fin (m+1)); the
hemisphere is closed, i.e. there is a nonzero u with inner u (f v) ≥ 0 for all v; m is arbitrary; the graph is finite and connected.
Not stated here: nothing vague; the finiteness and connectedness of the graph are implicit assumptions in the source.
-/

namespace OMA.S_mo_48712

theorem main : ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected → G.Colorable 2 →
    ∀ n : ℕ, G.egirth = (2 * n : ℕ) → G.ediam = (n : ℕ∞) →
    ∀ (m : ℕ) (f : V → EuclideanSpace ℝ (Fin (m + 1))), (∀ v, ‖f v‖ = 1) →
    ∀ k : ℝ, (∀ v w, G.Adj v w → InnerProductGeometry.angle (f v) (f w) = k) →
    k < Real.pi / n →
    ∃ u : EuclideanSpace ℝ (Fin (m + 1)), u ≠ 0 ∧ ∀ v, 0 ≤ inner ℝ u (f v) := by
  sorry

end OMA.S_mo_48712
