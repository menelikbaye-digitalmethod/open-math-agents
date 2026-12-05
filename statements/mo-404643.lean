import Mathlib

/-!
# Decomposing a regular graph into copies of a fixed tree

Source: https://mathoverflow.net/questions/404643

If G is finite and 2k-regular and its girth is larger than the diameter
of a k-edge tree T, then G decomposes into edge-disjoint copies of T.
The copies need not be induced. Infinite girth is allowed.
-/
namespace OMA.S_mo_404643

open SimpleGraph

theorem main : ∀ (V W : Type) [Fintype V] [Fintype W]
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : SimpleGraph W) (k : ℕ),
    T.IsTree → T.edgeSet.ncard = k → (∀ v, G.degree v = 2*k) →
    (∀ u w : W, (T.dist u w : ℕ∞) < G.egirth) →
    ∃ f : V → W → V,
      (∀ a, Function.Injective (f a) ∧ ∀ u w, T.Adj u w → G.Adj (f a u) (f a w)) ∧
      ∀ e ∈ G.edgeSet, ∃! p : V × T.edgeSet, (p.2.val.map (f p.1)) = e := by
  sorry

end OMA.S_mo_404643
