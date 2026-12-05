import Mathlib

/-! # An induced claw gives a lower bound on graph sphericity
Source: https://mathoverflow.net/questions/439135

For the class of finite graphs containing an induced claw, sphericity is
at least two: no injective threshold-distance realization in the real line
exists. A zero-dimensional realization is excluded as well, since a claw
has distinct vertices. The threshold uses the strict inequality in the source.
-/
namespace OMA.S_mo_439135

theorem main :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    ∀ (c a b d : V),
    a ≠ b → a ≠ d → b ≠ d →
    G.Adj c a → G.Adj c b → G.Adj c d →
    ¬ G.Adj a b → ¬ G.Adj a d → ¬ G.Adj b d →
    ¬ ∃ (f : V → ℝ) (r : ℝ), Function.Injective f ∧ 0 < r ∧
      ∀ u v, u ≠ v → (G.Adj u v ↔ dist (f u) (f v) < r) := by
  sorry

end OMA.S_mo_439135
