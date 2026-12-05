import Mathlib

/-!
# A locally compact group with a distal compact metric flow
Source: https://mathoverflow.net/questions/107876

The question asks whether a locally compact group acting distally on a compact
metric space has to be σ-compact. We include a faithful action and a nonempty
compact metric space. Distality means distinct points stay a uniformly
positive distance apart under all group elements.
-/

namespace OMA.S_mo_107876

theorem main :
    ∀ (G X : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : MetricSpace X)
      (_ : MulAction G X), IsTopologicalGroup G → LocallyCompactSpace G →
      Nonempty X → CompactSpace X → ContinuousSMul G X → FaithfulSMul G X →
      (∀ x y : X, x ≠ y → ∃ ε : ℝ, 0 < ε ∧ ∀ g : G, ε ≤ dist (g • x) (g • y)) →
      SigmaCompactSpace G := by
  sorry

end OMA.S_mo_107876
