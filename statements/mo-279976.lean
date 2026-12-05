import Mathlib

namespace OMA.S_mo_279976

/--
# Properties that are between intrinsic and extrinsic in Riemannian geometry
Source: https://mathoverflow.net/questions/279976

Diameter is a metric invariant but is not locally determined. Open intervals,
with their Euclidean Riemannian length metric, give a general family of examples:
any two have isometric neighborhoods at every pair of points, while their
diameters are their lengths and can differ. The local isometries below are
translations of ambient balls contained in the respective intervals.
-/
theorem main :
    (∀ {α β : Type} [PseudoMetricSpace α] [PseudoMetricSpace β]
      (e : α ≃ᵢ β), Metric.diam (Set.univ : Set α) = Metric.diam (Set.univ : Set β)) ∧
    (∀ a b c d : ℝ, a < b → c < d →
      (∀ x ∈ Set.Ioo a b, ∀ y ∈ Set.Ioo c d,
        ∃ r : ℝ, 0 < r ∧ Metric.ball x r ⊆ Set.Ioo a b ∧
          Metric.ball y r ⊆ Set.Ioo c d ∧
          Isometry (fun z : ℝ => z + (y - x)) ∧
          (fun z : ℝ => z + (y - x)) '' Metric.ball x r = Metric.ball y r) ∧
      Metric.diam (Set.Ioo a b) = b - a ∧
      Metric.diam (Set.Ioo c d) = d - c ∧
      (b - a ≠ d - c → Metric.diam (Set.Ioo a b) ≠ Metric.diam (Set.Ioo c d))) := by
  sorry

end OMA.S_mo_279976
