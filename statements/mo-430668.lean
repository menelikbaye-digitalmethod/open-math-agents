import Mathlib

namespace OMA.S_mo_430668

/-- Source: https://mathoverflow.net/questions/430668
On the chart a ≠ 0, the three relations defining the affine scheme give
c = a(b/a)² and d = a(b/a)³. Conversely the parameterization
(a,at,at²,at³) satisfies all three relations over any field. This is a
coordinate-chart calculation; it does not identify the blow-up. -/
theorem main : ∀ (K : Type) [Field K],
    (∀ a b c d : K, a ≠ 0 → a*c = b^2 → a*d = b*c →
      c = a*(b/a)^2 ∧ d = a*(b/a)^3) ∧
    (∀ a t : K, a*(a*t^2) = (a*t)^2 ∧
      (a*t)*(a*t^3) = (a*t^2)^2 ∧ a*(a*t^3) = (a*t)*(a*t^2)) := by
  sorry

end OMA.S_mo_430668
