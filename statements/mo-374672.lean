import Mathlib
/-! # Deriving (Gaussian) curvature bounds from bounds on the metric
https://mathoverflow.net/questions/374672

Necessary specialization of the proposed implication (without any extra smallness or inverse metric bound) to homothetic round spheres. Write g = R² a h for h unit round. In the reference metric operator norm the normalized metric error is |a-1| at every order, since all positive covariant derivatives vanish. The sphere has radius R√a, hence curvature 1/(R² a). A bound independent of a must in particular work with the identity as the metric-side control function and the same M at all orders.
-/
namespace OMA.S_mo_374672
theorem main : ∃ F : ℝ → ℝ, Continuous F ∧ Monotone F ∧ (∀ x, 0 ≤ F x) ∧
  ∀ R a M : ℝ, 0 < R → 0 < a → 0 ≤ M → |a-1| ≤ M/R →
   |1/(R^2*a) - 1/R^2| ≤ F M/R^3 := by sorry
end OMA.S_mo_374672
