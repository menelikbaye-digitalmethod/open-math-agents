import Mathlib

namespace OMA.S_mo_275590

/-- Source: https://mathoverflow.net/questions/275590
For the Euclidean plane, the squared distance to the origin is smooth and
its gradient is nonzero on every positive-radius level set. This is the
regular-value calculation for circles; the manifold structure of the level
set and the general Riemannian question are not formalized. -/
theorem main :
    ContDiff ℝ ⊤ (fun p : ℝ × ℝ => p.1^2 + p.2^2) ∧
    (∀ x y : ℝ, HasDerivAt (fun u : ℝ => u^2 + y^2) (2*x) x ∧
      HasDerivAt (fun v : ℝ => x^2 + v^2) (2*y) y) ∧
    (∀ x y r : ℝ, 0 < r → x^2 + y^2 = r^2 → 2*x ≠ 0 ∨ 2*y ≠ 0) := by
  sorry

end OMA.S_mo_275590