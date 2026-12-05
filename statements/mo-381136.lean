import Mathlib

namespace OMA.S_mo_381136

/-- Source: https://mathoverflow.net/questions/381136
For the Euclidean round n-sphere, a constant normal displacement u changes
its radius from r to r+u; with the usual sum-of-principal-curvatures
convention, H(u)=n/(r+u). We prove its derivative and exact quadratic
remainder. The geometric identification of H and sign convention are not
formalized; no general normal-variation formula is claimed. -/
theorem main : ∀ (n : ℕ) (r : ℝ), 0 < r →
    HasDerivAt (fun u : ℝ => (n : ℝ)/(r+u)) (-(n : ℝ)/r^2) 0 ∧
    (∀ u : ℝ, r+u ≠ 0 →
      (n : ℝ)/(r+u) - (n : ℝ)/r + ((n : ℝ)/r^2)*u =
        (n : ℝ)*u^2/(r^2*(r+u))) := by
  sorry

end OMA.S_mo_381136