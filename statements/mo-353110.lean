import Mathlib

/-!
# The mean log distance from an interior point to an ellipse, along the eccentric anomaly

Source: https://mathoverflow.net/questions/353110
Credit: @jarrettbranch

*Conjecture. Let `f(r, α, p, θ) = ln((r sin α - sin θ)^2 (1-p)^2 + (r cos α - cos θ)^2 (1+p)^2)`.
Then for any real `|r| < 1`, `|p| < 1` and `α`, `∫_0^{2π} f(r, α, p, θ) dθ = 0`.* (The point
`((1-p) r sin α, (1+p) r cos α)` lies inside the ellipse with semi-axes `1 - p`, `1 + p`.)

Conventions:
* `ln` is `Real.log`; the argument of the logarithm is positive for `|r| < 1`, `|p| < 1`. The
  integral is the interval integral over `[0, 2π]`.
* `main` states the conjecture.
-/

namespace OMA.S_mo_353110

/-- The integrand `f(r, α, p, θ)`. -/
noncomputable def f (r α p θ : ℝ) : ℝ :=
  Real.log ((r * Real.sin α - Real.sin θ) ^ 2 * (1 - p) ^ 2 +
    (r * Real.cos α - Real.cos θ) ^ 2 * (1 + p) ^ 2)

/-- The conjecture of mo-353110. -/
theorem main : ∀ r α p : ℝ, |r| < 1 → |p| < 1 → ∫ θ in (0 : ℝ)..(2 * Real.pi), f r α p θ = 0 := by
  sorry

end OMA.S_mo_353110
