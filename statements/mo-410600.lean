import Mathlib

/-!
# A cubic analogue of the sine product

Source: https://mathoverflow.net/questions/410600
Credit: @jarrettbranch

For `f(x) = ∏_{n≥1} (1 + x^3/n^3)` (whose Taylor coefficients are the elementary symmetric
functions of `1/n^3`), the asker guesses: *`f(x) = 1/(Γ(1+x) Γ(1+ωx) Γ(1+ω^2 x))`, where
`ω = exp(2πi/3)`*.

Conventions:
* `x` ranges over `ℂ`; the infinite product is the limit of the partial products `∏_{n=1}^N`.
  `Γ` is `Complex.Gamma`, which vanishes at the poles in Mathlib's convention, so at the zeros of
  `f` both sides are `0` (`0⁻¹ = 0`).
* `main` states the guessed identity.
-/

namespace OMA.S_mo_410600

open Filter Topology

/-- The identity guessed in mo-410600. -/
theorem main : ∀ x : ℂ,
    Tendsto (fun N : ℕ => ∏ n ∈ Finset.Icc 1 N, (1 + x ^ 3 / (n : ℂ) ^ 3)) atTop
      (𝓝 (Complex.Gamma (1 + x) *
        Complex.Gamma (1 + Complex.exp (2 * Real.pi * Complex.I / 3) * x) *
        Complex.Gamma (1 + Complex.exp (2 * Real.pi * Complex.I / 3) ^ 2 * x))⁻¹) := by
  sorry

end OMA.S_mo_410600
