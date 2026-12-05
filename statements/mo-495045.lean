import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Lewin's dilogarithm formula for `Li₂(r * e^(π i / 6))`

Source: https://mathoverflow.net/questions/495045

The question asks for a derivation of Lewin's dilogarithm identity (from *The Structural
Properties of Polylogarithms*):
  `- Re(Li₂((√3/2 + i/2) r)) + (1/12) Li₂(-(r / (√3 - r))³)`
    `- (3/4) Li₂(-r / (√3 - r)) + (1/4) Li₂(r (√3 - r)) = 0`
and mentions the classical cubic identity
  `- Li₂(r) + (1/3) Li₂(r³) - 2 Re(Li₂(r e^(2πi/3))) = 0`.

We formalize both identities in their integral (analytic continuation) form on their full real
domains (`r < √3` and `r < 1`, respectively, which in particular includes `r = 1` for Lewin's
formula) as well as directly in terms of the complex dilogarithm power series
`Li₂(z) = ∑' n, z^(n+1) / (n+1)²` on the open real intervals where all participating series
converge absolutely (`(√3 - √7) / 2 < r < √3 / 2` and `|r| < 1`, respectively).
-/

namespace OMA.S_mo_495045

/-- The real dilogarithm `Li₂(x) = -∫₀ˣ log(1 - t) / t dt`, valid for `x < 1`. -/
noncomputable def dilogReal (x : ℝ) : ℝ :=
  -∫ t in (0 : ℝ)..x, Real.log (1 - t) / t

/-- The real part of the dilogarithm at angle `π / 6`,
`Re(Li₂(r e^(iπ/6))) = -(1/2) ∫₀ʳ log(1 - √3 t + t²) / t dt`, valid for all `r : ℝ`. -/
noncomputable def dilogRePi6 (r : ℝ) : ℝ :=
  -(1 / 2) * ∫ t in (0 : ℝ)..r, Real.log (1 - Real.sqrt 3 * t + t ^ 2) / t

/-- The real part of the dilogarithm at angle `2π / 3`,
`Re(Li₂(r e^(2πi/3))) = -(1/2) ∫₀ʳ log(1 + t + t²) / t dt`, valid for all `r : ℝ`. -/
noncomputable def dilogRe2Pi3 (r : ℝ) : ℝ :=
  -(1 / 2) * ∫ t in (0 : ℝ)..r, Real.log (1 + t + t ^ 2) / t

/-- The complex dilogarithm power series `Li₂(z) = ∑_{n=0}^∞ z^(n+1) / (n+1)²`
on the disk of convergence `‖z‖ < 1`. -/
noncomputable def dilogC (z : ℂ) : ℂ :=
  ∑' n : ℕ, z ^ (n + 1) / ((n + 1 : ℂ) ^ 2)

theorem main :
    (∀ r : ℝ, r < Real.sqrt 3 →
      -dilogRePi6 r
        + (1 / 12) * dilogReal (-((r / (Real.sqrt 3 - r)) ^ 3))
        - (3 / 4) * dilogReal (-r / (Real.sqrt 3 - r))
        + (1 / 4) * dilogReal (r * (Real.sqrt 3 - r)) = 0) ∧
    (∀ r : ℝ, (Real.sqrt 3 - Real.sqrt 7) / 2 < r → r < Real.sqrt 3 / 2 →
      (-dilogC (((Real.sqrt 3 : ℂ) / 2 + Complex.I / 2) * (r : ℂ))
        + (1 / 12 : ℂ) * dilogC ((-((r / (Real.sqrt 3 - r)) ^ 3) : ℝ))
        - (3 / 4 : ℂ) * dilogC ((-r / (Real.sqrt 3 - r) : ℝ))
        + (1 / 4 : ℂ) * dilogC ((r * (Real.sqrt 3 - r) : ℝ))).re = 0) ∧
    (∀ r : ℝ, r < 1 →
      -dilogReal r + (1 / 3) * dilogReal (r ^ 3) - 2 * dilogRe2Pi3 r = 0) ∧
    (∀ r : ℝ, |r| < 1 →
      (-dilogC (r : ℂ)
        + (1 / 3 : ℂ) * dilogC ((r ^ 3 : ℝ))
        - 2 * dilogC ((r : ℂ) * Complex.exp (2 * Real.pi * Complex.I / 3))).re = 0) := by
  sorry

end OMA.S_mo_495045
