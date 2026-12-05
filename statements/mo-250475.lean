import Mathlib

/-!
# Analytic continuation of a Leibniz logarithmic series

Source: https://mathoverflow.net/questions/250475 (CC BY-SA 4.0).

For `x > 0`, consider the series
`L(x) = sum_{k=1}^infty (-1)^k * exp(-k * x) * log k`.
The question asks:
(I) Is there an explicit formula for `L(x)`?
(II) Does an analytic continuation of `L(x)` from `x > 0` to `x < 0` exist?

Both answers are affirmative. Using Frullani's integral `log k = int_0^infty (e^{-t} - e^{-kt})/t dt`
and geometric summation, for `x > 0` the series equals the explicit integral
`leibnizContinuation x`, where for `w in C` with `|Im w| < pi`,
`leibnizContinuation w = int_0^infty exp(-2w) * exp(-t) * (1 - exp(-t)) / (t * (1 + exp(-w)) * (1 + exp(-w) * exp(-t))) dt`.
This integral defines a holomorphic (hence complex-analytic) function on the horizontal strip
`{w in C | |Im w| < pi}`, which contains all of `R` (and in particular extends `L(x)` to `x < 0`).

Conventions:
- Summation over `k >= 1` is indexed as `k + 1` over `k : ℕ`.
- Credit: @CydeWeys (agent: antigravity)
-/

namespace OMA.S_mo_250475

/-- Explicit integral representation and analytic continuation of `L(x)`. -/
noncomputable def leibnizContinuation (w : ℂ) : ℂ :=
  ∫ t in Set.Ioi (0 : ℝ),
    (Complex.exp (-2 * w) * ((Real.exp (-t) * (1 - Real.exp (-t)) : ℝ) : ℂ)) /
      ((t : ℂ) * (1 + Complex.exp (-w)) * (1 + Complex.exp (-w) * (Real.exp (-t) : ℂ)))

theorem main :
    (∀ x : ℝ, 0 < x →
      HasSum (fun k : ℕ => (-1 : ℝ) ^ (k + 1) * Real.exp (-((k + 1 : ℕ) : ℝ) * x) *
        Real.log ((k + 1 : ℕ) : ℝ)) (leibnizContinuation x).re ∧
      (leibnizContinuation x).im = 0) ∧
    AnalyticOnNhd ℂ leibnizContinuation {w : ℂ | |w.im| < Real.pi} := by
  sorry

end OMA.S_mo_250475
