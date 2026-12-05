import Mathlib

/-!
# Monotonicity of logarithmic derivatives of modified Bessel functions in the order

For the modified Bessel functions of the first and second kind, `I_α(x)` and `K_α(x)`,
and for every `x > 0` and orders `0 ≤ α < β`:
1. `I'_α(x) / I_α(x) < I'_β(x) / I_β(x)` (strictly increasing in the order `α`), and
2. `K'_β(x) / K_β(x) < K'_α(x) / K_α(x)` (strictly decreasing in the order `α`).

Source: https://mathoverflow.net/questions/54206
-/

namespace OMA.S_mo_54206

/-- Modified Bessel function of the first kind `I_α(x)` (for `α ≥ 0`, `x > 0`). -/
noncomputable def besselI (α x : ℝ) : ℝ :=
  ∑' k : ℕ, (x / 2) ^ (α + 2 * (k : ℝ)) /
    ((k.factorial : ℝ) * Real.Gamma (α + (k : ℝ) + 1))

/-- Modified Bessel function of the second kind `K_α(x)` via Schläfli's integral representation
(for `x > 0`). -/
noncomputable def besselK (α x : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), Real.exp (-x * Real.cosh t) * Real.cosh (α * t)

theorem main :
    ∀ (α β x : ℝ), 0 ≤ α → α < β → 0 < x →
      deriv (besselI α) x / besselI α x < deriv (besselI β) x / besselI β x ∧
      deriv (besselK β) x / besselK β x < deriv (besselK α) x / besselK α x := by
  sorry

end OMA.S_mo_54206
