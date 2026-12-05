import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# What is the Hausdorff dimension of the set on which this exponential sum is bounded?

Source: https://mathoverflow.net/questions/480673
Credit: @yhay81

The question studies the partial sums `A_N(x) = ∑_{n=0}^N e(2^n x)` with
`e(x) = exp(2πi x)`, and asks for the size of the set of `x` where they stay bounded. A
comment makes the side remark `∫_0^1 |∑_{n=0}^N e(2^n x)|² dx = N + 1`.

Stated here: that side remark, for every `N`.

Not stated here: the question about the set of `x` for which `A_N(x)` stays bounded, and
the other facts listed in the question.
-/

namespace OMA.S_mo_480673

open Real

/-- `∫_0^1 |∑_{n=0}^N e(2^n x)|² dx = N + 1`. -/
theorem main :
    ∀ N : ℕ, ∫ x in (0 : ℝ)..1,
      ‖∑ n ∈ Finset.range (N + 1), Complex.exp (2 * π * Complex.I * (((2 : ℝ) ^ n * x : ℝ) : ℂ))‖
        ^ 2 = N + 1 := by
  sorry

end OMA.S_mo_480673
