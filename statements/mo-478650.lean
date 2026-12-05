import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Looking for the eigenfunctions of the operator `T` on `L₂(ℝ⁺)`

Source: https://mathoverflow.net/questions/478650
Credit: @yhay81

The question asks for the eigenfunctions of the operator
`T f(x) = ∫₀^∞ e^{-(x+y)²/2} f(y) dy` on `L₂(ℝ⁺)`. In the comments the asker reports that
"the first eigenfunction seems to be `exp(-x²/2)`", and another comment replies that this
cannot be, since it would mean that `∫₀^∞ e^{-xy-y²} dy = λ` independently of `x`.

The asker's observation is stated here as a claim about functions on `[0, ∞)`: there is a real
`λ` with `T(e^{-y²/2})(x) = λ e^{-x²/2}` for every `x ≥ 0` (both sides are continuous in
`x`). The claim is false.

Not stated here: the question itself, the description of all eigenfunctions and eigenvalues
of `T`.
-/

namespace OMA.S_mo_478650

open MeasureTheory Set

/-- The asker's observation: `exp(-x²/2)` is an eigenfunction of `T`. -/
theorem main :
    ∃ μ : ℝ, ∀ x : ℝ, 0 ≤ x →
      ∫ y in Ioi (0 : ℝ), Real.exp (-(x + y) ^ 2 / 2) * Real.exp (-y ^ 2 / 2) =
        μ * Real.exp (-x ^ 2 / 2) := by
  sorry

end OMA.S_mo_478650
