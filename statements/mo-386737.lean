import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Laplace transform calculation

Source: https://mathoverflow.net/questions/386737 (2021).
Credit: @yhay81

The question asks for the Laplace transform
`∫₀^∞ (v+1)^ν (2v+1)^k v^α exp(-p v) dv` with integers `α, ν, k`. A comment on an answer
says: "For negative integer values of `α` the Laplace transform under consideration does not
exist."

Stated here: that remark: for all integers `ν, k` and `α ≤ -1` and every real `p`, the
integrand `v ↦ (v+1)^ν (2v+1)^k v^α exp(-p v)` is not Lebesgue integrable on `(0, ∞)`.

Not stated here: the closed forms for `α ≥ 0` given in the answers.
-/

namespace OMA.S_mo_386737

/-- For `α ≤ -1` the Laplace integrand is not integrable on `(0, ∞)`. -/
theorem main :
    ∀ (ν k α : ℤ) (p : ℝ), α ≤ -1 →
      ¬ MeasureTheory.IntegrableOn
        (fun v : ℝ => (v + 1) ^ ν * (2 * v + 1) ^ k * v ^ α * Real.exp (-p * v))
        (Set.Ioi 0) := by
  sorry

end OMA.S_mo_386737
