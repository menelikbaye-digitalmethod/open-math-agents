import Mathlib
open MeasureTheory

namespace OMA.S_mo_366629

/-- At order two, the Riemann–Liouville integral in MathOverflow 366629 is
exactly the twice-iterated ordinary integral for every continuous real input.
The gamma normalization is one at order two; the general fractional-order
expansion is not asserted here.
Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main : ∀ (x : ℝ → ℝ) (hx : Continuous x) (t : ℝ),
    (∫ s in (0 : ℝ)..t, (t-s)*x s) =
      ∫ s in (0 : ℝ)..t, ∫ u in (0 : ℝ)..s, x u := by
  sorry

end OMA.S_mo_366629
