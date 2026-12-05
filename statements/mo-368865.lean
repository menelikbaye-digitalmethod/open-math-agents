import Mathlib

/-!
# Comparing a sinc-kernel integral with an overlap integral

Source: https://mathoverflow.net/questions/368865/inequality-for-two-integral-expressions
Credit: @willtucker42

The question asks what bounds the overlap integral admits in terms of the
sinc-kernel integral. The author specifies that the two spatial functions
overlap so that the overlap integral is positive. We express the absence
of a universal bound by prescribing both values.

All integrals use Lebesgue measure. Positive functions are understood to be
nonnegative, and finite support on the real line is understood to mean
bounded support. The first function only needs to be bounded and integrable.
-/

namespace OMA.S_mo_368865

open MeasureTheory

/-- The input assumptions shared by the three functions. -/
def Input (u : ℝ → ℝ) : Prop :=
  Measurable u ∧ Integrable u ∧ (∀ t, 0 ≤ u t) ∧ (∃ C : ℝ, ∀ t, u t ≤ C)

/-- The two spatial inputs additionally have bounded support. -/
def Admissible (u : ℝ → ℝ) : Prop :=
  Input u ∧ HasCompactSupport u

/-- The continuous extension of sin(x(y-z)) / (π(y-z)) at y = z. -/
noncomputable def K (x y z : ℝ) : ℝ :=
  x / Real.pi * Real.sinc (x * (z - y))

noncomputable def Azero (f g h : ℝ → ℝ) : ℝ :=
  ∫ x in Set.Ioi (0 : ℝ), f x * (∫ y : ℝ, g y * h y)

noncomputable def Aone (f g h : ℝ → ℝ) : ℝ :=
  ∫ x in Set.Ioi (0 : ℝ), f x * (∫ y : ℝ, g y * (∫ z : ℝ, h z * K x y z))

/-- Every positive overlap is compatible with every real value of the sinc integral. -/
theorem main : ∀ s : ℝ, 0 < s → ∀ v : ℝ, ∃ f g h : ℝ → ℝ,
    Input f ∧ Admissible g ∧ Admissible h ∧ Azero f g h = s ∧ Aone f g h = v := by
  sorry

end OMA.S_mo_368865
