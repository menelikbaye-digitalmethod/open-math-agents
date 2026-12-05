import Mathlib

/-!
# MathOverflow 306100

Source: https://mathoverflow.net/questions/306100

The question asks for a closed form in terms of elliptic integrals for a
definite integral with a nested radical. The parameter a and integration
limits are those in the question. The parametrization covers the full area range. The formula below uses a real complete
elliptic integral of the first kind, with its parameter unsquared.

Under the substitution y = t / sqrt(1 + t^2), the radical reduces to a
quartic with two real roots and one conjugate pair. The quantities tLeft
and tRight are the real roots. The conjugate pair has real part pairCenter
and positive imaginary part height. The real distances to the pair
determine the normalization and the parameter of the elliptic integral.

At zero the integral diverges. At the maximum area the integration
interval collapses, and the boundary value of interest is the limit from
below, as in the question's discussion of the probability density.

MathOverflow status: Greg Egan gave a formula using complex parameters and branch continuation.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_306100

open MeasureTheory Filter
open scoped Topology

noncomputable def parameter (a : ℝ) : ℝ :=
  Real.sqrt (a * (a + 2)) ^ 3 / (2 * (a + 1))

noncomputable def zLeft (a : ℝ) : ℝ :=
  (a ^ 2 + a - (a + 2) * Real.sqrt (1 - a ^ 2)) / (2 * (a + 1))

noncomputable def zRight (a : ℝ) : ℝ :=
  (a ^ 2 + a + (a + 2) * Real.sqrt (1 - a ^ 2)) / (2 * (a + 1))

noncomputable def tLeft (a : ℝ) : ℝ :=
  (1 - (a + 1) * Real.sqrt (1 - a ^ 2)) / (a * Real.sqrt (a * (a + 2)))

noncomputable def tRight (a : ℝ) : ℝ :=
  (1 + (a + 1) * Real.sqrt (1 - a ^ 2)) / (a * Real.sqrt (a * (a + 2)))

noncomputable def pairCenter (a : ℝ) : ℝ :=
  1 / ((a + 2) * Real.sqrt (a * (a + 2)))

noncomputable def height (a : ℝ) : ℝ :=
  (a + 1) * Real.sqrt ((a + 1) * (a + 3)) /
    ((a + 2) * Real.sqrt (a * (a + 2)))

noncomputable def radical (A y : ℝ) : ℝ :=
  y ^ 4 - 2 * y ^ 2 + 2 * A * y * Real.sqrt (1 - y ^ 2) - A ^ 2 + 1

noncomputable def integrand (a y : ℝ) : ℝ :=
  1 / Real.sqrt ((1 - y ^ 2) * radical (parameter a) y)

noncomputable def rootDistance (r u v : ℝ) : ℝ :=
  Real.sqrt ((r - u) ^ 2 + v ^ 2)

noncomputable def ellipticParameter (l r u v : ℝ) : ℝ :=
  (1 - ((l - u) * (r - u) + v ^ 2) /
    (rootDistance l u v * rootDistance r u v)) / 2

noncomputable def ellipticK (m : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..Real.pi / 2, 1 / Real.sqrt (1 - m * Real.sin θ ^ 2)

noncomputable def closedForm (a : ℝ) : ℝ :=
  let l := tLeft a
  let r := tRight a
  let u := pairCenter a
  let v := height a
  (2 / (parameter a * Real.sqrt (rootDistance l u v * rootDistance r u v))) *
    ellipticK (ellipticParameter l r u v)

theorem main :
    (∀ A : ℝ, 0 ≤ A → A ≤ 3 * Real.sqrt 3 / 4 →
      ∃ a ∈ Set.Icc (0 : ℝ) 1, parameter a = A) ∧
    (∀ a : ℝ, 0 < a → a < 1 →
      IntervalIntegrable (integrand a) volume (zLeft a) (zRight a) ∧
      (∫ y in zLeft a..zRight a, integrand a y) = closedForm a) ∧
    (¬ IntervalIntegrable (integrand 0) volume (zLeft 0) (zRight 0)) ∧
    ((∫ y in zLeft 1..zRight 1, integrand 1 y) = 0) ∧
    Tendsto (fun a : ℝ => ∫ y in zLeft a..zRight a, integrand a y)
      (𝓝[<] (1 : ℝ)) (𝓝 (2 * Real.pi / 3)) := by
  sorry

end OMA.S_mo_306100
