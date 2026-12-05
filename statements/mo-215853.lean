import Mathlib

/-!
# Real analyticity of an improper integral with an exponential square-root kernel

Source: https://mathoverflow.net/questions/215853

The question asks whether the function
`F(t) = ∫_0^1 exp(c t x) / √((exp(b t) - 1)(1 - exp(a t x)) - (1 - exp(a t))(exp(b t x) - 1)) dx`
is real analytic in `t > 0`, where `-a` and `b` are positive and `c ≠ a`.

The expression under the square root vanishes at both endpoints `x = 0` and `x = 1`, so the
integral is improper. We state that the answer is yes: for every `t > 0` the integrand is
integrable on `[0, 1]` (so the improper integral converges absolutely and agrees with the
interval integral used below), and `F` is real analytic at every point of `(0, ∞)`.
-/

namespace OMA.S_mo_215853

/-- The expression under the square root in the integrand. -/
noncomputable def radicand (a b t x : ℝ) : ℝ :=
  (Real.exp (b * t) - 1) * (1 - Real.exp (a * t * x)) -
    (1 - Real.exp (a * t)) * (Real.exp (b * t * x) - 1)

/-- The integrand `exp(c t x) / √(radicand)`. -/
noncomputable def integrand (a b c t x : ℝ) : ℝ :=
  Real.exp (c * t * x) / Real.sqrt (radicand a b t x)

/-- The function `F(t) = ∫_0^1 exp(c t x) / √(radicand) dx`. -/
noncomputable def F (a b c t : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, integrand a b c t x

/-- For `a < 0 < b` and `c ≠ a`, the integral converges absolutely for every `t > 0`, and
`F` is real analytic on `(0, ∞)`. -/
theorem main : ∀ a b c : ℝ, a < 0 → 0 < b → c ≠ a →
    (∀ t : ℝ, 0 < t → IntervalIntegrable (integrand a b c t) MeasureTheory.volume 0 1) ∧
      AnalyticOnNhd ℝ (F a b c) (Set.Ioi 0) := by
  sorry

end OMA.S_mo_215853
