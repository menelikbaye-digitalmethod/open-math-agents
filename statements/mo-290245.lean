import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Non-linear first order ODE $ \frac{\mathrm{d}y}{\mathrm{d}x} = \frac{Axy \ + \ By^2 \ + \ Cy}{Dxy \ + Ey \ +\ Fx \ + G}$

Source: https://mathoverflow.net/questions/290245
Credit: @yhay81

The question asks for closed-form solutions of `y' = (Axy + By² + Cy)/(Dxy + Ey + Fx + G)` with
`y(x₀) = y₀`. The last comment on the question says: if
`B(B - D)y₀ + AE - BF + FD + C(B - D) = 0`, then `y = -Ax/(B - D) + y₀` is a solution.

Stated here: that claim of the comment, for real parameters with `B ≠ D` (so that the line is
defined): under the condition, the line satisfies the equation at every `x` where the
denominator is nonzero. The claim is false (the condition makes the coefficient of `x` vanish
when the line is substituted, but not the constant term), so the intended answer is the
disproof.

Not stated here: the question itself (closed-form solutions of this Abel equation), and the
other comments.
-/

namespace OMA.S_mo_290245

/-- The comment's candidate solution `y = -Ax/(B - D) + y₀`. -/
noncomputable def line (A B D y₀ : ℝ) (x : ℝ) : ℝ := -A * x / (B - D) + y₀

/-- The comment's claim: under its condition the line solves the equation. -/
theorem main :
    ∀ A B C D E F G y₀ : ℝ, B ≠ D →
      B * (B - D) * y₀ + A * E - B * F + F * D + C * (B - D) = 0 →
        ∀ x : ℝ, D * x * line A B D y₀ x + E * line A B D y₀ x + F * x + G ≠ 0 →
          deriv (line A B D y₀) x =
            (A * x * line A B D y₀ x + B * line A B D y₀ x ^ 2 + C * line A B D y₀ x) /
              (D * x * line A B D y₀ x + E * line A B D y₀ x + F * x + G) := by
  sorry

end OMA.S_mo_290245
