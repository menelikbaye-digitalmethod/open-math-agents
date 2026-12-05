import Mathlib

/-!
# Ehud Meir's double contour integral

Source: https://mathoverflow.net/questions/330905
Credit: @saphitv

We formalize the explicit integral in the question's edit. Both circles
are positively oriented, centered at zero, and have radius 0.99.
-/

namespace OMA.S_mo_330905

noncomputable def integrand (a b x : ℂ) : ℂ :=
  ((a⁻¹ - 1) * (b⁻¹ - 1)) /
    ((1 - a*b*x) * (1 - a*b⁻¹*x) * (1 - a⁻¹*b*x) * (1 - a⁻¹*b⁻¹*x) *
      (1 - a*x)^2 * (1 - a⁻¹*x)^2 * (1 - b*x)^2 * (1 - b⁻¹*x)^2)

noncomputable def doubleIntegral (x : ℂ) : ℂ :=
  ∮ b in C(0, (99 / 100 : ℝ)), ∮ a in C(0, (99 / 100 : ℝ)), integrand a b x

theorem main :
    ∃ P Q : Polynomial ℂ, ∀ x : ℂ, ‖x‖ < 1 / 10 →
      Q.eval x ≠ 0 ∧ doubleIntegral x = P.eval x / Q.eval x := by
  sorry

end OMA.S_mo_330905
