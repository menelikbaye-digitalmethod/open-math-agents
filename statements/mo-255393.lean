import Mathlib
/-! # The proposed Fourier integral is not absolutely integrable at zero
For real Y and L, the oscillatory exponential has modulus one, so on (0,1)
the absolute value of the displayed integrand is t⁻². The latter is not
Lebesgue integrable there. This does not rule out a suitably interpreted
oscillatory improper integral.
Source: https://mathoverflow.net/questions/255393
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_255393
noncomputable def integrand (Y L t : ℝ) : ℂ :=
  (1/(t : ℂ)^2)*Complex.exp (Complex.I*((t^3/3+Y*t+L^2/(4*t) : ℝ) : ℂ))
theorem main : ∀ Y L : ℝ,
  (∀ t : ℝ, 0 < t → ‖integrand Y L t‖ = t^(-2:ℝ)) ∧
  ¬ MeasureTheory.IntegrableOn (integrand Y L) (Set.Ioo (0:ℝ) 1) := by sorry
end OMA.S_mo_255393