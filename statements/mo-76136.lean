import Mathlib

namespace OMA.S_mo_76136

/-- The Fourier transform of the Gaussian f(t)=exp(−t²) has the explicit
Gaussian frequency factor exp(−ω²/4), giving a concrete example of the
refined decay asked for. The formula uses the unnormalized Fourier integral;
the question's convention differs by a constant factor 1/(2π).

Source: https://mathoverflow.net/questions/76136
Formalization: The exact complex-valued Gaussian Fourier integral. -/
theorem main : ∀ ω : ℝ,
    (∫ t : ℝ, Complex.exp (Complex.I*(ω:ℂ)*t) * Complex.exp (-(1:ℂ)*t^2)) =
      ((Real.pi:ℂ)/(1:ℂ))^(1/2:ℂ) * Complex.exp (-(ω:ℂ)^2/(4*(1:ℂ))) := by
  sorry

end OMA.S_mo_76136