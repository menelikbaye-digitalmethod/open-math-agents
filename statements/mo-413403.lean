import Mathlib

namespace OMA.S_mo_413403

/-- https://mathoverflow.net/questions/413403
For the entire exponential kernel g(z)=exp(a z), the convolution is
an exponential times a constant. Thus one zero anywhere forces it to
vanish identically, so in this case the integers form a uniqueness set.
This does not address general entire kernels. -/
theorem main : ∀ (a z₀ : ℂ) (lo hi : ℝ) (f : ℝ → ℂ) (hz : (∫ t in lo..hi, Complex.exp (a * ((t : ℂ) - z₀)) * f t) = 0),
    ∀ z : ℂ, (∫ t in lo..hi, Complex.exp (a * ((t : ℂ) - z)) * f t) = 0 := by
  sorry

end OMA.S_mo_413403
