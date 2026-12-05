import Mathlib

/-!
# An oscillatory Gaussian integral with the kernel (1 + x^2)^(-1/2)

Source: https://mathoverflow.net/questions/47197

For `α > 0` and real `β`, the question asks for an explicit formula for
`∫_{-∞}^{∞} (1 + x^2)^(-1/2) e^{-α x^2} e^{-i β x} dx`.

No elementary closed form is known; the answers note that for `β = 0` the value is the Bessel
expression `e^{α/2} K_0(α/2)`. We state the explicit formula
`∫_{-∞}^{∞} (1 + x^2)^(-1/2) e^{-α x^2} e^{-i β x} dx
   = ∫_{-∞}^{∞} exp(-α sinh(θ)^2 - β^2 / (4 α cosh(θ)^2)) dθ`,
which rewrites the oscillatory integral as an integral of a positive, doubly exponentially
decaying function. At `β = 0` the right side is `∫ exp(-α sinh(θ)^2) dθ = e^{α/2} K_0(α/2)`, the
standard integral representation of `K_0`. We also state that the original integrand is
integrable, so the improper integral converges absolutely and equals the Lebesgue integral.
-/

namespace OMA.S_mo_47197

open Complex

/-- The integrand `(1 + x^2)^(-1/2) e^{-α x^2} e^{-i β x}`. -/
noncomputable def integrand (α β x : ℝ) : ℂ :=
  (((1 + x ^ 2) ^ (-(1 / 2 : ℝ)) * Real.exp (-α * x ^ 2) : ℝ) : ℂ) * cexp (-(I * β * x))

theorem main : ∀ α β : ℝ, 0 < α →
    MeasureTheory.Integrable (integrand α β) ∧
      ∫ x : ℝ, integrand α β x =
        ((∫ θ : ℝ, Real.exp (-α * Real.sinh θ ^ 2 - β ^ 2 / (4 * α * Real.cosh θ ^ 2)) : ℝ) : ℂ) := by
  sorry

end OMA.S_mo_47197
