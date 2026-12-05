import Mathlib

/-!
# Evaluate action of f(d/dx) using the Fourier/Laplace transform

Source: https://mathoverflow.net/questions/431355

At a nonzero imaginary frequency, any prescribed value is compatible with
the same finite real samples, even if the underlying function is entire.
Add a multiple of the polynomial that vanishes at the sampling nodes.
Consequently the samples alone cannot specify the Fourier multiplier.
-/

namespace OMA.S_mo_431355

open scoped BigOperators

theorem main : ∀ (nodes : Finset ℝ) (ω : ℝ) (_hω : ω ≠ 0)
    (f : ℂ → ℂ) (_hf : Differentiable ℂ f) (target : ℂ),
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      (∀ x ∈ nodes, g (x : ℂ) = f (x : ℂ)) ∧
      g (Complex.I * (ω : ℂ)) = target := by
  sorry

end OMA.S_mo_431355
