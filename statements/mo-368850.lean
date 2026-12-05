import Mathlib

/-! # Bernoulli-like polynomials
Source: https://mathoverflow.net/questions/368850

A necessary premise for the proposed first Bernoulli-like family is that the
normalized primitive of the displayed integrand has the stated specialization
at `y = 0`. We test this premise locally for positive `t` near zero.
-/
namespace OMA.S_mo_368850

noncomputable def integrand₁ (y t : ℝ) : ℝ :=
  1 / ((1 - Real.exp (-t)) ^ 2 * (y - 1)) *
    (y + (1 - y) * Real.exp (-t)) * Real.log (y + (1 - y) * Real.exp (-t)) -
    1 / (1 - Real.exp (-t))

theorem main : ∃ (ψ₁ : ℝ → ℝ) (ε : ℝ), 0 < ε ∧ ψ₁ 0 = 1 ∧
    (∀ t ∈ Set.Ioo 0 ε, HasDerivAt ψ₁ (integrand₁ 0 t) t) ∧
    (∀ t ∈ Set.Ioo 0 ε, ψ₁ t = t / (1 - Real.exp (-t))) := by sorry

end OMA.S_mo_368850
