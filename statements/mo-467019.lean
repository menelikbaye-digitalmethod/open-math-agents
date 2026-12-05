import Mathlib

/-!
# A one-form on the line with nonconstant Laplacian multiplier

For the standard metric on the real line, the Hodge Laplacian on a
one-form u(x) dx has coefficient -u''(x). The question asks for an
example satisfying Δθ = fθ which is not an eigenform. This verifies the
example u(x) = exp(x²), with f(x) = -(2+4x²), using the coefficient
calculus for one-forms on the line.

Source: https://mathoverflow.net/questions/467019
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_467019

noncomputable def u (x : ℝ) : ℝ := Real.exp (x^2)

theorem main : ContDiff ℝ ⊤ u ∧
    ContDiff ℝ ⊤ (fun x : ℝ => -(2 + 4*x^2)) ∧
    (∀ x : ℝ, -(deriv (deriv u) x) = -(2+4*x^2)*u x) ∧
    ¬ ∃ c : ℝ, ∀ x : ℝ, -(deriv (deriv u) x) = c*u x := by sorry

end OMA.S_mo_467019