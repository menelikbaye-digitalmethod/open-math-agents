import Mathlib

/-!
# The worked example of a sum of Zhegalkin polynomials

Source: https://mathoverflow.net/questions/84491
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

The question asks for fast algorithms for adding and multiplying Zhegalkin polynomials (polynomials
over `F₂` in Boolean variables) and gives an example: for
`f₁(x₁, x₂, x₃) = 1 + x₁ + x₂ x₃` and `f₂(x₁, x₂, x₃) = x₁ + x₃`, the sum is
`f₁ + f₂ = 1 + x₃ + x₂ x₃`.

Formalized here: exactly this stated example, in the polynomial ring `F₂[x₁, x₂, x₃]`
(`MvPolynomial (Fin 3) (ZMod 2)`, variables `x₁ = X 0`, `x₂ = X 1`, `x₃ = X 2`), together with the corresponding equality
of the Boolean functions on all inputs in `F₂³`.
NOT formalized: the algorithmic question (fast addition/multiplication algorithms or references).
-/

namespace OMA.S_mo_84491

theorem main :
    ((1 + MvPolynomial.X 0 + MvPolynomial.X 1 * MvPolynomial.X 2 : MvPolynomial (Fin 3) (ZMod 2)) + (MvPolynomial.X 0 + MvPolynomial.X 2) =
      1 + MvPolynomial.X 2 + MvPolynomial.X 1 * MvPolynomial.X 2) ∧
    ∀ a b c : ZMod 2, ((1 + a + b * c) + (a + c) : ZMod 2) = 1 + c + b * c := by sorry

end OMA.S_mo_84491
