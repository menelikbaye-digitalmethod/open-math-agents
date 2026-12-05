import Mathlib

/-!
# Finiteness of bivariate polynomials two degrees below the sharp bound

Source: https://oeis.org/A143109 and Lebl–Lichtblau, https://arxiv.org/abs/0808.0284,
Table 2 and Section 5. The authors take the constant coefficient to be zero
when counting polynomials, including the nonsharp ones. Coincidence up to
swapping x and y is not used in this count.
-/

namespace OMA.S_oeis_a143109

abbrev Bivariate := MvPolynomial (Fin 2) ℝ

theorem main :
    ∀ n : ℕ, 1 ≤ n →
      {p : Bivariate | (∀ m, 0 ≤ p.coeff m) ∧ p.coeff 0 = 0 ∧
        p.support.card = n ∧ (p.totalDegree : ℤ) = 2 * (n : ℤ) - 5 ∧
        ∀ x y : ℝ, x + y = 1 → MvPolynomial.eval ![x, y] p = 1}.Finite := by
  sorry

end OMA.S_oeis_a143109
