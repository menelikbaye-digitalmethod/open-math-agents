import Mathlib

/-!
# Jacobian of the elementary symmetric polynomials is the Vandermonde product

Question: for the elementary symmetric polynomials e_1, ..., e_n in n variables, the Jacobian
determinant J(e_1, ..., e_n) = det(d e_j / d x_i) equals the Vandermonde product of the
differences x_i - x_j (the question writes the product over all pairs i, j, which is read here
as the product over pairs i < j). The asker then asks about minors of the Jacobian of complete
symmetric polynomials.

Formalized here: the stated identity for n = 2 and n = 3, with the product over i < j, as an
identity in the polynomial ring over the integers. The general n and the question about minors
are not formalized.

Source: https://mathoverflow.net/questions/99527
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_99527

open MvPolynomial in
theorem main : ∀ n : ℕ, 2 ≤ n → n ≤ 3 →
    (Matrix.of (fun i j : Fin n =>
        pderiv i (esymm (Fin n) ℤ (j.val + 1)))).det
      = ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (X i - X j) := by sorry

end OMA.S_mo_99527
