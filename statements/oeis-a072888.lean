import Mathlib

/-!
# OEIS A072888: Sum of Schur coefficients of the squared Vandermonde

Source: https://oeis.org/A072888

Multiplication by the Vandermonde turns the Schur expansion into an
expansion in alternants. Each alternant has one monomial whose exponent
vector is strictly decreasing, with coefficient +1. Thus summing the
coefficients of those monomials in the cube gives the stated Schur sum.
-/

namespace OMA.S_oeis_a072888

noncomputable def vandermonde (n : ℕ) : MvPolynomial (Fin n) ℤ :=
  ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
    (MvPolynomial.X i - MvPolynomial.X j)

noncomputable def schurCoefficientSum (n : ℕ) : ℤ := by
  classical
  let cube := vandermonde n ^ 3
  exact (cube.support.filter fun exponents => StrictAnti (fun i => exponents i)).sum
    (fun exponents => MvPolynomial.coeff exponents cube)

theorem main :
    ∀ n : ℕ, 2 ≤ n → schurCoefficientSum n =
      (∏ k ∈ Finset.range (n / 2 + 1), (1 - (3 : ℤ) * k)) *
        (∏ k ∈ Finset.range ((n - 1) / 2 + 1), ((6 : ℤ) * k + 1)) := by
  sorry

end OMA.S_oeis_a072888

