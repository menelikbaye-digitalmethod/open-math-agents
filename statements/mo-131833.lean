import Mathlib

/-!
# Elements of low multiplicative order and computing square roots modulo composites

Source: https://mathoverflow.net/questions/131833
Credit: @zarnab222-dev

The source quotes the identity of Brent (On computing factors of cyclotomic polynomials)
4 Phi_n(x) = A_n(x)^2 - (-1)^((n-1)/2) n B_n(x)^2 (1), where n is odd squarefree and A_n, B_n are
polynomials (with integer coefficients) that can be computed quickly, and uses it modulo N.
This states the case 3 <= n <= 35 of identity (1): for every odd squarefree n in this range there
are integer polynomials A, B with 4 Phi_n = A^2 - (-1)^((n-1)/2) n B^2, where Phi_n is the n-th
cyclotomic polynomial over the integers. The range starts at 3; in the range, (n - 1) / 2 is exact
since n is odd.
-/

namespace OMA.S_mo_131833

theorem main : ∀ n ∈ Finset.Icc 3 35, Odd n → Squarefree n →
    ∃ A B : Polynomial ℤ,
      4 * Polynomial.cyclotomic n ℤ = A ^ 2 - (-1) ^ ((n - 1) / 2) * (n : Polynomial ℤ) * B ^ 2 := by
  sorry

end OMA.S_mo_131833
