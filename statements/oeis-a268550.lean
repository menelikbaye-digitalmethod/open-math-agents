import Mathlib

/-!
# OEIS A268550: diagonal of 1/(1 - x - y - z - xy - xz - yz)

Source: https://oeis.org/A268550
Credit: Sudharsan Rajendiran

A268550(n) is the diagonal of `1/(1 - x - y - z - xy - xz - yz)`, i.e. the coefficient of
`x^n y^n z^n` in its expansion `Sum_{m ≥ 0} (x + y + z + xy + xz + yz)^m`. R. J. Mathar conjectured
(Mar 10 2016) the recurrence
`2n^2(n-1) a(n) - (n-1)(107n^2 - 107n + 24) a(n-1) + 12(-9n^3 + 27n^2 - 22n + 2) a(n-2)`
`- 3n(3n-5)(3n-7) a(n-3) = 0`. We state it for every `n ≥ 3`.

Conventions: polynomials are `MvPolynomial (Fin 3) ℤ` with `x, y, z = X 0, X 1, X 2`. Every monomial
of `(x + y + z + xy + xz + yz)^m` has total degree at least `m`, so only `m ≤ 3n` contribute to the
coefficient of `x^n y^n z^n` (total degree `3n`); `a(n)` is that coefficient in the finite sum over
`m ≤ 3n`.
-/

namespace OMA.S_oeis_a268550

open MvPolynomial in
/-- The polynomial `x + y + z + xy + xz + yz`. -/
noncomputable def P : MvPolynomial (Fin 3) ℤ :=
  X 0 + X 1 + X 2 + X 0 * X 1 + X 0 * X 2 + X 1 * X 2

/-- A268550(n): the coefficient of `x^n y^n z^n` in `1/(1 - x - y - z - xy - xz - yz)`. -/
noncomputable def a (n : ℕ) : ℤ :=
  MvPolynomial.coeff (Finsupp.single 0 n + Finsupp.single 1 n + Finsupp.single 2 n)
    (∑ m ∈ Finset.range (3 * n + 1), P ^ m)

theorem main : ∀ n : ℕ, 3 ≤ n →
    2 * (n : ℤ) ^ 2 * (n - 1) * a n - ((n : ℤ) - 1) * (107 * (n : ℤ) ^ 2 - 107 * n + 24) * a (n - 1)
      + 12 * (-9 * (n : ℤ) ^ 3 + 27 * n ^ 2 - 22 * n + 2) * a (n - 2)
      - 3 * (n : ℤ) * (3 * n - 5) * (3 * n - 7) * a (n - 3) = 0 := by
  sorry

end OMA.S_oeis_a268550
