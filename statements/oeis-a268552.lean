import Mathlib

/-!
# OEIS A268552: diagonal of 1/((1 - uv - uw - vw - uvw)(1 - xy - xz - yz))

Source: https://oeis.org/A268552
Credit: Sudharsan Rajendiran

A268552 (offset 0) is the diagonal of the rational function
`1/((1 - u v - u w - v w - u v w) * (1 - x y - x z - y z))`: 1, 42, 13590, 7410480, ...
Peter Bala conjectured (Jun 22 2023) the supercongruences `a(n p^r) ≡ a(n p^(r-1)) (mod p^(3r))`
for all primes `p ≥ 5` and all positive integers `n` and `r`. We state this conjecture.

Conventions: as in the Mathematica program of the entry (`Table[a[2n], ...]`), `a(n)` is the
coefficient of `(u v w x y z)^(2n)` in the expansion; the coefficients of `(u v w x y z)^m` for odd
`m` vanish (every monomial of `x y + x z + y z` has even degree), so these are exactly the nonzero
diagonal terms. The variables `u, v, w, x, y, z` are `X 0, ..., X 5` in `MvPolynomial (Fin 6) ℤ`, and
the geometric series `1/(1 - P)`, `1/(1 - Q)` are truncated at `k ≤ 6n`: every monomial of `P^k`
or `Q^k` has degree at least `2k` in its three variables, while the target monomial has degree
`6n` in each group of three variables, so the truncation does not change the coefficient. The
congruence is stated in `ℤ`.
-/

namespace OMA.S_oeis_a268552

/-- `P = u v + u w + v w + u v w`. -/
noncomputable def P : MvPolynomial (Fin 6) ℤ :=
  MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 0 * MvPolynomial.X 2 +
    MvPolynomial.X 1 * MvPolynomial.X 2 + MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2

/-- `Q = x y + x z + y z`. -/
noncomputable def Q : MvPolynomial (Fin 6) ℤ :=
  MvPolynomial.X 3 * MvPolynomial.X 4 + MvPolynomial.X 3 * MvPolynomial.X 5 +
    MvPolynomial.X 4 * MvPolynomial.X 5

/-- A268552(n): the coefficient of `(u v w x y z)^(2n)` in `1/((1 - P)(1 - Q))`. -/
noncomputable def a (n : ℕ) : ℤ :=
  MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm fun _ : Fin 6 => 2 * n)
    ((∑ k ∈ Finset.range (6 * n + 1), P ^ k) * (∑ k ∈ Finset.range (6 * n + 1), Q ^ k))

theorem main : ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ n : ℕ, 0 < n → ∀ r : ℕ, 0 < r →
    a (n * p ^ r) ≡ a (n * p ^ (r - 1)) [ZMOD (p : ℤ) ^ (3 * r)] := by
  sorry

end OMA.S_oeis_a268552
