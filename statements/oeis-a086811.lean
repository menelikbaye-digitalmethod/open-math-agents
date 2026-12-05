import Mathlib

/-!
# OEIS A086811: scaled average of the n-th coefficients of the cyclotomic polynomials

Source: https://oeis.org/A086811
Credit: Sudharsan Rajendiran

A086811 (offset 1) is the average, scaled by an explicit factor, over all `k` of `a_k(n)`, the
coefficient of `x^n` in the `k`-th cyclotomic polynomial. The entry (Pieter Moree, after Section 8.3
of Moree and Hommersom) gives the explicit formula: for `n >= 2`, with `M_n = n * Prod_{p <= n} p`
(product over primes) and `q` any prime `> n`,
`A086811(n) = M_n * Sum_{d | M_n} (a_d(n) + a_{d q}(n)) / (2 d)`; and `A086811(1) = 0`.
It is known that the term is an integer for odd `n` and twice an integer for even `n`.
Conjecturally (Y. Gallot) every term is an integer, and it is an unproved conjecture of
H. Moeller (1970) that no term is negative. We state both conjectures, as a conjunction, for all
`n >= 2` (the term `A086811(1) = 0` is trivially a nonnegative integer).

Conventions: `a_d(n)` is `(Polynomial.cyclotomic d ℚ).coeff n`; `Prod_{p <= n} p` is
`primorial n`; the value is defined over `ℚ` with the prime `q` as a parameter, and the statement
is made for every prime `q > n` (the formula does not depend on the choice of `q`).
Numerically checked against the listed terms for `n = 2..13` and two choices of `q`.
-/

namespace OMA.S_oeis_a086811

/-- `M_n = n * Prod_{p prime, p <= n} p`. -/
def M (n : ℕ) : ℕ := n * primorial n

/-- The explicit formula for A086811(n), `n >= 2`, using the prime `q > n`:
`M_n * Sum_{d | M_n} (a_d(n) + a_{d q}(n)) / (2 d)`. -/
noncomputable def b (n q : ℕ) : ℚ :=
  (M n : ℚ) * ∑ d ∈ (M n).divisors,
    ((Polynomial.cyclotomic d ℚ).coeff n + (Polynomial.cyclotomic (d * q) ℚ).coeff n) /
      (2 * (d : ℚ))

theorem main : ∀ n q : ℕ, 2 ≤ n → q.Prime → n < q →
    (∃ z : ℤ, b n q = (z : ℚ)) ∧ 0 ≤ b n q := by
  sorry

end OMA.S_oeis_a086811
