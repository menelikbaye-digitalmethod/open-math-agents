import Mathlib

/-!
# OEIS A364513: square array from Legendre polynomials, supercongruences of the rows

Source: https://oeis.org/A364513
Credit: Sudharsan Rajendiran

A364513 is the square array `T(n,k) = [x^k] (1 - x)^(2k) * Legendre_P(nk - 1, (1 + x)/(1 - x))` for
`n, k ≥ 0`. The entry recalls that the central binomial numbers satisfy the supercongruences
`A000984(n p^r) = A000984(n p^(r-1)) (mod p^(3r))` for all primes `p ≥ 5` and positive integers `n`,
`r`, and conjectures that each row sequence `k ↦ T(m,k)` of the table satisfies the same
supercongruences. We state this for every row `m ≥ 0`.

Conventions: we use the entry's formula
`T(n,k) = Sum_{i=0..k} binomial(nk-1, k-i)^2 * binomial((n-2)k+i-2, i)`, with the binomial
coefficients taken with integer upper argument (`Ring.choose` over `ℤ`, so for example
`binomial(-1, j) = (-1)^j`); this reproduces all listed terms of the array, including rows 0 and 1
(checked numerically). The congruence is divisibility of the difference by `p^(3r)` in `ℤ`.
-/

namespace OMA.S_oeis_a364513

/-- `T(n,k)`, the entry of the square array A364513 in row `n` and column `k`. -/
def T (n k : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (k + 1),
    Ring.choose ((n : ℤ) * k - 1) (k - i) ^ 2 * Ring.choose (((n : ℤ) - 2) * k + i - 2) i

theorem main :
    ∀ m p n r : ℕ, p.Prime → 5 ≤ p → 1 ≤ n → 1 ≤ r →
      ((p : ℤ) ^ (3 * r)) ∣ T m (n * p ^ r) - T m (n * p ^ (r - 1)) := by
  sorry

end OMA.S_oeis_a364513
