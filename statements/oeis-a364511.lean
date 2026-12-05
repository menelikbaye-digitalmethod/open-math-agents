import Mathlib

/-!
# A364511: supercongruences for a(n) = (6n)! (5n)! (2n)! / ((4n)!^2 (3n)! n!^2)

Source: https://oeis.org/A364511
Credit: @kristianstoyl

A364511 (Peter Bala, Jul 28 2023), offset 0: "a(n) = (6*n)!*(5*n)!*(2*n)! / ((4*n)!^2 * (3*n)! * n!^2)."
Data: 1, 50, 8910, 2011100, 503909070, 133954543800, ...

Formula section of the entry: "Conjecture: the supercongruences a(n*p^r) == a(n*p^(r-1)) (mod p^(3^r)) hold for
all primes p >= 5 and all positive integers n and r [added Oct 11 2024: follows from Meštrović, Section 6,
equation 39, since a(n) = binomial(6*n, 3*n)*binomial(5*n, n)* binomial(2*n, n)/binomial(4*n, n)]."

Interpretation of the modulus: the entry prints `p^(3^r)`. This statement uses `p^(3*r)`, for these reasons:
- the sister entries of the same family (A364508, whose merged statement `oeis-a364508` has exactly the form
  below, and the other rows of A364509) state the same conjecture with the modulus `p^(3*r)`;
- the result of Meštrović cited in the entry as implying the conjecture is the congruence
  `binomial(n*p^r, m*p^r) == binomial(n*p^(r-1), m*p^(r-1)) (mod p^(3*r))`;
- the printed modulus is false for `r = 2`: for `p = 7`, `n = 1`, `r = 2` the difference `a(49) - a(7)` is
  divisible by `7^6` but not by `7^7` (and for `p = 5`, `n = 1`, `r = 2` by `5^8` but not by `5^9`), so
  `p^(3^2) = p^9` fails; for `r = 1` the two readings agree.

Conventions:
- `a n` is the natural-number quotient of the two products of factorials; the division is exact for every `n`
  (the entry's sequence consists of integers), so no truncation occurs.
- The congruence is stated with `Nat.ModEq` for all primes `p ≥ 5` and all `n ≥ 1`, `r ≥ 1`; `r - 1` is a
  natural-number subtraction, exact for `r ≥ 1`.

Data check: `a 0 .. a 13` computed from the definition reproduce the 14 DATA terms of A364511.
-/

namespace OMA.S_oeis_a364511

/-- `a n = (6n)! * (5n)! * (2n)! / ((4n)!^2 * (3n)! * n!^2)`. -/
def a (n : ℕ) : ℕ :=
  ((6 * n).factorial * (5 * n).factorial * (2 * n).factorial) /
    ((4 * n).factorial ^ 2 * (3 * n).factorial * n.factorial ^ 2)

/-- The conjectured supercongruences of A364511, with the modulus `p^(3r)`. -/
theorem main : ∀ (p n r : ℕ), p.Prime → 5 ≤ p → 0 < n → 0 < r →
    a (n * p ^ r) ≡ a (n * p ^ (r - 1)) [MOD p ^ (3 * r)] := by
  sorry

end OMA.S_oeis_a364511
