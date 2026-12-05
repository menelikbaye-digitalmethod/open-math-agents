import Mathlib

/-!
# A364518: Square array T(n,k) = [x^(2k)] ((1+x)^(n+2)/(1-x)^(n-2))^k

Source: https://oeis.org/A364518

OEIS name: Square array read by ascending antidiagonals:
T(n,k) = [x^(2*k)] ( (1 + x)^(n+2)/(1 - x)^(n-2) )^k for n, k >= 0.

Conjecture (verbatim from the catalogue): It is known that the unsigned version of row 0
(the central binomial numbers A000984) and row 2 satisfy the supercongruences
u(n*p^r) == u(n*p^(r-1)) (mod p^(3*r)) for all primes p >= 5 and all positive integers
n and r. We conjecture that all the row sequences of the table satisfy the same
supercongruences.

Reading: for every row n, the row sequence u(k) = T(n,k) satisfies
u(m*p^r) == u(m*p^(r-1)) (mod p^(3*r)) for every prime p >= 5 and all integers m, r >= 1
(the conjecture's multiplier n is renamed m, since n indexes the rows).
The congruence is stated for the table entries themselves. Signs do not matter here:
row 0 is (-1)^k * binomial(2k,k), row 1 vanishes at odd k and has sign (-1)^(k/2) at even k
(checked for k < 200), and rows n >= 2 have nonnegative entries, so for odd p the entries at
m*p^r and m*p^(r-1) have the same sign and the congruence for a row is equivalent to the one
for its unsigned version.

Formalized: the series (1+x)^(n+2)/(1-x)^(n-2) is written in ℤ⟦X⟧ as
(1+X)^(n+2) * (1-X)^2 * (1/(1-X))^n, with 1/(1-X) = PowerSeries.invUnitsSub 1,
so negative exponents never occur. T(n,k) is the coefficient of X^(2k) of its k-th
power, an integer. The congruence is divisibility in ℤ of the difference by p^(3r),
for every row n : ℕ, every prime p >= 5, every m >= 1 and r >= 1.
-/

namespace OMA.S_oeis_a364518

/-- The series (1+x)^(n+2)/(1-x)^(n-2) in ℤ⟦X⟧. -/
noncomputable def series (n : ℕ) : PowerSeries ℤ :=
  (1 + PowerSeries.X) ^ (n + 2) * (1 - PowerSeries.X) ^ 2 *
    (PowerSeries.invUnitsSub (1 : ℤˣ)) ^ n

/-- T(n,k) = [x^(2k)] (series n)^k. -/
noncomputable def T (n k : ℕ) : ℤ :=
  PowerSeries.coeff (2 * k) (series n ^ k)

theorem main :
    ∀ n : ℕ, ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ m r : ℕ, 1 ≤ m → 1 ≤ r →
      ((p : ℤ) ^ (3 * r)) ∣ (T n (m * p ^ r) - T n (m * p ^ (r - 1))) := by
  sorry

end OMA.S_oeis_a364518
