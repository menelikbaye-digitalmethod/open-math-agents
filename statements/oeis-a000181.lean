import Mathlib

/-!
# A000181: a(n) = A058087(n,n-4).

Source: https://oeis.org/A000181
Credit: @JeremyDevs

Formalizes the D-finite recurrence conjecture recorded in the FORMULA section of OEIS A000181
(R. J. Mathar, Nov 02 2015):
3*(2111*n-8303)*(n-4)*(-9+2*n)^2*a(n) - (n-3)*(25332*n^4 - 377236*n^3 + 1898681*n^2 - 3320738*n +
484000)*a(n-1) - 2*(n-4)*(12140*n^4 - 118152*n^3 + 337063*n^2 - 377436*n + 225720)*a(n-2) +
(1052*n^5 - 40656*n^4 + 266063*n^3 - 549153*n^2 + 49850*n + 655200)*a(n-3)
+(263*n+640)*(n-3)*(-7+2*n)^2*a(n-4) = 0.

Conventions:
* The sequence has offset 4 (data 2, 15, 60, 469, 3660, ...). Its NAME defines it as a column of
  the triangle A058087 (coefficients of the ménage hit polynomials): a(n) = A058087(n, n-4). The
  triangle is rendered through the explicit formula of the FORMULA section of A058087
  (G. C. Greubel, May 15 2021, corrected by Sean A. Irvine, Jul 23 2022):
  T(n, k) = Sum_{j=0..k} (-1)^j*(2*n*(k-j)!/(n+k-j))*binomial(n-k+j, n-k)*binomial(n+k-j, n-k+j),
  with T(0, k) = 1. This is `tri`; it reproduces all the listed data of A000181.
* Binomial coefficients are `Nat.choose` and factorials `Nat.factorial`; the sum over j = 0..k
  is `Finset.range (k + 1)`. The natural number subtractions `k - j`, `n - k` and `n + k - j` are
  exact for j ≤ k ≤ n. The value is computed in `ℚ`, where the division by n+k-j is the ordinary
  field division (the value is in fact an integer).
* The source gives no range for n. The recurrence is asserted for every `n ≥ 8`, which is
  exactly the range in which the indices n, ..., n-4 are all at least the offset 4.
* The identity is stated in `ℚ`, with the natural number `n` cast to `ℚ`, so the subtractions
  in the polynomial coefficients are exact.
* The entry also records a different conjecture (M. van Hoeij, divisibility of
  a(n) + 2*a(n+p) + a(n+2*p) by primes p); it is not part of this statement.
-/

namespace OMA.S_oeis_a000181

/-- The triangle A058087 by its explicit formula:
T(n, k) = Sum_{j=0..k} (-1)^j*(2*n*(k-j)!/(n+k-j))*binomial(n-k+j, n-k)*binomial(n+k-j, n-k+j),
with T(0, k) = 1. -/
def tri (n k : ℕ) : ℚ :=
  if n = 0 then 1 else
    ∑ j ∈ Finset.range (k + 1),
      (-1 : ℚ) ^ j * (2 * (n : ℚ) * ((k - j).factorial : ℚ) / ((n : ℚ) + (k : ℚ) - (j : ℚ)))
        * ((n - k + j).choose (n - k) : ℚ) * ((n + k - j).choose (n - k + j) : ℚ)

/-- A000181 (offset 4): a(n) = A058087(n, n-4). -/
def a (n : ℕ) : ℚ := tri n (n - 4)

/-- The conjectured recurrence of order 4, for every `n ≥ 8`. -/
theorem main : ∀ n : ℕ, 8 ≤ n →
    3 * (2111 * (n : ℚ) - 8303) * ((n : ℚ) - 4) * (-9 + 2 * (n : ℚ)) ^ 2 * a n
      - ((n : ℚ) - 3)
        * (25332 * (n : ℚ) ^ 4 - 377236 * (n : ℚ) ^ 3 + 1898681 * (n : ℚ) ^ 2 - 3320738 * (n : ℚ) + 484000)
        * a (n - 1)
      - 2 * ((n : ℚ) - 4)
        * (12140 * (n : ℚ) ^ 4 - 118152 * (n : ℚ) ^ 3 + 337063 * (n : ℚ) ^ 2 - 377436 * (n : ℚ) + 225720)
        * a (n - 2)
      + (1052 * (n : ℚ) ^ 5 - 40656 * (n : ℚ) ^ 4 + 266063 * (n : ℚ) ^ 3 - 549153 * (n : ℚ) ^ 2 + 49850 * (n : ℚ) + 655200)
        * a (n - 3)
      + (263 * (n : ℚ) + 640) * ((n : ℚ) - 3) * (-7 + 2 * (n : ℚ)) ^ 2 * a (n - 4)
      = 0 := by
  sorry

end OMA.S_oeis_a000181
