import Mathlib

/-!
# A379463: a(n) is the total number of paths starting at (0, 0), ending at (n, 0), consisting of steps (1, 1), (1, 0), (1, -3), and staying on or above y = -1.

Source: https://oeis.org/A379463
Credit: @JeremyDevs

Formalizes the conjecture recorded in the FORMULA section of OEIS A379463 (R. J. Mathar,
Jan 29 2025): D-finite with recurrence
3*n*(3*n+4)*(n-3)*(3*n+8)*a(n) +3*(-45*n^4+54*n^3+192*n^2-27*n-20)*a(n-1)
+9*(n-1)*(30*n^3-72*n^2-7*n+20)*a(n-2) -3*(n-1)*(n-2)*(90*n^2-234*n+95)*a(n-3)
-(n-1)*(n-2)*(n-3)*(121*n+499)*a(n-4) +229*(n-1)*(n-2)*(n-3)*(n-4)*a(n-5)=0.

Conventions:
* The sequence has offset 0 (data 1, 1, 1, 1, 3, 11, 31, 71, 150, 334, ...). The number of
  paths is rendered through the explicit sum with which the entry itself computes the terms
  (MAPLE section, R. J. Mathar, Jan 29 2025, and PARI program, Thomas Scheuerle, Jan 07 2025):
  a(n) = sum(k=0, floor(n/4), 2*binomial(n, k*4)*binomial(4*k+1, k)/(3*k+2)).
  Binomial coefficients are `Nat.choose`, floor(n/4) is the natural number division `n / 4`,
  the sum over k = 0..floor(n/4) is `Finset.range (n / 4 + 1)`, and the value is computed in
  `ℚ`, where the division by 3*k+2 is the ordinary field division (each quotient is in fact
  an integer).
* The source gives no range for n. The recurrence is asserted for every `n ≥ 5`, which is
  exactly the range in which the indices n, n-1, ..., n-5 are all at least the offset 0.
* The identity is stated in `ℚ`, with the natural number `n` cast to `ℚ`, so the subtractions
  in the polynomial coefficients are exact.
-/

namespace OMA.S_oeis_a379463

/-- A379463 (offset 0):
a(n) = Sum_{k=0..floor(n/4)} 2*binomial(n, 4*k)*binomial(4*k+1, k)/(3*k+2). -/
def a (n : ℕ) : ℚ :=
  ∑ k ∈ Finset.range (n / 4 + 1),
    2 * (n.choose (4 * k) : ℚ) * ((4 * k + 1).choose k : ℚ) / (3 * (k : ℚ) + 2)

/-- The conjectured recurrence of order 5, for every `n ≥ 5`. -/
theorem main : ∀ n : ℕ, 5 ≤ n →
    3 * (n : ℚ) * (3 * (n : ℚ) + 4) * ((n : ℚ) - 3) * (3 * (n : ℚ) + 8) * a n
      + 3 * (-45 * (n : ℚ) ^ 4 + 54 * (n : ℚ) ^ 3 + 192 * (n : ℚ) ^ 2 - 27 * (n : ℚ) - 20)
        * a (n - 1)
      + 9 * ((n : ℚ) - 1) * (30 * (n : ℚ) ^ 3 - 72 * (n : ℚ) ^ 2 - 7 * (n : ℚ) + 20)
        * a (n - 2)
      - 3 * ((n : ℚ) - 1) * ((n : ℚ) - 2) * (90 * (n : ℚ) ^ 2 - 234 * (n : ℚ) + 95)
        * a (n - 3)
      - ((n : ℚ) - 1) * ((n : ℚ) - 2) * ((n : ℚ) - 3) * (121 * (n : ℚ) + 499) * a (n - 4)
      + 229 * ((n : ℚ) - 1) * ((n : ℚ) - 2) * ((n : ℚ) - 3) * ((n : ℚ) - 4) * a (n - 5)
      = 0 := by
  sorry

end OMA.S_oeis_a379463
