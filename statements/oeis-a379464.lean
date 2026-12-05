import Mathlib

/-!
# A379464: a(n) is the total number of paths starting at (0, 0), ending at (n, 0), consisting of steps (1, 1), (1, 0), (1, -3), and staying on or above y = -2.

Source: https://oeis.org/A379464
Credit: @JeremyDevs

Formalizes the conjecture recorded in the FORMULA section of OEIS A379464 (R. J. Mathar,
Jan 29 2025): D-finite with recurrence
+3*(n+4)*(3*n+4)*(3*n+8)*a(n) +3*(-63*n^3-297*n^2-349*n-60)*a(n-1)
+3*(189*n^3+270*n^2-229*n-140)*a(n-2) +15*(-63*n^3+117*n^2+44*n-64)*a(n-3)
+(689*n^3-5372*n^2+6946*n-1288)*a(n-4) +(n-4)*(201*n^2+2767*n-3011)*a(n-5)
-(n-5)*(579*n+257)*(n-4)*a(n-6) +229*(n-5)*(n-6)*(n-4)*a(n-7)=0.

Conventions:
* The sequence has offset 0 (data 1, 1, 1, 1, 4, 16, 46, 106, 226, 514, ...). The number of
  paths is rendered through the explicit sum with which the entry itself computes the terms
  (PARI program, Thomas Scheuerle, Jan 07 2025):
  a(n) = sum(k=0, floor(n/4), 3*binomial(n, k*4)*binomial(4*k+3, k)/(4*k+3)).
  Binomial coefficients are `Nat.choose`, floor(n/4) is the natural number division `n / 4`,
  the sum over k = 0..floor(n/4) is `Finset.range (n / 4 + 1)`, and the value is computed in
  `ℚ`, where the division by 4*k+3 is the ordinary field division (each quotient is in fact
  an integer).
* The source gives no range for n. The recurrence is asserted for every `n ≥ 7`, which is
  exactly the range in which the indices n, n-1, ..., n-7 are all at least the offset 0.
* The identity is stated in `ℚ`, with the natural number `n` cast to `ℚ`, so the subtractions
  in the polynomial coefficients are exact.
-/

namespace OMA.S_oeis_a379464

/-- A379464 (offset 0):
a(n) = Sum_{k=0..floor(n/4)} 3*binomial(n, 4*k)*binomial(4*k+3, k)/(4*k+3). -/
def a (n : ℕ) : ℚ :=
  ∑ k ∈ Finset.range (n / 4 + 1),
    3 * (n.choose (4 * k) : ℚ) * ((4 * k + 3).choose k : ℚ) / (4 * (k : ℚ) + 3)

/-- The conjectured recurrence of order 7, for every `n ≥ 7`. -/
theorem main : ∀ n : ℕ, 7 ≤ n →
    3 * ((n : ℚ) + 4) * (3 * (n : ℚ) + 4) * (3 * (n : ℚ) + 8) * a n
      + 3 * (-63 * (n : ℚ) ^ 3 - 297 * (n : ℚ) ^ 2 - 349 * (n : ℚ) - 60) * a (n - 1)
      + 3 * (189 * (n : ℚ) ^ 3 + 270 * (n : ℚ) ^ 2 - 229 * (n : ℚ) - 140) * a (n - 2)
      + 15 * (-63 * (n : ℚ) ^ 3 + 117 * (n : ℚ) ^ 2 + 44 * (n : ℚ) - 64) * a (n - 3)
      + (689 * (n : ℚ) ^ 3 - 5372 * (n : ℚ) ^ 2 + 6946 * (n : ℚ) - 1288) * a (n - 4)
      + ((n : ℚ) - 4) * (201 * (n : ℚ) ^ 2 + 2767 * (n : ℚ) - 3011) * a (n - 5)
      - ((n : ℚ) - 5) * (579 * (n : ℚ) + 257) * ((n : ℚ) - 4) * a (n - 6)
      + 229 * ((n : ℚ) - 5) * ((n : ℚ) - 6) * ((n : ℚ) - 4) * a (n - 7) = 0 := by
  sorry

end OMA.S_oeis_a379464
