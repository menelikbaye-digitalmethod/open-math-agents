import Mathlib

/-!
# A045739: Number of edges in all noncrossing forests on n nodes on a circle.

Source: https://oeis.org/A045739
Credit: @JeremyDevs

Formalizes the conjecture recorded in the FORMULA section of OEIS A045739 (R. J. Mathar,
Jul 26 2022): D-finite with recurrence
-8*(n-1)*(42011*n-237357)*(2*n-1)*a(n) -2*(2*n-3)*(168044*n^2+2298095*n-1588326)*a(n-1)
+2*(-8750238*n^3+268256261*n^2-1419101561*n+1999934970)*a(n-2)
+4*(137297737*n^3-1755498200*n^2+7473395243*n-10564858105)*a(n-3)
+5*(25384204*n^3-350504439*n^2+1587560537*n-2286713022)*a(n-4)
-25*(n-4)*(n-7)*(3362075*n-9824604)*a(n-5)=0.

Conventions:
* The sequence has offset 2 (data 1, 9, 70, 535, 4101, 31633, ...). The number of edges is
  rendered through the explicit formula of the FORMULA section of the entry:
  a(n) = Sum_{k=1..n-1} k*binomial(n, k+1)*binomial(n+2*k-1, k)/(n+k).
  Binomial coefficients are `Nat.choose`, the sum over k = 1..n-1 is `Finset.Ico 1 n`, and the
  value is computed in `ℚ`, where the division by n+k is the ordinary field division (each
  quotient is in fact an integer). The subtraction in n+2*k-1 is a natural number
  subtraction, which is exact since k ≥ 1.
* The source gives no range for n. The recurrence is asserted for every `n ≥ 7`, which is
  exactly the range in which the indices n, n-1, ..., n-5 are all at least the offset 2.
* The identity is stated in `ℚ`, with the natural number `n` cast to `ℚ`, so the subtractions
  in the polynomial coefficients are exact.
-/

namespace OMA.S_oeis_a045739

/-- A045739 (offset 2): a(n) = Sum_{k=1..n-1} k*binomial(n, k+1)*binomial(n+2*k-1, k)/(n+k). -/
def a (n : ℕ) : ℚ :=
  ∑ k ∈ Finset.Ico 1 n,
    (k : ℚ) * (n.choose (k + 1) : ℚ) * ((n + 2 * k - 1).choose k : ℚ) / ((n : ℚ) + (k : ℚ))

/-- The conjectured recurrence of order 5, for every `n ≥ 7`. -/
theorem main : ∀ n : ℕ, 7 ≤ n →
    -8 * ((n : ℚ) - 1) * (42011 * (n : ℚ) - 237357) * (2 * (n : ℚ) - 1) * a n
      - 2 * (2 * (n : ℚ) - 3) * (168044 * (n : ℚ) ^ 2 + 2298095 * (n : ℚ) - 1588326)
        * a (n - 1)
      + 2 * (-8750238 * (n : ℚ) ^ 3 + 268256261 * (n : ℚ) ^ 2 - 1419101561 * (n : ℚ)
          + 1999934970) * a (n - 2)
      + 4 * (137297737 * (n : ℚ) ^ 3 - 1755498200 * (n : ℚ) ^ 2 + 7473395243 * (n : ℚ)
          - 10564858105) * a (n - 3)
      + 5 * (25384204 * (n : ℚ) ^ 3 - 350504439 * (n : ℚ) ^ 2 + 1587560537 * (n : ℚ)
          - 2286713022) * a (n - 4)
      - 25 * ((n : ℚ) - 4) * ((n : ℚ) - 7) * (3362075 * (n : ℚ) - 9824604) * a (n - 5) = 0 := by
  sorry

end OMA.S_oeis_a045739
