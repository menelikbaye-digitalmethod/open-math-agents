import Mathlib

/-!
# A108430: Number of d steps in all paths from (0,0) to (3n,0) that stay in the first quadrant (but may touch the horizontal axis), consisting of steps u=(2,1), U=(1,2), or d=(1,-1).

Source: https://oeis.org/A108430
Credit: @JeremyDevs

Formalizes the conjecture recorded in the FORMULA section of OEIS A108430 (R. J. Mathar,
Jul 24 2022): D-finite with recurrence
n*(2*n+1)*(23982*n-28681)*a(n) +(-640736*n^3+1168048*n^2-901220*n+247035)*a(n-1)
+(1196488*n^3-6448608*n^2+10992587*n-5911365)*a(n-2) +2*(2*n-5)*(28283*n-6993)*(n-3)*a(n-3)=0.

Conventions:
* The sequence has offset 1 (data 3, 31, 311, 3151, 32299, 334335, ...). The number of steps
  is rendered through the explicit formula of the FORMULA section of the entry:
  a(n) = (1/n)*sum(k*binomial(n,2n-k)*binomial(n+k,n-1), k=n..2n).
  Binomial coefficients are `Nat.choose`, the sum over k = n..2n is `Finset.Ico n (2 * n + 1)`,
  and the value is computed in `ℚ`, where the factor 1/n is the ordinary field division (the
  quotient is in fact an integer). The subtractions 2n-k and n-1 are natural number
  subtractions, which are exact for n ≥ 1 and n ≤ k ≤ 2n.
* The source gives no range for n. The recurrence is asserted for every `n ≥ 4`, which is
  exactly the range in which the indices n, n-1, n-2, n-3 are all at least the offset 1.
* The identity is stated in `ℚ`, with the natural number `n` cast to `ℚ`, so the subtractions
  in the polynomial coefficients are exact.
-/

namespace OMA.S_oeis_a108430

/-- A108430 (offset 1): a(n) = (1/n)*Sum_{k=n..2n} k*binomial(n,2n-k)*binomial(n+k,n-1). -/
def a (n : ℕ) : ℚ :=
  (1 / (n : ℚ)) * ∑ k ∈ Finset.Ico n (2 * n + 1),
    (k : ℚ) * (n.choose (2 * n - k) : ℚ) * ((n + k).choose (n - 1) : ℚ)

/-- The conjectured recurrence of order 3, for every `n ≥ 4`. -/
theorem main : ∀ n : ℕ, 4 ≤ n →
    (n : ℚ) * (2 * (n : ℚ) + 1) * (23982 * (n : ℚ) - 28681) * a n
      + (-640736 * (n : ℚ) ^ 3 + 1168048 * (n : ℚ) ^ 2 - 901220 * (n : ℚ) + 247035) * a (n - 1)
      + (1196488 * (n : ℚ) ^ 3 - 6448608 * (n : ℚ) ^ 2 + 10992587 * (n : ℚ) - 5911365)
        * a (n - 2)
      + 2 * (2 * (n : ℚ) - 5) * (28283 * (n : ℚ) - 6993) * ((n : ℚ) - 3) * a (n - 3) = 0 := by
  sorry

end OMA.S_oeis_a108430
