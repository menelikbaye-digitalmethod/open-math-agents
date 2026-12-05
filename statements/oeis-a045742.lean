import Mathlib

/-!
# A045742: Number of interior faces in all noncrossing connected graphs on n nodes on a circle.

Source: https://oeis.org/A045742
Credit: @JeremyDevs

Formalizes the conjecture recorded in the FORMULA section of OEIS A045742 (R. J. Mathar,
Jul 26 2022): D-finite with recurrence
n*(n-1)*(523*n-1993)*a(n) -6*(n-1)*(759*n^2-6019*n+12790)*a(n-1)
-12*(n-2)*(4707*n^2-17937*n+6260)*a(n-2) +72*(3*n-10)*(759*n-2224)*(3*n-11)*a(n-3)=0.

Conventions:
* The sequence has offset 2 (data 0, 1, 13, 141, 1456, 14778, ...). The number of faces is
  rendered through the explicit formula of the FORMULA section of the entry:
  a(n) = Sum_{k=1..n-2} k*binomial(n+k-2, k)*binomial(3*n-3, n-2-k)/(n-1).
  Binomial coefficients are `Nat.choose`, the sum over k = 1..n-2 is `Finset.Ico 1 (n - 1)`,
  and the value is computed in `ℚ`, where the division by n-1 is the ordinary field division
  (the quotient is in fact an integer). The subtractions inside the binomial coefficients are
  natural number subtractions, which are exact for n ≥ 2 and 1 ≤ k ≤ n-2.
* The source gives no range for n. The recurrence is asserted for every `n ≥ 5`, which is
  exactly the range in which the indices n, n-1, n-2, n-3 are all at least the offset 2.
* The identity is stated in `ℚ`, with the natural number `n` cast to `ℚ`, so the subtractions
  in the polynomial coefficients are exact.
-/

namespace OMA.S_oeis_a045742

/-- A045742 (offset 2):
a(n) = Sum_{k=1..n-2} k*binomial(n+k-2, k)*binomial(3*n-3, n-2-k)/(n-1). -/
def a (n : ℕ) : ℚ :=
  (∑ k ∈ Finset.Ico 1 (n - 1),
    (k : ℚ) * ((n + k - 2).choose k : ℚ) * ((3 * n - 3).choose (n - 2 - k) : ℚ))
    / ((n : ℚ) - 1)

/-- The conjectured recurrence of order 3, for every `n ≥ 5`. -/
theorem main : ∀ n : ℕ, 5 ≤ n →
    (n : ℚ) * ((n : ℚ) - 1) * (523 * (n : ℚ) - 1993) * a n
      - 6 * ((n : ℚ) - 1) * (759 * (n : ℚ) ^ 2 - 6019 * (n : ℚ) + 12790) * a (n - 1)
      - 12 * ((n : ℚ) - 2) * (4707 * (n : ℚ) ^ 2 - 17937 * (n : ℚ) + 6260) * a (n - 2)
      + 72 * (3 * (n : ℚ) - 10) * (759 * (n : ℚ) - 2224) * (3 * (n : ℚ) - 11) * a (n - 3)
      = 0 := by
  sorry

end OMA.S_oeis_a045742
