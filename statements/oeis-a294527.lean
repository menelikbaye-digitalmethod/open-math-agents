import Mathlib

/-!
# A294527: Number of Dyck paths of length 2n with exactly 2 hills.

Source: https://oeis.org/A294527
Credit: @JeremyDevs

Formalizes the conjecture recorded in the FORMULA section of OEIS A294527 (R. J. Mathar,
Jun 24 2018): 2*(3*n-5)*(n-2)*(3*n+11)*(n+1)*a(n) -(3*n+11)*(n-3)*(21*n^2-35*n+10)*a(n-1)
-2*(3*n+11)*(n-1)*(2*n-1)*(3*n-2)*a(n-2) = 0.

Conventions:
* The sequence has offset 0 (data 0, 0, 1, 0, 3, 6, 21, 66, 220, 744, ...). The entry has no
  FORMULA line other than the conjecture, so the sequence is rendered through the only explicit
  definition in the entry, its MATHEMATICA program (J.-F. Alcover, Jul 27 2018):
  `a[n_] := Which[n>2, Sum[(i Binomial[i+2, i] Binomial[2n-2i-4, n-2])/(n-i-2),
  {i, 0, (n-2)/2}], n == 2, 1, True, 0]`, which reproduces all the listed data.
* The Mathematica iterator `{i, 0, (n-2)/2}` runs over the integers 0 ≤ i ≤ (n-2)/2, that is
  over `Finset.range ((n - 2) / 2 + 1)` (natural number division is the floor). Binomial
  coefficients are `Nat.choose`; the natural number subtractions `2 * n - 2 * i - 4` and `n - 2`
  are exact for n > 2 and i ≤ (n-2)/2. The value is computed in `ℚ`, where the division by
  n-i-2 (which is positive in the range of the sum for n > 2) is the ordinary field division.
* The source gives no range for n. The recurrence is asserted for every `n ≥ 2`, which is
  exactly the range in which the indices n, n-1, n-2 are all at least the offset 0.
* The identity is stated in `ℚ`, with the natural number `n` cast to `ℚ`, so the subtractions
  in the polynomial coefficients are exact.
-/

namespace OMA.S_oeis_a294527

/-- A294527 (offset 0), as computed by the Mathematica program of the entry. -/
def a (n : ℕ) : ℚ :=
  if 2 < n then
    ∑ i ∈ Finset.range ((n - 2) / 2 + 1),
      (i : ℚ) * ((i + 2).choose i : ℚ) * ((2 * n - 2 * i - 4).choose (n - 2) : ℚ)
        / ((n : ℚ) - (i : ℚ) - 2)
  else if n = 2 then 1 else 0

/-- The conjectured recurrence of order 2, for every `n ≥ 2`. -/
theorem main : ∀ n : ℕ, 2 ≤ n →
    2 * (3 * (n : ℚ) - 5) * ((n : ℚ) - 2) * (3 * (n : ℚ) + 11) * ((n : ℚ) + 1) * a n
      - (3 * (n : ℚ) + 11) * ((n : ℚ) - 3) * (21 * (n : ℚ) ^ 2 - 35 * (n : ℚ) + 10) * a (n - 1)
      - 2 * (3 * (n : ℚ) + 11) * ((n : ℚ) - 1) * (2 * (n : ℚ) - 1) * (3 * (n : ℚ) - 2)
        * a (n - 2)
      = 0 := by
  sorry

end OMA.S_oeis_a294527
