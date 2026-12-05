import Mathlib

/-!
# A000185: a(n) = A058087(n,n-5).

Source: https://oeis.org/A000185
Credit: @JeremyDevs

Formalizes the D-finite recurrence conjectures recorded in the FORMULA section of OEIS A000185
(R. J. Mathar, Nov 02 2015):
+4*(210968408*n^2 -1603518486*n +2343057493) *a(n) +(-843873632*n^3 -4039256254*n^2
+144382575631*n -553812368850) *a(n-1) +(10453330198*n^3 -175111274403*n^2 +798927275864*n
-639098546595) *a(n-2) +(10059264970*n^3 -98879552663*n^2 +170576803994*n -134993524720) *a(n-3)
+(470894110*n^3 -5178116941*n^2 +108179055193*n -215961878286) *a(n-4) +(1708832970*n^3
-29554327949*n^2 +137453332457*n -152801514054) *a(n-5) +3*(569610990*n^2 -3742686463*n
+4740040723) *a(n-6)=0.
(241*n-1066) *(2*n-11) *(-5+n)^2 *a(n) +(-482*n^5 +10099*n^4 -79756*n^3 +285961*n^2 -426904*n
+149292) *a(n-1) -(2*n-9) *(n-3) *(248*n^3 -2229*n^2 +5065*n -7134) *a(n-2) +(-14*n^5 -49*n^4
-619*n^3 +13174*n^2 -51690*n +61248) *a(n-3) -(n-3) *(n-4) *(7*n-87) *(2*n-7) *a(n-4)= 0.

Conventions:
* The sequence has offset 5 (data 2, 24, 140, 1232, 11268, ...). Its NAME defines it as a column of
  the triangle A058087 (coefficients of the ménage hit polynomials): a(n) = A058087(n, n-5). The
  triangle is rendered through the explicit formula of the FORMULA section of A058087
  (G. C. Greubel, May 15 2021, corrected by Sean A. Irvine, Jul 23 2022):
  T(n, k) = Sum_{j=0..k} (-1)^j*(2*n*(k-j)!/(n+k-j))*binomial(n-k+j, n-k)*binomial(n+k-j, n-k+j),
  with T(0, k) = 1. This is `tri`; it reproduces all the listed data of A000185.
* Binomial coefficients are `Nat.choose` and factorials `Nat.factorial`; the sum over j = 0..k
  is `Finset.range (k + 1)`. The natural number subtractions `k - j`, `n - k` and `n + k - j` are
  exact for j ≤ k ≤ n. The value is computed in `ℚ`, where the division by n+k-j is the ordinary
  field division (the value is in fact an integer).
* The source gives no range for n. Each recurrence is asserted for every n for which all its
  indices are at least the offset 5: `n ≥ 11` for the recurrence of order 6 and `n ≥ 9` for the
  recurrence of order 4.
* The identities are stated in `ℚ`, with the natural number `n` cast to `ℚ`, so the subtractions
  in the polynomial coefficients are exact.
* The entry also records a different conjecture (M. van Hoeij, divisibility of
  a(n) + 2*a(n+p) + a(n+2*p) by primes p); it is not part of this statement.
-/

namespace OMA.S_oeis_a000185

/-- The triangle A058087 by its explicit formula:
T(n, k) = Sum_{j=0..k} (-1)^j*(2*n*(k-j)!/(n+k-j))*binomial(n-k+j, n-k)*binomial(n+k-j, n-k+j),
with T(0, k) = 1. -/
def tri (n k : ℕ) : ℚ :=
  if n = 0 then 1 else
    ∑ j ∈ Finset.range (k + 1),
      (-1 : ℚ) ^ j * (2 * (n : ℚ) * ((k - j).factorial : ℚ) / ((n : ℚ) + (k : ℚ) - (j : ℚ)))
        * ((n - k + j).choose (n - k) : ℚ) * ((n + k - j).choose (n - k + j) : ℚ)

/-- A000185 (offset 5): a(n) = A058087(n, n-5). -/
def a (n : ℕ) : ℚ := tri n (n - 5)

/-- The two conjectured recurrences (of orders 6 and 4). -/
theorem main :
    (∀ n : ℕ, 11 ≤ n →
      4 * (210968408 * (n : ℚ) ^ 2 - 1603518486 * (n : ℚ) + 2343057493) * a n
        + (-843873632 * (n : ℚ) ^ 3 - 4039256254 * (n : ℚ) ^ 2 + 144382575631 * (n : ℚ) - 553812368850)
          * a (n - 1)
        + (10453330198 * (n : ℚ) ^ 3 - 175111274403 * (n : ℚ) ^ 2 + 798927275864 * (n : ℚ) - 639098546595)
          * a (n - 2)
        + (10059264970 * (n : ℚ) ^ 3 - 98879552663 * (n : ℚ) ^ 2 + 170576803994 * (n : ℚ) - 134993524720)
          * a (n - 3)
        + (470894110 * (n : ℚ) ^ 3 - 5178116941 * (n : ℚ) ^ 2 + 108179055193 * (n : ℚ) - 215961878286)
          * a (n - 4)
        + (1708832970 * (n : ℚ) ^ 3 - 29554327949 * (n : ℚ) ^ 2 + 137453332457 * (n : ℚ) - 152801514054)
          * a (n - 5)
        + 3 * (569610990 * (n : ℚ) ^ 2 - 3742686463 * (n : ℚ) + 4740040723) * a (n - 6)
        = 0) ∧
    (∀ n : ℕ, 9 ≤ n →
      (241 * (n : ℚ) - 1066) * (2 * (n : ℚ) - 11) * (-5 + (n : ℚ)) ^ 2 * a n
        + (-482 * (n : ℚ) ^ 5 + 10099 * (n : ℚ) ^ 4 - 79756 * (n : ℚ) ^ 3 + 285961 * (n : ℚ) ^ 2 - 426904 * (n : ℚ) + 149292)
          * a (n - 1)
        - (2 * (n : ℚ) - 9) * ((n : ℚ) - 3)
          * (248 * (n : ℚ) ^ 3 - 2229 * (n : ℚ) ^ 2 + 5065 * (n : ℚ) - 7134) * a (n - 2)
        + (-14 * (n : ℚ) ^ 5 - 49 * (n : ℚ) ^ 4 - 619 * (n : ℚ) ^ 3 + 13174 * (n : ℚ) ^ 2 - 51690 * (n : ℚ) + 61248)
          * a (n - 3)
        - ((n : ℚ) - 3) * ((n : ℚ) - 4) * (7 * (n : ℚ) - 87) * (2 * (n : ℚ) - 7) * a (n - 4)
        = 0) := by
  sorry

end OMA.S_oeis_a000185
