import Mathlib

/-!
# A221701: Let K be a local ring with a principal maximal ideal J of nilpotent degree 2 with |K/J|>2; a(n) = number of D-invariant ideals in the ring R_n(K,J).

Source: https://oeis.org/A221701
Credit: @JeremyDevs

Formalizes the conjecture recorded in the FORMULA section of OEIS A221701 (R. J. Mathar,
Mar 17 2016): (n+4)*(127*n^2 -82004*n +181245)*a(n) +(127*n^3 +983454*n^2 +469493*n -5725578)*a(n-1)
+2*(-3556*n^3 -1976261*n^2 +1650923*n +5023392)*a(n-2)
+8*(2*n-3)*(1143*n^2 +332375*n -209308)*a(n-3)=0.
Note: the recurrence as printed in the entry appears to be FALSE: it already fails at n = 5 with
the listed data a(2..5) = 8, 36, 160, 696 (the left-hand side is 12993840). The theorem states
the conjecture as printed, so the expected resolution is a disproof.

Conventions:
* The sequence has offset 2 (data 8, 36, 160, 696, 2978, 12592, ...). The entry has no FORMULA
  line other than the conjecture; the sequence is rendered through the explicit formula by which
  the entry computes its terms, the MAPLE program
  `f:=(n,s)->(2*s*n-s-3*n+1)*binomial(2*n-2,n-1)-(4/n)*binomial(2*n,n-2)+2^(2*n-1);`
  `[seq(f(n,2),n=2..40)];` (the Maxima program of the entry is the same formula), that is
  a(n) = f(n, 2). It reproduces all the listed data.
* Binomial coefficients are `Nat.choose`; the natural number subtractions `2 * n - 2`, `n - 1`,
  `n - 2` and `2 * n - 1` are exact for n ≥ 2. The value is computed in `ℚ`, where `4/n` is the
  ordinary field division (the value is in fact an integer).
* The source gives no range for n. The conjecture is read as the recurrence for every `n ≥ 5`,
  which is exactly the range in which the indices n, n-1, n-2, n-3 are all at least the offset 2;
  the theorem is this universal statement (which fails at n = 5, and in fact at every n ≥ 5
  that was tested).
* The identity is stated in `ℚ`, with the natural number `n` cast to `ℚ`, so the subtractions
  in the polynomial coefficients are exact.
-/

namespace OMA.S_oeis_a221701

/-- The two-parameter formula of the Maple program of the entry. -/
def f (n s : ℕ) : ℚ :=
  (2 * (s : ℚ) * (n : ℚ) - (s : ℚ) - 3 * (n : ℚ) + 1) * ((2 * n - 2).choose (n - 1) : ℚ)
    - (4 / (n : ℚ)) * ((2 * n).choose (n - 2) : ℚ) + 2 ^ (2 * n - 1)

/-- A221701 (offset 2): a(n) = f(n, 2). -/
def a (n : ℕ) : ℚ := f n 2

/-- The conjectured recurrence of order 3, for every `n ≥ 5`. -/
theorem main : ∀ n : ℕ, 5 ≤ n →
    ((n : ℚ) + 4) * (127 * (n : ℚ) ^ 2 - 82004 * (n : ℚ) + 181245) * a n
      + (127 * (n : ℚ) ^ 3 + 983454 * (n : ℚ) ^ 2 + 469493 * (n : ℚ) - 5725578) * a (n - 1)
      + 2 * (-3556 * (n : ℚ) ^ 3 - 1976261 * (n : ℚ) ^ 2 + 1650923 * (n : ℚ) + 5023392)
        * a (n - 2)
      + 8 * (2 * (n : ℚ) - 3) * (1143 * (n : ℚ) ^ 2 + 332375 * (n : ℚ) - 209308) * a (n - 3)
      = 0 := by
  sorry

end OMA.S_oeis_a221701
