import Mathlib

/-!
# A221703: Let K be a local ring with a principal maximal ideal J of nilpotent degree 3 with |K/J|>2; a(n) = number of D-invariant ideals in the ring R_n(K,J).

Source: https://oeis.org/A221703
Credit: @JeremyDevs

Formalizes the conjecture recorded in the FORMULA section of OEIS A221703 (R. J. Mathar,
Mar 15 2016): (n+2)*(101496*n^2 -9493711*n +47969511)*a(n)
+8*(12687*n^3 +14002447*n^2 -60550969*n -45758370)*a(n-1)
+4*(-1420944*n^3 -111890800*n^2 +622530778*n -414036471)*a(n-2)
+48*(2*n-7)*(152244*n^2 +6705204*n -18873683)*a(n-3)=0.

Conventions:
* The sequence has offset 2 (data 14, 66, 300, 1326, 5750, 24604, ...). The entry has no
  FORMULA line other than the conjecture; the sequence is rendered through the explicit
  formula by which the entry computes its terms, the MAPLE program
  `f:=(n,s)->(2*s*n-s-3*n+1)*binomial(2*n-2,n-1)-(4/n)*binomial(2*n,n-2)+2^(2*n-1);`
  `[seq(f(n,3),n=2..40)];` (the Maxima program of the entry is the same formula), that is
  a(n) = f(n, 3). It reproduces all the listed data.
* Binomial coefficients are `Nat.choose`; the natural number subtractions `2 * n - 2`, `n - 1`,
  `n - 2` and `2 * n - 1` are exact for n ≥ 2. The value is computed in `ℚ`, where `4/n` is the
  ordinary field division (the value is in fact an integer).
* The source gives no range for n. The recurrence is asserted for every `n ≥ 5`, which is
  exactly the range in which the indices n, n-1, n-2, n-3 are all at least the offset 2.
* The identity is stated in `ℚ`, with the natural number `n` cast to `ℚ`, so the subtractions
  in the polynomial coefficients are exact.
-/

namespace OMA.S_oeis_a221703

/-- The two-parameter formula of the Maple program of the entry. -/
def f (n s : ℕ) : ℚ :=
  (2 * (s : ℚ) * (n : ℚ) - (s : ℚ) - 3 * (n : ℚ) + 1) * ((2 * n - 2).choose (n - 1) : ℚ)
    - (4 / (n : ℚ)) * ((2 * n).choose (n - 2) : ℚ) + 2 ^ (2 * n - 1)

/-- A221703 (offset 2): a(n) = f(n, 3). -/
def a (n : ℕ) : ℚ := f n 3

/-- The conjectured recurrence of order 3, for every `n ≥ 5`. -/
theorem main : ∀ n : ℕ, 5 ≤ n →
    ((n : ℚ) + 2) * (101496 * (n : ℚ) ^ 2 - 9493711 * (n : ℚ) + 47969511) * a n
      + 8 * (12687 * (n : ℚ) ^ 3 + 14002447 * (n : ℚ) ^ 2 - 60550969 * (n : ℚ) - 45758370)
        * a (n - 1)
      + 4 * (-1420944 * (n : ℚ) ^ 3 - 111890800 * (n : ℚ) ^ 2 + 622530778 * (n : ℚ)
        - 414036471) * a (n - 2)
      + 48 * (2 * (n : ℚ) - 7) * (152244 * (n : ℚ) ^ 2 + 6705204 * (n : ℚ) - 18873683)
        * a (n - 3)
      = 0 := by
  sorry

end OMA.S_oeis_a221703
