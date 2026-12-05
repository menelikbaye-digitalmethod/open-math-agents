import Mathlib

/-!
# A087612: a divisibility sequence derived from Lehmer's polynomial

Source: https://oeis.org/A087612
Credit: @trnorga

A087612 is the sequence of square roots of the terms of A059928, the periodic-point counting
sequence of the toral automorphism of the 10-torus given by the companion matrix `A` of the
Lehmer polynomial `x^10 + x^9 - x^7 - x^6 - x^5 - x^4 - x^3 + x + 1`:

  `a(n) = sqrt(|det(A^n - I)|)`   (`I` the 10x10 identity matrix),

see the FORMULA line of A059928 and the PARI program of Michel Marcus given there.  Over `ℤ` the
definition below takes `Matrix.det` of `A^n - 1` and then `natAbs`, `Nat.sqrt` (the value is
always a perfect square, which is what makes A059928 all squares).

The entry states: *The sequence is conjectured to contain an infinite number of primes.*
(T. D. Noe, Sep 15 2003.)  That is the statement below, with `0 < n` because the sequence is
indexed from `n = 1` (at `n = 0` the determinant vanishes, giving the degenerate value `0`).

Remark recorded from the same comment, not part of the statement: as shown by Everest and Ward,
apart from finitely many composite `n`, `a(n)` can be prime only when `n` itself is prime; for
this sequence `n = 23 * 47 = 1081` is the largest composite index known to give a prime term.
-/

namespace OMA.S_oeis_a087612

/-- Coefficients of `x^0, x^1, ..., x^9` in the Lehmer polynomial
`x^10 + x^9 - x^7 - x^6 - x^5 - x^4 - x^3 + x + 1`. -/
def lehmerCoeff (i : Fin 10) : ℤ :=
  if (i : ℕ) = 0 then 1
  else if (i : ℕ) = 1 then 1
  else if (i : ℕ) = 2 then 0
  else if (i : ℕ) = 3 then -1
  else if (i : ℕ) = 8 then 0
  else if (i : ℕ) = 9 then 1
  else -1

/-- The companion matrix of the Lehmer polynomial, in the normalisation used by the OEIS
programs: a `1` on the subdiagonal `(i, j)` with `i = j + 1`, and the last column
`j = 9` equal to `-(coefficient of x^i)`.  Its characteristic polynomial is
`x^10 + x^9 - x^7 - x^6 - x^5 - x^4 - x^3 + x + 1`. -/
def lehmerMat : Matrix (Fin 10) (Fin 10) ℤ :=
  fun i j =>
    if (j : ℕ) = 9 then -lehmerCoeff i
    else if (i : ℕ) = (j : ℕ) + 1 then 1
    else 0

/-- A087612: `a(n) = sqrt(|det(A^n - I)|)`. -/
def a (n : ℕ) : ℕ := (Matrix.det (lehmerMat ^ n - 1)).natAbs.sqrt

theorem main : Set.Infinite {n : ℕ | 0 < n ∧ (a n).Prime} := by
  sorry

end OMA.S_oeis_a087612
