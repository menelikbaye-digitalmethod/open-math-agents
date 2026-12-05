import Mathlib

/-!
# A129833: a(n) = Sum_{k=0..n} binomial(n+1, k+1) * binomial(n, k) * k!

Source: https://oeis.org/A129833
Credit: @gaudinfrederic

Conjectures (R. J. Mathar, in the comments of A129833): the sequence satisfies
the two linear recurrences

  `(n+1)*a(n) - n*(2*n+5)*a(n-1) + (n-1)*(n^2+6*n+3)*a(n-2)
     - (n-2)*(3*n^2-2)*a(n-3) + (n-2)*(n-3)*(3*n-4)*a(n-4)
     - (n-4)*(n-3)^2*a(n-5) = 0`,

  `(n+1)*(n^2-4*n+2)*a(n) - n*(2*n^3-5*n^2-6*n+3)*a(n-1)
     + n*(n-1)*(n^3-2*n^2-2*n-2)*a(n-2)
     - (n-2)*(n^2-2*n-1)*(n-1)^2*a(n-3) = 0`.

## Encoding

* `a` is defined over `ℕ`; the recurrences are stated over `ℤ` since they have
  negative coefficients.
* The source gives no explicit ranges; following the convention used in the
  other formalized D-finite conjectures, each recurrence is quantified from
  the smallest `n` for which all its terms are defined: `n ≥ 5` for the first
  (`a (n - 5)` occurs) and `n ≥ 3` for the second (`a (n - 3)` occurs).
  Both were checked against the OEIS data for `n ≤ 10`.
-/

namespace OMA.S_oeis_a129833

/-- `a n = ∑_{k=0}^{n} C(n+1, k+1) * C(n, k) * k!`. -/
def a (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), Nat.choose (n + 1) (k + 1) * Nat.choose n k * k.factorial

/-- The conjectures on A129833. -/
theorem main :
    (∀ n : ℕ, 5 ≤ n →
      (n + 1 : ℤ) * a n - (n : ℤ) * (2 * n + 5 : ℤ) * a (n - 1) +
        (n - 1 : ℤ) * ((n : ℤ) ^ 2 + 6 * n + 3) * a (n - 2) -
        (n - 2 : ℤ) * (3 * (n : ℤ) ^ 2 - 2) * a (n - 3) +
        (n - 2 : ℤ) * ((n : ℤ) - 3) * (3 * n - 4 : ℤ) * a (n - 4) -
        ((n : ℤ) - 4) * ((n : ℤ) - 3) ^ 2 * a (n - 5) = 0) ∧
    (∀ n : ℕ, 3 ≤ n →
      (n + 1 : ℤ) * ((n : ℤ) ^ 2 - 4 * n + 2) * a n -
        (n : ℤ) * (2 * (n : ℤ) ^ 3 - 5 * (n : ℤ) ^ 2 - 6 * n + 3) * a (n - 1) +
        (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) ^ 3 - 2 * (n : ℤ) ^ 2 - 2 * n - 2) * a (n - 2) -
        ((n : ℤ) - 2) * ((n : ℤ) ^ 2 - 2 * n - 1) * ((n : ℤ) - 1) ^ 2 * a (n - 3) = 0) := by
  sorry

end OMA.S_oeis_a129833
