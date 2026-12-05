import Mathlib

/-!
# A082397: directed aggregates of height at most 2 (Mathar's recurrence)

Source: https://oeis.org/A082397
Credit: @SSmurf

A082397 (offset 1) is the number of directed aggregates of height `≤ 2` with `n` cells:
1, 2, 5, 11, 26, 62, 153, 385, 988, 2573, 6786, ….

The conjecture formalized here (R. J. Mathar, Jun 27 2022, FORMULA section of A082397):

  D-finite with recurrence (n+2)*a(n) + (-3*n-2)*a(n-1) - n*a(n-2) + 3*n*a(n-3) = 0.

Formalization notes.
* `a` is defined by the formula of the entry (V. Jovovic, Sep 18 2003):
  `a(n) = Sum_{k=1..n} (-1)^(k+1) * binomial(n+1, k+1) * binomial(k, floor((k-1)/2))`.
  For `k ≥ 1` the truncated subtraction `k - 1` in `ℕ` is exact, and `/` on `ℕ` is the floor.
  The definition gives `a(1), a(2), … = 1, 2, 5, 11, 26, 62, 153`, as in the entry.
* The offset is 1, so the recurrence is stated for every `n` for which all four terms lie in the
  sequence, i.e. `n ≥ 4`. Terms and coefficients are in `ℤ`. It was checked numerically for
  `4 ≤ n ≤ 39`.
-/

namespace OMA.S_oeis_a082397

/-- A082397, by the formula of the entry:
`a(n) = Sum_{k=1..n} (-1)^(k+1) * binomial(n+1, k+1) * binomial(k, floor((k-1)/2))`. -/
def a (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.Icc 1 n,
    (-1) ^ (k + 1) * ((n + 1).choose (k + 1) : ℤ) * (k.choose ((k - 1) / 2) : ℤ)

/-- Mathar's conjectured recurrence, for all `n ≥ 4`. -/
theorem main : ∀ n : ℕ, 4 ≤ n →
    ((n : ℤ) + 2) * a n + (-3 * (n : ℤ) - 2) * a (n - 1) - (n : ℤ) * a (n - 2)
      + 3 * (n : ℤ) * a (n - 3) = 0 := by
  sorry

end OMA.S_oeis_a082397
