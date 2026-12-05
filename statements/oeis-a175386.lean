import Mathlib

/-!
# A175386: Denominator of `Sum_{i=1..n} (1/i) * binomial(2*n - i - 1, i - 1)`

Source: https://oeis.org/A175386

`1, 2, 6, 4, 5, 4, 7, 8, 18, 10, 11, 24, 13, 14, 30, 16, 17, 12, 19, 20, …` (offset `1`):
`a(n)` is the denominator of `s(n) = Sum_{i=1..n} (1/i) * binomial(2*n - i - 1, i - 1)`.
Conjecture (OEIS): `s(n)` is not an integer for any `n > 1`.

## Encoding

* `s n` is the rational sum `∑ i ∈ Finset.Icc 1 n, (1 / (i : ℚ)) * Nat.choose (2 * n - i - 1) (i - 1)`.
* `a n` is `(s n).den` (offset `1`).
* `main` states that for all `n > 1`, `s n` is not an integer (`¬ ∃ m : ℤ, s n = m`).
-/

namespace OMA.S_oeis_a175386

/-- The rational sum `Sum_{i=1..n} (1/i) * C(2n - i - 1, i - 1)`. -/
def s (n : ℕ) : ℚ :=
  ∑ i ∈ Finset.Icc 1 n, (1 / (i : ℚ)) * (Nat.choose (2 * n - i - 1) (i - 1) : ℚ)

/-- A175386 (offset `1`): denominator of `s n`. -/
def a (n : ℕ) : ℕ :=
  (s n).den

theorem main : ∀ n : ℕ, 1 < n → ¬ ∃ m : ℤ, s n = m := by
  sorry

end OMA.S_oeis_a175386
