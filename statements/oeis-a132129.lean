import Mathlib

/-!
# OEIS A132129

Source: https://oeis.org/A132129
Credit: @saques

A132129: largest prime with distinct digits when written in base `n` (offset 2).

Comment (Eric M. Schmidt, Oct 26 2014): for `n > 3`, `a(n)` has at most `n - 1` digits in base
`n`. Conjecture: for `n > 3`, `a(n)` has exactly `n - 1` digits in base `n`.

## Formalization notes

* The base-`n` digits of `p` are `Nat.digits n p` (least significant first, no leading zeros);
  distinct digits means this list has no duplicates (`List.Nodup`), and the number of digits is
  its length.
* A number with distinct base-`n` digits has at most `n` digits, so the set of primes with
  distinct base-`n` digits is finite; it is nonempty for `n ≥ 3` (it contains `2`). Hence `a(n)`
  is its greatest element. The theorem states that, for every `n > 3`, this set has a greatest
  element and that element has exactly `n - 1` base-`n` digits.
-/

namespace OMA.S_oeis_a132129

/-- Primes whose base-`n` digits are pairwise distinct. -/
def DistinctDigitPrimes (n : ℕ) : Set ℕ :=
  {p | p.Prime ∧ (Nat.digits n p).Nodup}

/-- Conjecture: for `n > 3`, the largest prime with distinct base-`n` digits, `a(n)`, has exactly
`n - 1` digits in base `n`. -/
theorem main : ∀ n : ℕ, 3 < n →
    ∃ p, IsGreatest (DistinctDigitPrimes n) p ∧ (Nat.digits n p).length = n - 1 := by
  sorry

end OMA.S_oeis_a132129
