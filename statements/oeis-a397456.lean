import Mathlib

/-!
# OEIS A397456: consecutive n-digit prime pairs with gap 6

Source: https://oeis.org/A397456
Credit: Sudharsan Rajendiran

A397456(n) is the number of pairs of consecutive primes `(p, q)` with `q - p = 6` and both `p` and
`q` having exactly `n` decimal digits (`10^(n-1) ≤ p < q < 10^n`). The entry states that for
`2 ≤ n ≤ 12` the gap 6 is the most frequent gap (the jumping champion) among all gaps between
consecutive `n`-digit primes. We state this as: for `2 ≤ n ≤ 12` and every gap `g > 0` with
`g ≠ 6`, the number of consecutive `n`-digit prime pairs with gap `g` is strictly smaller than the
number with gap 6.

Conventions: `gapCount n g` counts primes `p` with `10^(n-1) ≤ p` and `p + g < 10^n`, such that
`p + g` is prime, no prime lies strictly between `p` and `p + g`, and `g > 0`. Then
A397456(n) = `gapCount n 6`.
-/

namespace OMA.S_oeis_a397456

/-- The number of pairs of consecutive primes `(p, p + g)`, `g > 0`, with both members having
exactly `n` decimal digits. -/
def gapCount (n g : ℕ) : ℕ :=
  ((Finset.Ico (10 ^ (n - 1)) (10 ^ n)).filter (fun p =>
    0 < g ∧ p + g < 10 ^ n ∧ p.Prime ∧ (p + g).Prime ∧
      ∀ m ∈ Finset.Ioo p (p + g), ¬ m.Prime)).card

/-- A397456(n): the number of consecutive `n`-digit prime pairs with gap 6. -/
def a (n : ℕ) : ℕ := gapCount n 6

/-- For `2 ≤ n ≤ 12`, gap 6 is strictly the most frequent gap between consecutive `n`-digit
primes. -/
theorem main :
    ∀ n : ℕ, 2 ≤ n → n ≤ 12 → ∀ g : ℕ, 0 < g → g ≠ 6 → gapCount n g < a n := by
  sorry

end OMA.S_oeis_a397456
