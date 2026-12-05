import Mathlib

/-!
# OEIS A206464: Catalan RGS that are valid falling factorial base numbers

Source: https://oeis.org/A206464
Credit: Sudharsan Rajendiran

A206464(n) (offset 0) is the number of length-`n` Catalan restricted growth strings (strings
starting with a zero digit, each following digit at most one more than the previous one) that are
valid mixed-radix numbers in falling factorial basis (the last digit is at most 1, the
second-to-last at most 2, and so on). Gionata Neri conjectured (Jun 17 2018) that
`a(n) = Sum_{k = 0..floor(n/4)} (-1)^k * C(floor(n/2) + 1 - k, k + 1) * a(n - 1 - k)` for `n ≥ 1`,
with `a(0) = 1`. We state the recurrence over `ℤ` for all `n ≥ 1` (`a 0 = 1` holds by definition).

Conventions: a string is `d : Fin n → ℕ`, read left to right; the first digit is `0`; the digit at
position `i` (0-indexed) is at most `n - i` (falling factorial condition) and `d (i+1) ≤ d i + 1`.
All digits are then at most `n`, so we search `Fintype.piFinset fun _ => Finset.range (n + 1)`.
-/

namespace OMA.S_oeis_a206464

/-- A206464(n): the number of length-`n` Catalan restricted growth strings that are valid
falling factorial base numbers. -/
def a (n : ℕ) : ℕ :=
  ((Fintype.piFinset fun _ : Fin n => Finset.range (n + 1)).filter fun d =>
    (∀ i : Fin n, i.val = 0 → d i = 0) ∧ (∀ i : Fin n, d i ≤ n - i.val) ∧
      ∀ i j : Fin n, j.val = i.val + 1 → d j ≤ d i + 1).card

theorem main : ∀ n : ℕ, 1 ≤ n →
    (a n : ℤ) = ∑ k ∈ Finset.range (n / 4 + 1),
      (-1) ^ k * ((Nat.choose (n / 2 + 1 - k) (k + 1) : ℕ) : ℤ) * (a (n - 1 - k) : ℤ) := by
  sorry

end OMA.S_oeis_a206464
