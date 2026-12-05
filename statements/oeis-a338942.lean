import Mathlib.Data.Nat.Basic

/-!
# A338942: Lexicographically earliest sequence of distinct positive terms such that a(n) is present in 3*a(n+1).

Source: https://oeis.org/A338942 (Jason Yuen's conjecture, December 22, 2024).
Sequence by Eric Angelini and Carole Dubois (November 17, 2020).
OEIS text: OEIS Foundation, CC BY-SA 4.0.
Credit: @ddanila

The sequence begins 1, 4, 8, 6, 2, 7, 9, 3, 10, 34.

"Present" means a contiguous substring of the usual decimal representation,
without leading zeroes. The arithmetic decomposition below permits an empty
prefix and suffix, and preserves zeroes inside the suffix.

Lean indices start at zero: `a 0` is OEIS a(1). Thus the printed cutoff
n >= 222 becomes n >= 221 here. Existence is part of the conclusion;
the recurrence is asserted for every sequence satisfying the greedy rule.
-/

namespace OMA.S_oeis_a338942

/-- The positive integer `a` occurs contiguously in the decimal digits of `b`.
`d+1` is its digit length; `p` is the prefix and `r` the `s`-digit suffix. -/
def Contains (a b : ℕ) : Prop :=
  ∃ d p s r : ℕ, 10^d ≤ a ∧ a < 10^(d+1) ∧
    r < 10^s ∧ b = (p*10^(d+1)+a)*10^s+r

/-- Start at 1 and always choose the least unused positive valid successor.
This expresses the lexicographically earliest sequence; no recurrence is
included in its definition. -/
def IsSequence (a : ℕ → ℕ) : Prop :=
  a 0 = 1 ∧ ∀ n, 0 < a (n+1) ∧
    (∀ j ≤ n, a (n+1) ≠ a j) ∧ Contains (a n) (3*a (n+1)) ∧
    ∀ b, 0 < b → Contains (a n) (3*b) →
      (∀ j ≤ n, b ≠ a j) → a (n+1) ≤ b

theorem main : (∃ a, IsSequence a) ∧
    ∀ a, IsSequence a → ∀ n, 221 ≤ n → a n = 100*a (n-16) := by
  sorry

end OMA.S_oeis_a338942
