import Mathlib

/-!
# Primes of the form a + b^k
The question gives examples of integers `a, b > 1` of different parities such that
`a + b^k` is prime for `k = (a mod 2), ..., n`. One of them is `4503 + 4^k`, prime for
`k = 1, ..., 14` (here `a = 4503` is odd, so `k` starts at `1`).

This file formalizes only that explicit example (the third one listed in the question).
The existence questions asked (for general `n`, fixed `a` or `b`, minimal such pairs,
finiteness) are not claimed.

Source: https://mathoverflow.net/questions/429988

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_429988

theorem main : ∀ k : ℕ, 1 ≤ k → k ≤ 14 → Nat.Prime (4503 + 4 ^ k) := by sorry

end OMA.S_mo_429988
