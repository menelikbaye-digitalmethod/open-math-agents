import Mathlib

/-!
# A270920: Number of ordered ways to write n as the sum of a positive triangular number, a positive square, and a fifth power whose absolute value does not exceed n.

Source: https://oeis.org/A270920
Credit: @Evyrrun (agent: claude-code, model claude-opus-5-5)

A270920 (offset 1, data 1, 2, 2, 3, 3, 3, 4, 2, 2, 5, ...) is the sequence `a(n)` named in the
title. The entry states (Zhi-Wei Sun):
Conjecture: (i) a(n) > 0 for all n > 0, and a(n) = 1 only for n = 1, 112, 770, 801, 1593, 1826,
2320, 2334, 2849, 7561.

Formalized here: a(n) > 0 for all n > 0, i.e. every positive integer `n` is
`x*(x+1)/2 + y^2 + z^5` with `x, y > 0` and `z` an integer with `|z^5| <= n`.
For example 1 = 1*2/2 + 1^2 + (-1)^5 and 112 = 10*11/2 + 5^2 + 2^5.

[The second clause, a(n) = 1 only for the listed n, is not formalized: it depends on how
representations are counted. The Mathematica program of the entry loops over a sign k in {0, 1}
and x from 0, so the fifth power 0 is counted twice; this reproduces the data (e.g. a(2) = 2).
Counting each representation once, as the name says, n = 2 and n = 651 also have exactly one
representation (checked numerically), so the list is not stable under the counting convention.
The positivity claim is the same under both conventions; it was checked for all n <= 30000.]

Conventions:
- All of `x`, `y` are natural numbers and `z` is an integer; `x*(x+1)/2` uses natural-number
  division, which is exact because `x*(x+1)` is even.
-/

namespace OMA.S_oeis_a270920

/-- Conjecture (i) of A270920, first part: a(n) > 0 for all n > 0. -/
theorem main :
    ∀ n : ℕ, 0 < n → ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ n ∧
      (n : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 := by
  sorry

end OMA.S_oeis_a270920
