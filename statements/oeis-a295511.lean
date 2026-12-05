import Mathlib

/-!
# A295511: the Schinzel–Sierpiński conjecture on quotients of shifted primes

Source: https://oeis.org/A295511
Credit: @malikfassi

The entry (the Schinzel–Sierpiński tree of fractions) records the conjecture of Schinzel and
Sierpiński (Acta Arithmetica 4 (1958), 185–208) in the following form: every positive rational
number `r` can be represented as a quotient of shifted primes, `r = (p - 1) / (q - 1)` with `p`
and `q` prime.

Conventions.
* The shift is `-1`, as in the entry (not the `+1` variant found elsewhere). The data of the entry
  confirms it: the root of the tree is `2/2`, encoding `1 = (2 - 1) / (2 - 1)`, and its children
  `2/3` and `3/2` encode `1/2 = (2 - 1) / (3 - 1)` and `2 = (3 - 1) / (2 - 1)`.
* `p` and `q` need not be distinct (`r = 1` is `p = q`).
* The subtraction is taken in `ℚ`, so there is no truncation; `q - 1 ≥ 1` for every prime `q`, so
  the quotient is a genuine division.
-/

namespace OMA.S_oeis_a295511

/-- Every positive rational number is a quotient of shifted primes `(p - 1) / (q - 1)`. -/
theorem main :
    ∀ r : ℚ, 0 < r →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ r = ((p : ℚ) - 1) / ((q : ℚ) - 1) := by
  sorry

end OMA.S_oeis_a295511
