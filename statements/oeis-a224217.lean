import Mathlib

/-!
# OEIS A224217: all terms are congruent to four modulo six

Source: https://oeis.org/A224217

A224217 lists the numbers `b` for which `b^2 + 4*b + 9` is prime.
The comments state that all terms are congruent to 4 modulo 6.

## Formalization notes

* Use the polynomial in the sequence name to determine membership.
* The domain is `ℕ`. The polynomial at 0 is 9, so including 0 preserves the sequence.
* Evaluating the polynomial through 124 gives the listed terms
  4, 10, 34, 46, 70, 76, 94, 112 and 124.
-/

namespace OMA.S_oeis_a224217

theorem main : ∀ b : ℕ, (b ^ 2 + 4 * b + 9).Prime → b % 6 = 4 := by
  sorry

end OMA.S_oeis_a224217
