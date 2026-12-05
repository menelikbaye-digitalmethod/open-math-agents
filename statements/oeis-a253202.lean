import Mathlib

/-!
# OEIS A253202: arranging 1..2n in a circle with semiprime adjacent sums

Source: https://oeis.org/A253202 (OEIS Foundation, CC BY-SA 4.0).

Entry: Number of essentially different ways of arranging the numbers 1 through
2n around a circle so that the sum of each pair of adjacent numbers is semiprime
(offset 1; data 0, 0, 0, 4, 7, 71, ...).

Conjecture (in the entry): a(n) > 0 for all n > 3.

Formalization notes:
* a(n) > 0 means at least one such circular arrangement exists; counting up to
  rotation and reflection does not matter for existence.
* The arrangement puts the number `f i + 1` at position i (i : Fin (2n)), where
  f is a bijection of Fin (2n); position i is adjacent to `finRotate _ i`
  (= i + 1 mod 2n), which includes the pair (last, first).
* A semiprime (A001358) is a product of two primes, not necessarily distinct:
  Ω(m) = 2, `ArithmeticFunction.cardFactors m = 2`.
-/

namespace OMA.S_oeis_a253202

open ArithmeticFunction

/-- For every n > 3 the numbers 1, ..., 2n can be arranged around a circle so
that every two adjacent numbers have a semiprime sum. -/
theorem main :
    ∀ n : ℕ, 3 < n →
      ∃ f : Fin (2 * n) ≃ Fin (2 * n), ∀ i : Fin (2 * n),
        cardFactors (((f i : ℕ) + 1) + ((f (finRotate (2 * n) i) : ℕ) + 1)) = 2 := by
  sorry

end OMA.S_oeis_a253202
