import Mathlib

/-!
# A073411: cototient(x) - 1 where x are the odd semiprimes (i.e., x are odd terms in A001358).

Source: https://oeis.org/A073411
Credit: @prbuckley

The sequence lists `x - φ(x) - 1` as `x` runs through the odd semiprimes (odd terms of A001358:
odd natural numbers that are a product of two primes, not necessarily distinct). A comment of
Benoit Cloitre (the author of the entry) says: if the Goldbach conjecture is true, all even
numbers appear at least once in the sequence, "since pq - phi(pq) - 1 = p + q".

The parenthetical identity is off by two when `p ≠ q`: `pq - φ(pq) - 1 = p + q - 2`. When
`x = p^2` one has `x - φ(x) - 1 = p - 1` (so `2` and `4` arise from `x = 9` and `x = 25`).
The implication itself is still correct: under Goldbach, every even integer `≥ 6` is a sum of
two odd primes `p + q`, hence appears as `pq - φ(pq) - 1 = p + q - 2`, and the two smaller
positive evens appear from those prime squares. In Lean, "all even numbers" is read as all
positive even natural numbers (every even `k` with `0 < k`); `0` is even in `ℕ` but is not a
value of the sequence.

Goldbach is stated in the usual form (every even natural number `n > 2` is a sum of two primes),
matching FormalConjectures/Wikipedia/GoldbachConjecture.lean. `Nat.totient` is Euler's `φ`.
-/

namespace OMA.S_oeis_a073411

/-- Goldbach's conjecture: every even natural number greater than 2 is a sum of two primes. -/
def GoldbachConjecture : Prop :=
  ∀ n : ℕ, 2 < n → Even n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q

/-- An odd semiprime: an odd natural number that is a product of two (not necessarily distinct)
primes. These are the odd terms of A001358. -/
def IsOddSemiprime (x : ℕ) : Prop :=
  Odd x ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ x = p * q

/-- If Goldbach's conjecture is true, then every positive even natural number appears at least
once as `x - φ(x) - 1` for an odd semiprime `x`. -/
theorem main :
    GoldbachConjecture →
      ∀ k : ℕ, 0 < k → Even k →
        ∃ x : ℕ, IsOddSemiprime x ∧ x - Nat.totient x - 1 = k := by
  sorry

end OMA.S_oeis_a073411
