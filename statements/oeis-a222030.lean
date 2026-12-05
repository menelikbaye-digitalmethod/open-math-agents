import Mathlib

/-!
# A222030: Primes and quarter-squares.

Source: https://oeis.org/A222030
Author of the entry: Omar E. Pol, Feb 05 2013.

The entry says (quoted):
"It appears that there is always a prime between two consecutive quarter squares, if n >= 2."
and then
"Apparently the above comment is equivalent to the Oppermann's conjecture.
- _Omar E. Pol_, Oct 26 2013"

The claim formalized here is the second comment: the first comment's statement is
equivalent to Oppermann's conjecture. Neither side is asserted on its own.

Formalization notes.
* `qs m` is the quarter-square A002620(m) = floor(m^2/4), offset 0:
  0, 0, 1, 2, 4, 6, 9, 12, 16, 20, 25, ...
* "Consecutive quarter squares" are consecutive distinct values 0, 1, 2, 4, 6, 9, ...;
  numbering these from 0, the n-th one is qs (n+1), so "n >= 2" means the pairs
  (qs m, qs (m+1)) with m >= 3, starting with (2, 4). "Between" is strict.
  (This also matches the second comment: Oppermann's intervals are exactly these pairs.)
* Oppermann's conjecture: for every integer n > 1 there is a prime strictly between
  n(n-1) and n^2, and another strictly between n^2 and n(n+1). Here n > 1, so the
  natural number subtraction n - 1 does not truncate.
-/

namespace OMA.S_oeis_a222030

/-- A002620: quarter-squares, floor(m^2/4). -/
def qs (m : ℕ) : ℕ := m ^ 2 / 4

/-- There is always a prime strictly between two consecutive quarter squares, from (2, 4) on. -/
def QuarterSquareClaim : Prop :=
  ∀ m : ℕ, 3 ≤ m → ∃ p : ℕ, p.Prime ∧ qs m < p ∧ p < qs (m + 1)

/-- Oppermann's conjecture. -/
def Oppermann : Prop :=
  ∀ n : ℕ, 1 < n →
    (∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2) ∧
    (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1))

theorem main : QuarterSquareClaim ↔ Oppermann := by
  sorry

end OMA.S_oeis_a222030
