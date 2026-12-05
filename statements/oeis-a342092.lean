import Mathlib

/-!
# A342092: Odd numbers k such that if k = A001065(m) for some m then m is a squarefree semiprime (A006881).

Source: https://oeis.org/A342092
Credit: @sobrien032

Conjecture (first comment, revision 17):
"Assuming that every even number above 6 is the sum of 2 distinct prime numbers, p + q
(a slightly stronger version of the Goldbach conjecture), then every odd number m above 7 is
of the form 1 + p + q, so A001065(p*q) = m. If this is true, then 5 is the only odd
untouchable number (A005114)."

A001065 has offset `1,4`. On positive inputs `n` it is the aliquot sum `s(n)`, the sum
of the positive divisors strictly less than `n`, equivalently `sigma(n) - n`, as used in
A342092's Mathematica code. The empty sum gives `s(1) = 0`. The Lean definition extends
this by an empty sum at 0, outside the OEIS range of inputs.

A005114 has offset `1,1`. An untouchable number is a positive integer `k` for which no
positive integer `n` satisfies `s(n) = k`. A006881 has offset `1,1` and lists products
of two distinct primes. The same two primes witness both equalities in the first
conclusion. The words "If this is true" refer to that odd-number representation.
All variables range over natural numbers, and both uses of "above" are strict.

A342092 has offset `1,1`, with first term 5. Its title and Alanen comment define the
almost untouchable numbers: odd `k` such that every positive preimage of `k` under
`s` is a product of two distinct primes, with vacuous membership if there is no
preimage. The conjecture uses ordinary untouchability and makes no claim about the
indexed terms of A342092. The entry contains no separate conjecture. The example for
13 prints `s(n) = 9` where the stated witnesses 27 and 35 both have aliquot sum 13.
-/

namespace OMA.S_oeis_a342092

/-- A001065 at positive inputs, the sum of positive proper divisors. -/
def aliquotSum (n : ℕ) : ℕ := ∑ d ∈ n.properDivisors, d

/-- Membership in A005114, the positive values outside the range of A001065. -/
def Untouchable (k : ℕ) : Prop := 0 < k ∧ ∀ n : ℕ, 0 < n → aliquotSum n ≠ k

/-- The stated distinct-prime Goldbach premise. -/
def DistinctGoldbach : Prop :=
  ∀ n : ℕ, Even n → 6 < n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ n = p + q

/-- The stated representation of odd numbers above 7. -/
def OddAliquotRepresentation : Prop :=
  ∀ m : ℕ, Odd m → 7 < m →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ m = 1 + p + q ∧ aliquotSum (p * q) = m

/-- Distinct-prime Goldbach gives the odd-number representation, which gives uniqueness. -/
theorem main :
    (DistinctGoldbach → OddAliquotRepresentation) ∧
    (OddAliquotRepresentation → ∀ k : ℕ, (Odd k ∧ Untouchable k) ↔ k = 5) := by
  sorry

end OMA.S_oeis_a342092
