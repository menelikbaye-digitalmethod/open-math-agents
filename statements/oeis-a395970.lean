import Mathlib

/-!
# OEIS A395970: nonprime sequence where a(n) shares a factor with exactly n other terms

Source: https://oeis.org/A395970
Credit: Sudharsan Rajendiran

A395970 is the lexicographically earliest sequence `a(0), a(1), ...` of nonprime (positive)
integers such that each `a(n)` shares a factor with exactly `n` other terms. Scott R. Shannon
observed (May 2026) that the squares of primes never appear as terms for the terms studied (apart
from `a(1) = 4`), and conjectured that this is true for all `n > 1`.

Conventions: offset 0 as in OEIS. Two terms share a factor when their gcd exceeds 1; the other terms
sharing a factor with `a(n)` are the indices `m ≠ n` with `1 < gcd(a(m), a(n))`, and their number is
measured with `Set.encard` (so an infinite set never counts as `n`). Terms are not required to be
distinct (the name does not ask for it). Lexicographically earliest is expressed by the usual
characterization: each `a(n)` is the least value `v` such that some admissible infinite sequence
agrees with `a` before index `n` and takes the value `v` at `n`. The conjecture is stated for every
sequence with this property.
-/

namespace OMA.S_oeis_a395970

/-- The admissible sequences: positive nonprime terms, and each term `f n` shares a factor with
exactly `n` other terms. -/
def Valid (f : ℕ → ℕ) : Prop :=
  (∀ n, 0 < f n ∧ ¬ (f n).Prime) ∧
  ∀ n, {m : ℕ | m ≠ n ∧ 1 < Nat.gcd (f m) (f n)}.encard = n

/-- `a` is the lexicographically earliest admissible sequence (this characterizes A395970). -/
def IsLexEarliest (a : ℕ → ℕ) : Prop :=
  ∀ n, a n = sInf {v : ℕ | ∃ f, Valid f ∧ (∀ i, i < n → f i = a i) ∧ f n = v}

/-- Conjecture: for `n > 1`, `a(n)` is not the square of a prime. -/
theorem main : ∀ a : ℕ → ℕ, IsLexEarliest a → ∀ n : ℕ, 1 < n →
    ¬ ∃ p : ℕ, p.Prime ∧ a n = p ^ 2 := by
  sorry

end OMA.S_oeis_a395970
