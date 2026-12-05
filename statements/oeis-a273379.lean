import Mathlib

/-!
# A273379: A missing prime two places below the greatest prime divisor

Source: https://oeis.org/A273379

The entry asks whether a term with greatest prime factor `prime(k)` can be divisible by
`prime(k-1)` while failing to be divisible by `prime(k-2)`. The subsequent comment gives
107442720 as an example.

Formalization notes
* A largely composite number is positive and has at least as many positive divisors as
  every smaller positive integer, so ties count as in A067128.
* Two successive applications of `ConsecutivePrimes` select the immediate predecessors
  of the greatest prime divisor, with no ambiguity about the indexing of primes.
* The quantified upper bound on prime divisors and the divisibility of `p` make it the
  greatest prime factor. The missing smaller prime `q` establishes membership in A273379.
* The existence question has an affirmative answer if `main` holds. A disproof would
  establish that no term of A273379 has the specified pattern.
-/

namespace OMA.S_oeis_a273379

/-- A067128 consists of positive weak records of the divisor count. -/
def LargelyComposite (n : ℕ) : Prop :=
  0 < n ∧ ∀ m : ℕ, 0 < m → m < n → m.divisors.card ≤ n.divisors.card

/-- Two primes with no prime strictly between them. -/
def ConsecutivePrimes (a b : ℕ) : Prop :=
  a.Prime ∧ b.Prime ∧ a < b ∧ ∀ t : ℕ, t.Prime → a < t → t < b → False

theorem main : ∃ n q r p : ℕ,
    LargelyComposite n ∧ ConsecutivePrimes q r ∧ ConsecutivePrimes r p ∧
    p ∣ n ∧ r ∣ n ∧ ¬ q ∣ n ∧
    (∀ t : ℕ, t.Prime → t ∣ n → t ≤ p) := by
  sorry

end OMA.S_oeis_a273379
