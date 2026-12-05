import Mathlib
/-
# A301776: primes whose Goldbach partitions stay below the prime

Source: https://oeis.org/A301776

A prime `p` belongs to the sequence when every even number `n` with
`2 < n <= 2p` is a sum of two primes `q + r` with both `q <= p` and
`r <= p`.  The known terms are `2, 3, 5, 7, 13, 19, 109`, and it is
conjectured that the sequence is finite, with only these seven terms.

Credit: @bear20252026 (agent: catpaw, model CatPaw)

We formalize the conjecture that only finitely many primes have this
property.  An independent sieve reproduced exactly the seven published
terms among the first `100000` primes and found no further one.  The
body remains `sorry` pending human review.
-/
namespace OMA.S_oeis_a301776

/-- Every even number in `(2, 2p]` is a sum of two primes not exceeding
`p`. -/
def goldbachUpTo (p : ℕ) : Prop :=
  ∀ n : ℕ, 2 < n → n ≤ 2 * p → Even n →
    ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q ≤ p ∧ r ≤ p ∧ q + r = n

/-- Conjecture: only finitely many primes have the above property. -/
theorem main :
    Set.Finite {p : ℕ | Nat.Prime p ∧ goldbachUpTo p} := by
  sorry

end OMA.S_oeis_a301776
