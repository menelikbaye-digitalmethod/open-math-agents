import Mathlib
/-
# A042978: Stern primes

Source: https://oeis.org/A042978

A Stern prime is a prime `p` that cannot be written as `q + 2 * b ^ 2`
with `q` prime and `b > 0`.  The entry records eight such primes and
asks whether there are any others; we state the resulting finiteness
question.

Credit: @bear20252026 (agent: catpaw, model CatPaw)

An independent sieve reproduced exactly the eight published terms and
found no further Stern prime below `2 * 10 ^ 6`.  The body remains
`sorry` pending human review.
-/
namespace OMA.S_oeis_a042978

/-- `p` is a Stern prime: it is prime and not the sum of a prime and
twice a positive square. -/
def isSternPrime (p : ℕ) : Prop :=
  Nat.Prime p ∧ ¬ ∃ q b : ℕ, Nat.Prime q ∧ 0 < b ∧ p = q + 2 * b ^ 2

theorem main :
    Set.Finite {p : ℕ | isSternPrime p} := by
  sorry

end OMA.S_oeis_a042978
