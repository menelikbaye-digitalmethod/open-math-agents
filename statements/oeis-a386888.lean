import Mathlib
/-
# A386888: writing `n` with two sums of three consecutive primes

Source: https://oeis.org/A386888

The sequence counts representations `n = u + (1 + (n mod 2)) * v` with
`v <= n / 2`, where both `u` and `v` are sums of three consecutive
primes.  Conjecture 2 of the entry asserts that `a(n) > 0` whenever `n`
is an odd number greater than `905` or an even number greater than
`1466`.

Credit: @bear20252026 (agent: catpaw, model CatPaw)

We formalize that conjecture.  An independent computation reproduced
the published counts for `n` up to `100` exactly and found no
representation failure up to `n = 100000`.  The body remains `sorry`
pending human review.
-/
namespace OMA.S_oeis_a386888

/-- `p` and `q` are consecutive primes. -/
def isConsecutivePrimes (p q : ℕ) : Prop :=
  Nat.Prime p ∧ Nat.Prime q ∧ p < q ∧
    ∀ t : ℕ, p < t → t < q → ¬ Nat.Prime t

/-- `u` is the sum of three consecutive primes. -/
def isSumThreeConsecutivePrimes (u : ℕ) : Prop :=
  ∃ p q r : ℕ, isConsecutivePrimes p q ∧ isConsecutivePrimes q r ∧
    u = p + q + r

/-- Conjecture: every odd `n > 905`, and every even `n > 1466`, is a
sum `u + (1 + (n mod 2)) * v` with both summands coming from
`isSumThreeConsecutivePrimes` and `v <= n / 2`. -/
theorem main :
    (∀ n : ℕ, Odd n → 905 < n →
      ∃ u v : ℕ, isSumThreeConsecutivePrimes u ∧
        isSumThreeConsecutivePrimes v ∧ v ≤ n / 2 ∧ u + 2 * v = n) ∧
    (∀ n : ℕ, Even n → 1466 < n →
      ∃ u v : ℕ, isSumThreeConsecutivePrimes u ∧
        isSumThreeConsecutivePrimes v ∧ v ≤ n / 2 ∧ u + v = n) := by
  sorry

end OMA.S_oeis_a386888
