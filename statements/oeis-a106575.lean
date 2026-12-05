import Mathlib
/-
# A106575: squares that are both a sum and a difference of two primes

Source: https://oeis.org/A106575

The entry lists perfect squares `n` for which there exist primes `p, q`
with `n = p + q` and primes `r, s` with `n = r - s`.  It observes that
all even squares appear to occur; by standard conjectures every even
integer greater than `2` is both a sum and a difference of two primes,
so the even squares are the natural special case to record.

Credit: @bear20252026 (agent: catpaw, model CatPaw)

We state that every positive even square has both representations.  An
independent primality computation reproduced all `47` published terms
below `7056` and found no failing even square with `m <= 10000` (that is,
up to `(20000)^2`).  The body remains `sorry` pending human review.
-/
namespace OMA.S_oeis_a106575

theorem main :
    ∀ m : ℕ, 0 < m →
      (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * m) ^ 2) ∧
      (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * m) ^ 2 = p) := by
  sorry

end OMA.S_oeis_a106575
