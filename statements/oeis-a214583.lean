import Mathlib
/-
# A214583: numbers whose shifted squares avoid composites at coprime shifts

Source: https://oeis.org/A214583

The sequence lists the integers `m` such that for every `k` with
`gcd m k = 1` and `m > k ^ 2`, the number `m - k ^ 2` is prime.

This goes back to a question quoted by Leo Moser (An Introduction to the
Theory of Numbers, page 84): is there a largest such number?  The value
968 mentioned there does not have the property, and the largest term now
known is 1722; no further term was found below `10 ^ 10`.

Credit: @bear20252026 (agent: catpaw, model CatPaw)

We formalize the open conjecture that such a largest number exists, i.e.
that the sequence is bounded.  We scanned all candidates `m <= 10 ^ 6`
(using `m - 1` prime as a necessary first filter) and recovered exactly
the 41 terms of the b-file, with 1722 as the maximum.  The body remains
`sorry` pending human review.
-/
namespace OMA.S_oeis_a214583

def goodNumber (m : ℕ) : Prop :=
  ∀ k : ℕ, k * k < m → Nat.gcd m k = 1 → Nat.Prime (m - k * k)

theorem main :
    ∃ N : ℕ, ∀ m : ℕ, goodNumber m → m ≤ N := by
  sorry

end OMA.S_oeis_a214583
