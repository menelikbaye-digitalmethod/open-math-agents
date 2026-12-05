import Mathlib

/-!
# A187467: least `k > 1` with `prime k * 2 ^ n - 1` prime

Source: https://oeis.org/A187467
Credit: @trnorga

`a n` is the least `k > 1` such that `p k * 2 ^ n - 1` is prime, and `0` if there is no such `k`,
where `p` is the sequence of primes.

The entry conjectures that `a 42228` is the first zero term of the sequence.
-/

namespace OMA.S_oeis_a187467

/-- The `k`-th prime, counting from `prime 1 = 2`. -/
noncomputable def prime (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)

/-- `k` is a witness for `n` when `k > 1` and `prime k * 2 ^ n - 1` is prime. -/
def IsWitness (n k : ℕ) : Prop := 2 ≤ k ∧ (prime k * 2 ^ n - 1).Prime

/-- OEIS A187467: the least witness `k` for `n`, or `0` when `n` has no witness. The infimum of
the empty set of naturals is `0`, so `sInf` gives exactly `0` when no witness exists. -/
noncomputable def a (n : ℕ) : ℕ := sInf {k : ℕ | IsWitness n k}

/-- The conjecture of A187467: `a 42228` is the first zero term, i.e. `42228` has no witness while
every `n` with `1 <= n < 42228` does have one. -/
theorem main : a 42228 = 0 ∧ ∀ n : ℕ, 1 ≤ n → n < 42228 → a n ≠ 0 := by
  sorry

end OMA.S_oeis_a187467
