import Mathlib

/-!
# A185371: Product of two consecutive primes divided by the next prime and rounded down

Source: https://oeis.org/A185371

Claim (from the entry, formula section): "For n > 3, prime(n)/2 < a(n) < prime(n).
prime(n) - a(n) << log(n)^2 under Cramer's conjecture. Weaker estimates follow from the
Prime Number Theorem. - Charles R Greathouse IV, Jan 26 2012"

Formalization notes.
* Offset 1: `prime n` is the n-th prime, `prime 1 = 2`, written as `Nat.nth Nat.Prime (n - 1)`.
* `a n = floor(prime(n) * prime(n+1) / prime(n+2))`, which is natural number division.
  This matches the %F line and the data 1, 2, 3, 5, 8, 11, ...
* The first claim compares `a n` with `prime(n)/2` and `prime(n)` as rational numbers.
* The second claim is the conditional estimate. Cramer's conjecture is taken in its usual
  form p(n+1) - p(n) = O(log(p(n))^2), with an explicit constant for all n >= 1. The
  conclusion `prime(n) - a(n) << log(n)^2` is stated as: there are C and N with
  prime(n) - a(n) <= C * log(n)^2 for all n >= N (for n >= 2 the factor log(n)^2 is
  bounded below, so this is the same as a bound for all n >= 2).
* The closing remark about the Prime Number Theorem names no specific estimate and is not
  formalized.
-/

namespace OMA.S_oeis_a185371

/-- The n-th prime, 1-indexed: `prime 1 = 2`. -/
noncomputable def prime (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- A185371(n) = floor(prime(n) * prime(n+1) / prime(n+2)). -/
noncomputable def a (n : ℕ) : ℕ := prime n * prime (n + 1) / prime (n + 2)

theorem main :
    (∀ n : ℕ, 3 < n → (prime n : ℚ) / 2 < a n ∧ (a n : ℚ) < prime n) ∧
    ((∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
        (prime (n + 1) : ℝ) - prime n ≤ C * Real.log (prime n) ^ 2) →
      ∃ C : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (prime n : ℝ) - a n ≤ C * Real.log n ^ 2) := by
  sorry

end OMA.S_oeis_a185371
