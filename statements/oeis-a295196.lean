import Mathlib

/-!
# OEIS A295196: a Fermat-type test with distances m = 3, 7, 15 from a power of two

Source: https://oeis.org/A295196
Credit: Sudharsan Rajendiran

A295196 lists the numbers `n > 1` such that `2^(n-1)` and `(2n - m) * 2^((n-1)/2 - floor(log_2 n))`
are both congruent to `1` modulo `n` for at least one of `m = 3`, `m = 7`, `m = 15`.
Conjecture 1 of the entry states that there are no
composite numbers in this sequence. We state exactly that: every member is prime. (The remarks
that there are perhaps infinitely many primes, Conjecture 2 identifying the m = 7 and m = 15 parts
with other OEIS entries, and the open-ended Conjecture 3 are not included.)

Conventions: membership is the predicate `mem n`; `(n-1)/2` is natural-number division (it is exact,
since `2^(n-1) ≡ 1 (mod n)` forces `n` odd), `floor(log_2 n)` is `Nat.log 2 n`, and the exponent
`(n-1)/2 - Nat.log 2 n` is truncated subtraction in `ℕ` (it never truncates for odd `n ≥ 3`).
The factor `2n - m` is taken in `ℤ` (it is `-1` for `n = 3`, `m = 7`), with congruences in `ℤ`.
-/

namespace OMA.S_oeis_a295196

/-- The second congruence for a given distance `m`:
`(2n - m) * 2^((n-1)/2 - floor(log_2 n)) ≡ 1 (mod n)`. -/
def cond (m n : ℕ) : Prop :=
  ((2 * n : ℤ) - m) * 2 ^ ((n - 1) / 2 - Nat.log 2 n) ≡ 1 [ZMOD n]

/-- Membership in A295196: `n > 1`, `2^(n-1) ≡ 1 (mod n)`, and the second congruence holds for at
least one of `m = 3, 7, 15`. -/
def mem (n : ℕ) : Prop :=
  1 < n ∧ 2 ^ (n - 1) ≡ 1 [MOD n] ∧ (cond 3 n ∨ cond 7 n ∨ cond 15 n)

theorem main : ∀ n : ℕ, mem n → n.Prime := by
  sorry

end OMA.S_oeis_a295196
