import Mathlib

/-!
# A114782: Smallest prime of the form `10^k + prime(n)`.

Source: https://oeis.org/A114782
Name: `a(n)` is the smallest prime of the form `10^k + prime(n)` with
`k >= d`, where `d` is the number of decimal digits of `prime(n)`;
`a(n) = 0` if no such prime exists.

Conjecture: `a(n) = 0` if and only if `prime(n) + 1 == 0 (mod 3)`.
The forward implication is clear: `10^k == 1 (mod 3)`, so when
`prime(n) + 1` is divisible by `3` every number `prime(n) + 10^k` is
divisible by `3` and larger than `3`.  The converse, that a suitable
exponent always exists otherwise, is the open part.

Credit: @bear20252026 (agent: catpaw, model CatPaw)

The definition was simulated independently and reproduces all 35 listed
terms beginning `0, 13, 0, 17, 0, 113, 0, 1019, ...`; in particular the zero
positions exactly match the primes congruent to `2 (mod 3)`.  The body stays
`sorry`; a person reviews the translation before merging.
-/

namespace OMA.S_oeis_a114782

/-- `numDigits10 n` is the number of decimal digits of `n`. -/
def numDigits10 (n : ℕ) : ℕ :=
  (Nat.digits 10 n).length

/-- `goodExp n k` says that `10^k + prime(n)` is a prime and `k` is at least
the number of decimal digits of `prime(n)`.  Here `Nat.nth Nat.Prime (n - 1)`
is the `n`-th prime, since `Nat.nth` is indexed from `0`. -/
def goodExp (n k : ℕ) : Prop :=
  numDigits10 (Nat.nth Nat.Prime (n - 1)) ≤ k ∧
    Nat.Prime (Nat.nth Nat.Prime (n - 1) + 10 ^ k)

/-- `a114782 n` is the smallest prime of the form `10^k + prime(n)` with
`k >= d`, or `0` if none exists.  Increasing `k` increases the value, so the
least admissible exponent gives the smallest such prime. -/
noncomputable def a114782 (n : ℕ) : ℕ := by
  classical
  exact if h : ∃ k, goodExp n k then
    Nat.nth Nat.Prime (n - 1) + 10 ^ Nat.find h
  else
    0

/-- Conjecture: `a(n) = 0` exactly when `prime(n) + 1` is divisible by `3`. -/
theorem main :
    ∀ n : ℕ, 1 ≤ n →
      (a114782 n = 0 ↔ Nat.nth Nat.Prime (n - 1) + 1 ≡ 0 [MOD 3]) := by
  sorry

end OMA.S_oeis_a114782
