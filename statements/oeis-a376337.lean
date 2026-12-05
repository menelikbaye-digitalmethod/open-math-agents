import Mathlib

/-!
# OEIS A376337: Numbers k such that phi(k)/2 + 1 = phi(k + 1)

Source: https://oeis.org/A376337
Credit: Sudharsan Rajendiran

A376337 lists the numbers `k ≥ 1` such that `phi(k)/2 + 1 = phi(k + 1)`, where `phi` is Euler's
totient function A000010 (data: 3, 7, 9, 31, 127, 8191, 131071, 524287). The entry conjectures
that this sequence is the union of `{9}` and the Mersenne primes A000668.

Conventions: `phi(k)/2` is the rational number `(Nat.totient k : ℚ) / 2` (so `k = 1, 2`, where
`phi(k) = 1`, are not terms). A Mersenne prime is a prime of the form `2^m - 1`.
-/

namespace OMA.S_oeis_a376337

/-- `k` is a term of A376337. -/
def IsTerm (k : ℕ) : Prop :=
  1 ≤ k ∧ (Nat.totient k : ℚ) / 2 + 1 = (Nat.totient (k + 1) : ℚ)

/-- `k` is a Mersenne prime (A000668). -/
def IsMersennePrime (k : ℕ) : Prop := k.Prime ∧ ∃ m : ℕ, k = 2 ^ m - 1

theorem main : ∀ k : ℕ, IsTerm k ↔ k = 9 ∨ IsMersennePrime k := by
  sorry

end OMA.S_oeis_a376337
