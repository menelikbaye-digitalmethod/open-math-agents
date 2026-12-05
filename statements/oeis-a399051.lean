import Mathlib

/-!
# OEIS A399051: a Fortunate-type function for the odd primorial

Source: https://oeis.org/A399051
Credit: Sudharsan Rajendiran

A399051(n) (offset 3) is the least even number `c` such that `prime(n)#/2 - c` is a prime greater
than `prime(n)`. Hossein Sadeghpour (Aug 2026) conjectures that `a(n) < prime(n)^2` always, in analogy
with Fortune's conjecture. We state this for all `n ≥ 3`.

Conventions: `prime n` is the `n`-th prime with `prime 1 = 2`, i.e. `Nat.nth Nat.Prime (n - 1)`;
`prime(n)#` is Mathlib's `primorial (prime n)`, the product of the primes `≤ prime n`. The candidates
`c` are positive even naturals (`c = 0` never qualifies since `prime(n)#/2` is composite for `n ≥ 3`);
natural subtraction is harmless because a truncated value `0` is not prime. A valid `c` always exists
(any prime strictly between `prime n` and `prime(n)#/2` gives one), so `sInf` is not degenerate.
-/

namespace OMA.S_oeis_a399051

/-- The `n`-th prime, 1-indexed: `prime 1 = 2`. -/
noncomputable def prime (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- A399051(n): the least positive even `c` with `prime(n)#/2 - c` a prime greater than `prime n`. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {c : ℕ | 0 < c ∧ Even c ∧ (primorial (prime n) / 2 - c).Prime ∧
    prime n < primorial (prime n) / 2 - c}

/-- Conjecture: `a(n) < prime(n)^2` for all `n ≥ 3`. -/
theorem main : ∀ n : ℕ, 3 ≤ n → a n < prime n ^ 2 := by
  sorry

end OMA.S_oeis_a399051
