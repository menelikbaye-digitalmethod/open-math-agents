import Mathlib

/-!
# OEIS A343829: gcds of numerators of consecutive even-index Bernoulli numbers

Source: https://oeis.org/A343829
Credit: Sudharsan Rajendiran

A343829 lists the distinct values of `gcd(B(2j), B(2j+2))` in order of appearance, where
`B(k) = A027641(k)` is the numerator of the `k`-th Bernoulli number (the Mathematica program starts
with `j = 1`): 1, 587, 491, 37, ... The entry conjectures that all terms greater than 1 are
irregular primes (A000928) or products of irregular primes. We state this conjecture: every prime
factor of `gcd(B(2j), B(2j+2))`, `j ≥ 1`, is an irregular prime.

Conventions: `B(k) = (bernoulli k).num ∈ ℤ` (Mathlib's sign convention for `B_1` is irrelevant at
even indices) and the gcd is `Int.gcd`. A prime `p` is irregular if it divides the numerator of
`B_k` for some even `k` with `2 ≤ k ≤ p - 3`. A term greater than 1 is a product of irregular
primes exactly when all its prime factors are irregular.
-/

namespace OMA.S_oeis_a343829

/-- `p` is an irregular prime. -/
def IsIrregular (p : ℕ) : Prop :=
  p.Prime ∧ ∃ k : ℕ, 2 ≤ k ∧ k + 3 ≤ p ∧ Even k ∧ (p : ℤ) ∣ (bernoulli k).num

theorem main : ∀ j : ℕ, 1 ≤ j → ∀ p : ℕ, p.Prime →
    p ∣ Int.gcd (bernoulli (2 * j)).num (bernoulli (2 * j + 2)).num → IsIrregular p := by
  sorry

end OMA.S_oeis_a343829
