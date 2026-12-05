import Mathlib

/-!
# OEIS A124247: n such that n!! - 8 and n!! + 8 are consecutive primes

Source: https://oeis.org/A124247
Credit: Sudharsan Rajendiran

A124247 lists the numbers `n` such that `n!! - 8` and `n!! + 8` are two consecutive primes
(data 41, 91, 299, 341). The entry conjectures that 341 is the largest term.

Conventions: `n!!` is `Nat.doubleFactorial n`. Two consecutive primes means both are prime and no
prime lies strictly between them. (For `n!! ≤ 8` the truncated subtraction gives `0`, which is not
prime, so such `n` are correctly excluded.)
-/

namespace OMA.S_oeis_a124247

/-- `n!! - 8` and `n!! + 8` are consecutive primes. -/
def InSeq (n : ℕ) : Prop :=
  (Nat.doubleFactorial n - 8).Prime ∧ (Nat.doubleFactorial n + 8).Prime ∧
    ∀ m : ℕ, Nat.doubleFactorial n - 8 < m → m < Nat.doubleFactorial n + 8 → ¬ m.Prime

theorem main : ∀ n : ℕ, InSeq n → n ≤ 341 := by
  sorry

end OMA.S_oeis_a124247
