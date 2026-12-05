import Mathlib

/-!
# A072669: Primes of the form prime(x) + prime(x+1) - 1.

Source: https://oeis.org/A072669
Credit: @chmillera-hub

The entry records that this sequence is infinite on the conjecture of Dickson. The statement
below is that infinitude.

Two consecutive primes are `Nat.nth Nat.Prime n` and `Nat.nth Nat.Prime (n + 1)`, where
`Nat.nth` counts from zero. The equation is written as `r + 1 = prime(x) + prime(x+1)` to avoid
natural number subtraction. The first terms are `7 = 3 + 5 - 1` and `11 = 5 + 7 - 1`.
-/

namespace OMA.S_oeis_a072669

/-- There are infinitely many primes that are one less than the sum of two consecutive
primes. -/
theorem main : {r : ℕ | r.Prime ∧ ∃ n : ℕ,
    r + 1 = Nat.nth Nat.Prime n + Nat.nth Nat.Prime (n + 1)}.Infinite := by
  sorry

end OMA.S_oeis_a072669
