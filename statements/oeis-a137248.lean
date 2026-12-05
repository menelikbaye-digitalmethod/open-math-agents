import Mathlib

/-!
# OEIS A137248: Smallest prime with digit sum n and maximum digit product

Source: https://oeis.org/A137248
Credit: Sudharsan Rajendiran

A137248(n) (offset 2) is the smallest prime with digit sum `n` and maximum digit product (among the
primes with digit sum `n`), or `0` if no prime has digit sum `n`. Chai Wah Wu conjectured
(Dec 17 2015) that if `n > 4` and `a(n) > 0`, then `a(n)` consists only of the digits 2, 3 and 4.

Conventions: digit sum and digit product are taken over the decimal digits (`Nat.digits 10`).
`maxProd n` is the supremum of the digit products of primes with digit sum `n`; this set of values
is bounded (a number with digit sum `n` has digit product at most `9 ^ n`), so the supremum is
attained when the set is nonempty. `a n` is the `sInf` of the primes with digit sum `n` and digit
product `maxProd n`; when no prime has digit sum `n` this set is empty and `sInf` gives `0`, matching
the OEIS convention.
-/

namespace OMA.S_oeis_a137248

/-- The decimal digit sum of `m`. -/
def dsum (m : ℕ) : ℕ := (Nat.digits 10 m).sum

/-- The decimal digit product of `m`. -/
def dprod (m : ℕ) : ℕ := (Nat.digits 10 m).prod

/-- The maximum digit product of a prime with digit sum `n` (`0` if there is no such prime). -/
noncomputable def maxProd (n : ℕ) : ℕ := sSup {v : ℕ | ∃ p : ℕ, p.Prime ∧ dsum p = n ∧ dprod p = v}

/-- A137248(n): the smallest prime with digit sum `n` and maximum digit product, or `0`. -/
noncomputable def a (n : ℕ) : ℕ := sInf {p : ℕ | p.Prime ∧ dsum p = n ∧ dprod p = maxProd n}

theorem main : ∀ n : ℕ, 4 < n → 0 < a n → ∀ d ∈ Nat.digits 10 (a n), d = 2 ∨ d = 3 ∨ d = 4 := by
  sorry

end OMA.S_oeis_a137248
