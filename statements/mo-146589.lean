import Mathlib

/-!
# n phi(n) = 2 (mod sigma(n)) as a primality test

Source: https://mathoverflow.net/questions/146589
Credit: @JeremyDevs

Question (MathOverflow 146589, 2013). It is known (Subbarao) that `n > 22` is a prime iff
`n σ(n) ≡ 2 (mod φ(n))`. Can we switch `φ(n)` and `σ(n)`: is `n > 9` a prime if
`n φ(n) ≡ 2 (mod σ(n))`? (This congruence holds for `n = 8` and `9`.)

`main` states the affirmative answer.

Conventions:
* `φ` is `Nat.totient`, `σ` is `ArithmeticFunction.sigma 1`, and the congruence is `Nat.ModEq`.
-/

namespace OMA.S_mo_146589

/-- If `n > 9` and `n φ(n) ≡ 2 (mod σ(n))`, then `n` is prime. -/
theorem main : ∀ n : ℕ, 9 < n → n * Nat.totient n ≡ 2 [MOD ArithmeticFunction.sigma 1 n] →
    n.Prime := by
  sorry

end OMA.S_mo_146589
