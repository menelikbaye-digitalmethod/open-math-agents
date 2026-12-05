import Mathlib

/-!
# There exists n with r dividing binom(p^n, q^n)

Source: https://mathoverflow.net/questions/283944
Credit: @max-otc

Claim: for natural numbers p, q and a prime r with r > p > q > 1, there exists a positive
integer n such that r divides the binomial coefficient choose (p^n) (q^n).
Conventions: n ranges over positive naturals (n = 0 gives choose 1 1 = 1, which is never divisible by r).
-/

namespace OMA.S_mo_283944

theorem main : ∀ p q r : ℕ, r.Prime → r > p → p > q → q > 1 →
    ∃ n : ℕ, 0 < n ∧ r ∣ Nat.choose (p ^ n) (q ^ n) := by
  sorry

end OMA.S_mo_283944
