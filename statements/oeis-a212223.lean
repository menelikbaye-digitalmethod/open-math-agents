import Mathlib

/-!
# OEIS A212223: never terminates

Source: https://oeis.org/A212223

Credit: @max-otc

Claim: for every n ≥ 1 there is an integer m > 1 whose digit sums in all prime bases p ≤ prime(n) (that is, bases 2 to prime(n)) are equal. This is the same as saying that a(n) exists, so the sequence never terminates.
Conventions: offset n ≥ 1, prime(n) is Nat.nth Nat.Prime (n-1), and digit sums use Nat.digits.
-/

namespace OMA.S_oeis_a212223

/-- The conjecture: for each n ≥ 1, some m > 1 has equal digit sums in all prime bases up to prime(n). -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, 1 < m ∧
    ∀ p q : ℕ, p.Prime → q.Prime → p ≤ Nat.nth Nat.Prime (n - 1) →
      q ≤ Nat.nth Nat.Prime (n - 1) →
      (Nat.digits p m).sum = (Nat.digits q m).sum := by
  sorry

end OMA.S_oeis_a212223
