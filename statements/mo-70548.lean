import Mathlib

/-!
# Factors of gcd(2^(2^n)-1, 3^(2^n)-1)

Source: https://mathoverflow.net/questions/70548
Credit: @zarnab222-dev

The question studies a_n = gcd(2^(2^n) - 1, 3^(2^n) - 1) and reports: for 20 <= n <= 36,
a_n = 5 * 17 * 257 * 65537 * 13631489. This states the case 20 <= n <= 24 of that assertion,
that is, the source's own claim restricted to the range 20 <= n <= 24. Natural-number
subtraction is harmless here since both powers are at least 1.
-/

namespace OMA.S_mo_70548

/-- The sequence of the question: `a n = gcd(2^(2^n) - 1, 3^(2^n) - 1)`. -/
def a (n : ℕ) : ℕ := Nat.gcd (2 ^ (2 ^ n) - 1) (3 ^ (2 ^ n) - 1)

theorem main : ∀ n ∈ Finset.Icc 20 24, a n = 5 * 17 * 257 * 65537 * 13631489 := by
  sorry

end OMA.S_mo_70548
