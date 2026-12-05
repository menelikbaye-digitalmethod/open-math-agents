import Mathlib

/-!
# An attempt to get a variant of Agoh–Giuga conjecture

Source: https://mathoverflow.net/questions/337696
Credit: @zarnab222-dev

This states the case 2 <= n <= 500 of conjecture (C) of the question.
The question asks to prove or refute: if n > 1 is an integer satisfying
sum_{k=1}^{n-1} k^(sigma(n)-2) = -1 (mod n), then n is a prime number
(the asker tested 2 <= n <= 4000). Here sigma(n) is the sum of all positive divisors of n.
The congruence is written as: the natural-number sum leaves remainder n - 1 on division by n.
For n >= 2 we have sigma(n) >= n + 1 >= 3, so the exponent sigma(n) - 2 is not truncated.
-/

namespace OMA.S_mo_337696

/-- The sum of the positive divisors of `n`. -/
def σ (n : ℕ) : ℕ := ∑ d ∈ Nat.divisors n, d

theorem main : ∀ n ∈ Finset.Icc 2 500,
    (∑ k ∈ Finset.Icc 1 (n - 1), k ^ (σ n - 2)) % n = n - 1 → Nat.Prime n := by
  sorry

end OMA.S_mo_337696
