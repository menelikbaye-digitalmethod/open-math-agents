import Mathlib

/-!
# On the p-adic valuation of the sum of the first n factorials

Source: https://mathoverflow.net/questions/476702
Credit: @JeremyDevs

Question (MathOverflow 476702, 2024). Consider `n > 3` and define `A(n) = 1! + 2! + ⋯ + n!`. It
seems that if `p` is the largest prime divisor of `A(n)`, then the `p`-adic valuation of `A(n)`
is `1` (tested in several hundred cases). Perhaps this has an elementary proof.

`main` states the observed claim.

Conventions:
* `A(n)` is the sum of `k!` over `k ∈ Finset.Icc 1 n`; the `p`-adic valuation is
  `Nat.factorization`.
-/

namespace OMA.S_mo_476702

/-- For `n > 3`, the largest prime divisor of `1! + 2! + ⋯ + n!` divides it exactly once. -/
theorem main : ∀ n : ℕ, 3 < n → ∀ p : ℕ, p.Prime → p ∣ ∑ k ∈ Finset.Icc 1 n, k.factorial →
    (∀ q : ℕ, q.Prime → q ∣ ∑ k ∈ Finset.Icc 1 n, k.factorial → q ≤ p) →
    (∑ k ∈ Finset.Icc 1 n, k.factorial).factorization p = 1 := by
  sorry

end OMA.S_mo_476702
