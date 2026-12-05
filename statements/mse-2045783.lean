import Mathlib

/-!
# Prove that if n | 1 + sum_{k=0}^{n-1} k^{n-1} then n is prime.

Source: https://math.stackexchange.com/questions/2045783
Credit: @JeremyDevs

Question (Math StackExchange 2045783, 2016). How can I show that if
`n ∣ 1 + ∑_{k=0}^{n-1} k^{n-1}` then `n` is prime? (The asker proves that such `n` is
squarefree. The claim is Giuga's conjecture, which is open.)

`main` states the claim.

Conventions:
* `n > 1` is assumed: `n = 1` satisfies the divisibility trivially and is not prime.
* The sum is over `k ∈ Finset.range n` in `ℕ`; for `n > 1` the term `0^{n-1}` is `0`.
-/

namespace OMA.S_mse_2045783

/-- If `n > 1` divides `1 + ∑_{k=0}^{n-1} k^{n-1}`, then `n` is prime. -/
theorem main : ∀ n : ℕ, 1 < n → n ∣ 1 + ∑ k ∈ Finset.range n, k ^ (n - 1) → n.Prime := by
  sorry

end OMA.S_mse_2045783
