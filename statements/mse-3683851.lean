import Mathlib

/-!
# Grimm's weak conjecture

Source: https://math.stackexchange.com/questions/3683851
Credit: @jarrettbranch

The question asks whether the following weaker version of Grimm's conjecture is still open: *A
product of k consecutive composite numbers has k pairwise distinct prime factors.*

Conventions:
* The `k` consecutive numbers are `n, n+1, …, n+k-1`, all composite (`> 1` and not prime).
* "Has `k` pairwise distinct prime factors" means at least `k` distinct primes divide the product.
* `main` states the conjecture.
-/

namespace OMA.S_mse_3683851

/-- Grimm's weak conjecture (mse-3683851). -/
theorem main : ∀ n k : ℕ, (∀ i < k, 1 < n + i ∧ ¬ (n + i).Prime) →
    k ≤ (∏ i ∈ Finset.range k, (n + i)).primeFactors.card := by
  sorry

end OMA.S_mse_3683851
