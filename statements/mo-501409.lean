import Mathlib

/-!
# On the set {sum_{k=1}^n p_k : n = 1, 2, 3, ...}

Source: https://mathoverflow.net/questions/501409
Credit: @JeremyDevs

Question (MathOverflow 501409, Zhi-Wei Sun, 2025). For any positive integer `n`, let `S(n)` be
the sum of the first `n` primes (`S(1) = 2`, `S(2) = 5`, `S(3) = 10`, `S(4) = 17`). Conjecture:
each integer `n ≥ 5340` can be written as `S(i) + S(j) + 2 S(k)`, where `i, j, k` are positive
integers (verified for `n ≤ 3 · 10^5`). Question: can one disprove the conjecture by finding a
counterexample?

`main` states the conjecture.

Conventions:
* The `k`-th prime (`k ≥ 1`) is `Nat.nth Nat.Prime (k - 1)`, so
  `S n = ∑ k ∈ Finset.range n, Nat.nth Nat.Prime k`.
-/

namespace OMA.S_mo_501409

/-- `S(n)`: the sum of the first `n` primes. -/
noncomputable def S (n : ℕ) : ℕ := ∑ k ∈ Finset.range n, Nat.nth Nat.Prime k

/-- Each integer `n ≥ 5340` can be written as `S(i) + S(j) + 2 S(k)` with `i, j, k ≥ 1`. -/
theorem main : ∀ n : ℕ, 5340 ≤ n →
    ∃ i j k : ℕ, 1 ≤ i ∧ 1 ≤ j ∧ 1 ≤ k ∧ n = S i + S j + 2 * S k := by
  sorry

end OMA.S_mo_501409
