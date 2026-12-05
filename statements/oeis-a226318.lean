import Mathlib

/-!
# A226318: Positive integers n with p_{n+1}-p_n = 2 and p_{n+3}-p_{n+2} = 2, where p_k denotes the k-th prime.

Source: https://oeis.org/A226318
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A226318 (Zhi-Wei Sun, Jun 03 2013): Conjecture: For any
positive even integers d_1,...,d_k, there are infinitely many positive integers n such that
p_{n+2j-1}-p_{n+2j-2} = d_j for all j=1,...,k.

Conventions:
* The sequence has offset 1 (data 3, 5, 26, 33, 41, 43, 81, 140, 142, 171, 176, 234, ...).
* p_k is the k-th prime with p_1 = 2; since `Nat.nth Nat.Prime` is 0-indexed (`Nat.nth Nat.Prime 0
  = 2`), p_k is `Nat.nth Nat.Prime (k - 1)` for k >= 1. The helper `pr k` below is p_k.
* The integers d_1, ..., d_k are the values d 1, ..., d k of a function d on the natural numbers;
  only these values are constrained (positive and even). The difference equation is written
  without subtraction. The terms of the sequence itself are the n for k = 2, d_1 = d_2 = 2.
-/

namespace OMA.S_oeis_a226318

/-- prime(k), the k-th prime with prime(1) = 2 (for k >= 1). -/
noncomputable def pr (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)

/-- The conjecture recorded in A226318. -/
theorem main : ∀ (k : ℕ) (d : ℕ → ℕ), (∀ j : ℕ, 1 ≤ j → j ≤ k → 0 < d j ∧ Even (d j)) →
    Set.Infinite {n : ℕ | 0 < n ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ k → pr (n + 2 * j - 1) = pr (n + 2 * j - 2) + d j} := by
  sorry

end OMA.S_oeis_a226318
